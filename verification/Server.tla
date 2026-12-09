------------------------------- MODULE Server -------------------------------
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
  Clients,
  Modes,
  MaxEvents

None      == "none"
Free      == "free"
Invalid   == "INVALID"
Missing   == "MISSING"
Malformed == "malformed"

Servers == {"a", "b"}

Cfg ==
  [ v1 |-> [ a |-> [tools |-> {"a_x", "a_y"}, keys |-> {"k1", "k2"}],
             b |-> [tools |-> {"b_x"},        keys |-> {}] ],
    v2 |-> [ a |-> [tools |-> {"a_x"},        keys |-> {"k1"}],
             b |-> [tools |-> {"b_x"},        keys |-> {"k2"}] ],
    v3 |-> [ a |-> [tools |-> {"a_x", "a_y"}, keys |-> {}],
             b |-> [tools |-> {},             keys |-> {"k2"}] ] ]

Limit == [v1 |-> 1, v2 |-> 0, v3 |-> 2]

OtherMode == [v1 |-> FALSE, v2 |-> FALSE, v3 |-> TRUE]
Port      == [v1 |-> 1, v2 |-> 2, v3 |-> 1]

InitialVersion == "v1"
ValidVersions  == DOMAIN Cfg
Versions       == ValidVersions \cup {Invalid}
Files          == Versions \cup {Missing}

ToolOrder == << "a_x", "a_y", "b_x" >>
AllTools  == {ToolOrder[i] : i \in 1..Len(ToolOrder)}
ServerOf  == [t \in AllTools |-> IF t = "b_x" THEN "b" ELSE "a"]

AllKeys     == UNION {Cfg[v][s].keys : v \in ValidVersions, s \in Servers}
Presentable == {None, Malformed, "wrong"} \cup AllKeys
Ops         == {"list"} \cup AllTools

ASSUME /\ InitialVersion \in ValidVersions
       /\ Modes \subseteq {"http", "local"} /\ Modes # {}
       /\ MaxEvents \in Nat
       /\ \A v \in ValidVersions : DOMAIN Cfg[v] = Servers
       /\ DOMAIN Limit = ValidVersions
       /\ \A v \in ValidVersions : Limit[v] \in Nat
       /\ DOMAIN OtherMode = ValidVersions /\ DOMAIN Port = ValidVersions
       /\ ~OtherMode[InitialVersion]
       /\ \A v \in ValidVersions, s \in Servers :
            \A t \in Cfg[v][s].tools : t \in AllTools /\ ServerOf[t] = s
       /\ {None, Malformed, "wrong", Free, Invalid, Missing, "list"}
            \cap (AllKeys \cup Clients \cup ValidVersions) = {}
       /\ {"operator", "reloader", "caller"} \cap Clients = {}

Keys(v, s)       == Cfg[v][s].keys
OpenServers(v)   == {s \in Servers : Keys(v, s) = {}}
KeyedServers(v)  == {s \in Servers : Keys(v, s) # {}}
Opens(v, k, s)   == Keys(v, s) = {} \/ k \in Keys(v, s)
ToolsFor(v, S)   == UNION {Cfg[v][s].tools : s \in S}
ToolsOf(v)       == ToolsFor(v, Servers)
FirstKey(K)      == CHOOSE k \in K : TRUE

NeedsRestart(v, m) ==
  OtherMode[v] \/ (m = "http" /\ Port[v] # Port[InitialVersion])

NoTools        == [t \in AllTools |-> 0]
Table(v, S, g) == [t \in AllTools |-> IF t \in ToolsFor(v, S) THEN g ELSE 0]

EmptyCache == [k \in Presentable |-> [hit |-> FALSE, opened |-> {}]]
NoGrant    == [snap |-> 0, servers |-> {}]
NoRun      == [name |-> None, gen |-> 0]

Without(q, c)     == SelectSeq(q, LAMBDA x : x # c)
Wake(q, n, lim)   == IF Len(q) < lim - n THEN Len(q) ELSE lim - n
Woken(q, k)       == {q[i] : i \in 1..k}
Waiting(q, k)     == SubSeq(q, k + 1, Len(q))

(* --algorithm Server {
  variables
    mode \in Modes;
    file = InitialVersion;
    sig = FALSE;
    events = 0;
    snapCfg  = << InitialVersion >>;
    verified = << EmptyCache >>;
    snapMu   = << Free >>;
    semOf    = << IF Limit[InitialVersion] = 0 THEN 0 ELSE 1 >>;
    inFlight = IF Limit[InitialVersion] = 0 THEN << >> ELSE << 0 >>;
    waitQ    = IF Limit[InitialVersion] = 0 THEN << >> ELSE << << >> >>;
    ready     = [c \in Clients |-> FALSE];
    cancelled = [c \in Clients |-> FALSE];
    cur = 1;
    localSrv = IF mode = "local" THEN Table(InitialVersion, Servers, 1)
               ELSE NoTools;
    doneGen = 1;
    due = 0;
    restart = FALSE;

  macro Reset() {
    secret := None; op := None; snap := 0; servers := {};
    hit := FALSE; opened := {};
    todoS := {}; sname := None; todoK := {}; key := None;
    grant := NoGrant; view := NoTools; run := NoRun; outcome := None;
    startGen := 0; authGen := 0; runCur := 0;
    cancelled[self] := FALSE;
  }

  process (operator = "operator")
  {
  O_act:
    while (events < MaxEvents) {
      either {
        with (f \in Files \ {file}) { file := f };
      } or {
        await ~sig;
        sig := TRUE;
      };
      events := events + 1;
    }
  }

  fair process (reloader = "reloader")
    variables
      last = InitialVersion;
      cfg = InitialVersion;
      addQ = << >>;
      localTools = IF mode = "local" THEN ToolsOf(InitialVersion) ELSE {};
  {
  W_wake:
    while (TRUE) {
      with (force \in IF sig THEN BOOLEAN ELSE {FALSE}) {
        if (force) { sig := FALSE };
        if (file = Missing \/ (~force /\ file = last)) {
          goto W_wake;
        } else {
          last := file;
          if (file = Invalid) {
            goto W_wake;
          } else {
            cfg := file;
            due := due + 1;
            restart := NeedsRestart(file, mode);
          }
        }
      };
  A_store:
      with (g = Len(snapCfg) + 1,
            q = SelectSeq(ToolOrder, LAMBDA t : t \in ToolsOf(cfg)),
            same = (Limit[cfg] = Limit[snapCfg[cur]]),
            fresh = ~same /\ Limit[cfg] # 0) {
        semOf    := Append(semOf, IF same THEN semOf[cur]
                                  ELSE IF fresh THEN Len(inFlight) + 1 ELSE 0);
        inFlight := IF fresh THEN Append(inFlight, 0) ELSE inFlight;
        waitQ    := IF fresh THEN Append(waitQ, << >>) ELSE waitQ;
        snapCfg  := Append(snapCfg, cfg);
        verified := Append(verified, EmptyCache);
        snapMu   := Append(snapMu, Free);
        cur := g;
        if (mode = "http") {
          doneGen := g;
          goto W_wake;
        } else if (q = << >>) {
          goto A_remove;
        } else {
          addQ := q;
        }
      };
  A_add:
      with (rest = Tail(addQ)) {
        localSrv[Head(addQ)] := cur;
        addQ := rest;
        if (rest # << >>) { goto A_add };
      };
  A_remove:
      localSrv := [t \in AllTools |->
                     IF t \in localTools /\ t \notin ToolsOf(cfg)
                     THEN 0 ELSE localSrv[t]];
      localTools := ToolsOf(cfg);
      doneGen := cur;
    }
  }

  fair process (client \in Clients)
    variables
      secret = None;
      op = None;
      snap = 0;
      servers = {};
      hit = FALSE;
      opened = {};
      todoS = {};
      sname = None;
      todoK = {};
      key = None;
      grant = NoGrant;
      view = NoTools;
      run = NoRun;
      outcome = None;
      startGen = 0;
      authGen = 0;
      runCur = 0;
      callGen = 0;
  {
  Begin:
    if (mode = "http") {
      with (k \in Presentable) {
        secret := k;
        snap := cur; authGen := cur; startGen := doneGen;
        if (k = Malformed) {
          outcome := "401";
          goto Reply;
        } else {
          servers := OpenServers(snapCfg[cur]);
          if (k = None) {
            grant := [snap |-> cur, servers |-> OpenServers(snapCfg[cur])];
            goto G_build;
          }
        }
      }
    } else {
      startGen := doneGen;
      goto L_lookup;
    };
  A_lock1:
    await snapMu[snap] = Free;
    snapMu[snap] := self;
  A_read:
    hit := verified[snap][secret].hit;
    opened := verified[snap][secret].opened;
  A_unlock1:
    snapMu[snap] := Free;
    with (cached = hit) {
      hit := FALSE;
      if (cached) {
        grant := [snap |-> snap, servers |-> servers \cup opened];
        goto G_build;
      } else if (KeyedServers(snapCfg[snap]) = {}) {
        outcome := "401";
        goto Reply;
      } else {
        with (s \in KeyedServers(snapCfg[snap]),
              k = FirstKey(Keys(snapCfg[snap], s))) {
          todoS := KeyedServers(snapCfg[snap]) \ {s};
          sname := s;
          key := k;
          todoK := Keys(snapCfg[snap], s) \ {k};
        }
      }
    };
  V_verify:
    with (match = (key = secret),
          nowOpen = IF match THEN opened \cup {sname} ELSE opened) {
      opened := nowOpen;
      if (~match /\ todoK # {}) {
        with (k = FirstKey(todoK)) {
          key := k;
          todoK := todoK \ {k};
        };
        goto V_verify;
      } else if (todoS # {}) {
        with (s \in todoS, k = FirstKey(Keys(snapCfg[snap], s))) {
          todoS := todoS \ {s};
          sname := s;
          key := k;
          todoK := Keys(snapCfg[snap], s) \ {k};
        };
        goto V_verify;
      } else {
        sname := None;
        key := None;
        todoK := {};
        if (nowOpen = {}) {
          outcome := "401";
          goto Reply;
        }
      }
    };
  A_lock2:
    await snapMu[snap] = Free;
    snapMu[snap] := self;
  A_write:
    verified[snap][secret] := [hit |-> TRUE, opened |-> opened];
  A_unlock2:
    snapMu[snap] := Free;
    grant := [snap |-> snap, servers |-> servers \cup opened];
  G_build:
    with (o \in Ops,
          tbl = Table(snapCfg[grant.snap], grant.servers, grant.snap)) {
      op := o;
      view := tbl;
      if (o = "list") {
        outcome := "list";
        goto Reply;
      } else if (tbl[o] # 0) {
        run := [name |-> o, gen |-> tbl[o]];
        runCur := cur;
        goto T_args;
      } else {
        outcome := "unknown";
        goto Reply;
      }
    };
  L_lookup:
    with (o \in Ops) {
      op := o;
      if (o = "list") {
        view := localSrv;
        outcome := "list";
        goto Reply;
      } else if (localSrv[o] # 0) {
        run := [name |-> o, gen |-> localSrv[o]];
        runCur := cur;
      } else {
        outcome := "unknown";
        goto Reply;
      }
    };
  T_args:
    either {
      outcome := "badargs";
      goto Reply;
    } or {
      with (g = run.gen) {
        Reset();
        callGen := g;
        if (semOf[g] = 0) { goto T_run };
      }
    };
  T_acquire:
    with (g = callGen, s = semOf[g]) {
      if (cancelled[self]) {
        callGen := 0;
        outcome := "cancelled";
        goto Reply;
      } else if (inFlight[s] < Limit[snapCfg[g]] /\ waitQ[s] = << >>) {
        inFlight[s] := inFlight[s] + 1;
        goto T_run;
      } else {
        waitQ[s] := Append(waitQ[s], self);
      }
    };
  T_wait:
    await ready[self] \/ cancelled[self];
    if (cancelled[self]) {
      with (g = callGen,
            s = semOf[g],
            lim = Limit[snapCfg[g]],
            front = ~ready[self] /\ Head(waitQ[s]) = self,
            q = IF ready[self] THEN waitQ[s] ELSE Without(waitQ[s], self),
            n = IF ready[self] THEN inFlight[s] - 1 ELSE inFlight[s],
            k = IF ready[self] \/ (front /\ n < lim) THEN Wake(q, n, lim) ELSE 0) {
        inFlight[s] := n + k;
        waitQ[s] := Waiting(q, k);
        ready := [c \in Clients |-> c # self /\ (ready[c] \/ c \in Woken(q, k))];
      };
      callGen := 0;
      outcome := "cancelled";
      goto Reply;
    } else {
      ready[self] := FALSE;
    };
  T_run:
    skip;
  T_release:
    with (g = callGen,
          s = semOf[g],
          lim = Limit[snapCfg[g]],
          q = IF s = 0 THEN << >> ELSE waitQ[s],
          k = IF s = 0 THEN 0 ELSE Wake(q, inFlight[s] - 1, lim)) {
      if (s # 0) {
        inFlight[s] := inFlight[s] - 1 + k;
        waitQ[s] := Waiting(q, k);
        ready := [c \in Clients |-> ready[c] \/ c \in Woken(q, k)];
      }
    };
    callGen := 0;
    goto Done;
  Reply:
    Reset();
  }

  process (caller = "caller")
  {
  C_cancel:
    while (TRUE) {
      with (c \in {x \in Clients : pc[x] \in {"T_acquire", "T_wait"} /\ ~cancelled[x]}) {
        cancelled[c] := TRUE;
      }
    }
  }
} *)
\* BEGIN TRANSLATION
VARIABLES pc, mode, file, sig, events, snapCfg, verified, snapMu, semOf, 
          inFlight, waitQ, ready, cancelled, cur, localSrv, doneGen, due, 
          restart, last, cfg, addQ, localTools, secret, op, snap, servers, 
          hit, opened, todoS, sname, todoK, key, grant, view, run, outcome, 
          startGen, authGen, runCur, callGen

vars == << pc, mode, file, sig, events, snapCfg, verified, snapMu, semOf, 
           inFlight, waitQ, ready, cancelled, cur, localSrv, doneGen, due, 
           restart, last, cfg, addQ, localTools, secret, op, snap, servers, 
           hit, opened, todoS, sname, todoK, key, grant, view, run, outcome, 
           startGen, authGen, runCur, callGen >>

ProcSet == {"operator"} \cup {"reloader"} \cup (Clients) \cup {"caller"}

Init ==
        /\ mode \in Modes
        /\ file = InitialVersion
        /\ sig = FALSE
        /\ events = 0
        /\ snapCfg = << InitialVersion >>
        /\ verified = << EmptyCache >>
        /\ snapMu = << Free >>
        /\ semOf = << IF Limit[InitialVersion] = 0 THEN 0 ELSE 1 >>
        /\ inFlight = (IF Limit[InitialVersion] = 0 THEN << >> ELSE << 0 >>)
        /\ waitQ = (IF Limit[InitialVersion] = 0 THEN << >> ELSE << << >> >>)
        /\ ready = [c \in Clients |-> FALSE]
        /\ cancelled = [c \in Clients |-> FALSE]
        /\ cur = 1
        /\ localSrv = (IF mode = "local" THEN Table(InitialVersion, Servers, 1)
                       ELSE NoTools)
        /\ doneGen = 1
        /\ due = 0
        /\ restart = FALSE
        /\ last = InitialVersion
        /\ cfg = InitialVersion
        /\ addQ = << >>
        /\ localTools = IF mode = "local" THEN ToolsOf(InitialVersion) ELSE {}
        /\ secret = [self \in Clients |-> None]
        /\ op = [self \in Clients |-> None]
        /\ snap = [self \in Clients |-> 0]
        /\ servers = [self \in Clients |-> {}]
        /\ hit = [self \in Clients |-> FALSE]
        /\ opened = [self \in Clients |-> {}]
        /\ todoS = [self \in Clients |-> {}]
        /\ sname = [self \in Clients |-> None]
        /\ todoK = [self \in Clients |-> {}]
        /\ key = [self \in Clients |-> None]
        /\ grant = [self \in Clients |-> NoGrant]
        /\ view = [self \in Clients |-> NoTools]
        /\ run = [self \in Clients |-> NoRun]
        /\ outcome = [self \in Clients |-> None]
        /\ startGen = [self \in Clients |-> 0]
        /\ authGen = [self \in Clients |-> 0]
        /\ runCur = [self \in Clients |-> 0]
        /\ callGen = [self \in Clients |-> 0]
        /\ pc = [self \in ProcSet |-> CASE self = "operator" -> "O_act"
                                        [] self = "reloader" -> "W_wake"
                                        [] self \in Clients -> "Begin"
                                        [] self = "caller" -> "C_cancel"]

O_act == /\ pc["operator"] = "O_act"
         /\ IF events < MaxEvents
               THEN /\ \/ /\ \E f \in Files \ {file}:
                               file' = f
                          /\ sig' = sig
                       \/ /\ ~sig
                          /\ sig' = TRUE
                          /\ file' = file
                    /\ events' = events + 1
                    /\ pc' = [pc EXCEPT !["operator"] = "O_act"]
               ELSE /\ pc' = [pc EXCEPT !["operator"] = "Done"]
                    /\ UNCHANGED << file, sig, events >>
         /\ UNCHANGED << mode, snapCfg, verified, snapMu, semOf, inFlight, 
                         waitQ, ready, cancelled, cur, localSrv, doneGen, due, 
                         restart, last, cfg, addQ, localTools, secret, op, 
                         snap, servers, hit, opened, todoS, sname, todoK, key, 
                         grant, view, run, outcome, startGen, authGen, runCur, 
                         callGen >>

operator == O_act

W_wake == /\ pc["reloader"] = "W_wake"
          /\ \E force \in IF sig THEN BOOLEAN ELSE {FALSE}:
               /\ IF force
                     THEN /\ sig' = FALSE
                     ELSE /\ TRUE
                          /\ sig' = sig
               /\ IF file = Missing \/ (~force /\ file = last)
                     THEN /\ pc' = [pc EXCEPT !["reloader"] = "W_wake"]
                          /\ UNCHANGED << due, restart, last, cfg >>
                     ELSE /\ last' = file
                          /\ IF file = Invalid
                                THEN /\ pc' = [pc EXCEPT !["reloader"] = "W_wake"]
                                     /\ UNCHANGED << due, restart, cfg >>
                                ELSE /\ cfg' = file
                                     /\ due' = due + 1
                                     /\ restart' = NeedsRestart(file, mode)
                                     /\ pc' = [pc EXCEPT !["reloader"] = "A_store"]
          /\ UNCHANGED << mode, file, events, snapCfg, verified, snapMu, semOf, 
                          inFlight, waitQ, ready, cancelled, cur, localSrv, 
                          doneGen, addQ, localTools, secret, op, snap, servers, 
                          hit, opened, todoS, sname, todoK, key, grant, view, 
                          run, outcome, startGen, authGen, runCur, callGen >>

A_store == /\ pc["reloader"] = "A_store"
           /\ LET g == Len(snapCfg) + 1 IN
                LET q == SelectSeq(ToolOrder, LAMBDA t : t \in ToolsOf(cfg)) IN
                  LET same == (Limit[cfg] = Limit[snapCfg[cur]]) IN
                    LET fresh == ~same /\ Limit[cfg] # 0 IN
                      /\ semOf' = Append(semOf, IF same THEN semOf[cur]
                                                ELSE IF fresh THEN Len(inFlight) + 1 ELSE 0)
                      /\ inFlight' = IF fresh THEN Append(inFlight, 0) ELSE inFlight
                      /\ waitQ' = IF fresh THEN Append(waitQ, << >>) ELSE waitQ
                      /\ snapCfg' = Append(snapCfg, cfg)
                      /\ verified' = Append(verified, EmptyCache)
                      /\ snapMu' = Append(snapMu, Free)
                      /\ cur' = g
                      /\ IF mode = "http"
                            THEN /\ doneGen' = g
                                 /\ pc' = [pc EXCEPT !["reloader"] = "W_wake"]
                                 /\ addQ' = addQ
                            ELSE /\ IF q = << >>
                                       THEN /\ pc' = [pc EXCEPT !["reloader"] = "A_remove"]
                                            /\ addQ' = addQ
                                       ELSE /\ addQ' = q
                                            /\ pc' = [pc EXCEPT !["reloader"] = "A_add"]
                                 /\ UNCHANGED doneGen
           /\ UNCHANGED << mode, file, sig, events, ready, cancelled, localSrv, 
                           due, restart, last, cfg, localTools, secret, op, 
                           snap, servers, hit, opened, todoS, sname, todoK, 
                           key, grant, view, run, outcome, startGen, authGen, 
                           runCur, callGen >>

A_add == /\ pc["reloader"] = "A_add"
         /\ LET rest == Tail(addQ) IN
              /\ localSrv' = [localSrv EXCEPT ![Head(addQ)] = cur]
              /\ addQ' = rest
              /\ IF rest # << >>
                    THEN /\ pc' = [pc EXCEPT !["reloader"] = "A_add"]
                    ELSE /\ pc' = [pc EXCEPT !["reloader"] = "A_remove"]
         /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, snapMu, 
                         semOf, inFlight, waitQ, ready, cancelled, cur, 
                         doneGen, due, restart, last, cfg, localTools, secret, 
                         op, snap, servers, hit, opened, todoS, sname, todoK, 
                         key, grant, view, run, outcome, startGen, authGen, 
                         runCur, callGen >>

A_remove == /\ pc["reloader"] = "A_remove"
            /\ localSrv' = [t \in AllTools |->
                              IF t \in localTools /\ t \notin ToolsOf(cfg)
                              THEN 0 ELSE localSrv[t]]
            /\ localTools' = ToolsOf(cfg)
            /\ doneGen' = cur
            /\ pc' = [pc EXCEPT !["reloader"] = "W_wake"]
            /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, snapMu, 
                            semOf, inFlight, waitQ, ready, cancelled, cur, due, 
                            restart, last, cfg, addQ, secret, op, snap, 
                            servers, hit, opened, todoS, sname, todoK, key, 
                            grant, view, run, outcome, startGen, authGen, 
                            runCur, callGen >>

reloader == W_wake \/ A_store \/ A_add \/ A_remove

Begin(self) == /\ pc[self] = "Begin"
               /\ IF mode = "http"
                     THEN /\ \E k \in Presentable:
                               /\ secret' = [secret EXCEPT ![self] = k]
                               /\ snap' = [snap EXCEPT ![self] = cur]
                               /\ authGen' = [authGen EXCEPT ![self] = cur]
                               /\ startGen' = [startGen EXCEPT ![self] = doneGen]
                               /\ IF k = Malformed
                                     THEN /\ outcome' = [outcome EXCEPT ![self] = "401"]
                                          /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                          /\ UNCHANGED << servers, grant >>
                                     ELSE /\ servers' = [servers EXCEPT ![self] = OpenServers(snapCfg[cur])]
                                          /\ IF k = None
                                                THEN /\ grant' = [grant EXCEPT ![self] = [snap |-> cur, servers |-> OpenServers(snapCfg[cur])]]
                                                     /\ pc' = [pc EXCEPT ![self] = "G_build"]
                                                ELSE /\ pc' = [pc EXCEPT ![self] = "A_lock1"]
                                                     /\ grant' = grant
                                          /\ UNCHANGED outcome
                     ELSE /\ startGen' = [startGen EXCEPT ![self] = doneGen]
                          /\ pc' = [pc EXCEPT ![self] = "L_lookup"]
                          /\ UNCHANGED << secret, snap, servers, grant, 
                                          outcome, authGen >>
               /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                               snapMu, semOf, inFlight, waitQ, ready, 
                               cancelled, cur, localSrv, doneGen, due, restart, 
                               last, cfg, addQ, localTools, op, hit, opened, 
                               todoS, sname, todoK, key, view, run, runCur, 
                               callGen >>

A_lock1(self) == /\ pc[self] = "A_lock1"
                 /\ snapMu[snap[self]] = Free
                 /\ snapMu' = [snapMu EXCEPT ![snap[self]] = self]
                 /\ pc' = [pc EXCEPT ![self] = "A_read"]
                 /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                 semOf, inFlight, waitQ, ready, cancelled, cur, 
                                 localSrv, doneGen, due, restart, last, cfg, 
                                 addQ, localTools, secret, op, snap, servers, 
                                 hit, opened, todoS, sname, todoK, key, grant, 
                                 view, run, outcome, startGen, authGen, runCur, 
                                 callGen >>

A_read(self) == /\ pc[self] = "A_read"
                /\ hit' = [hit EXCEPT ![self] = verified[snap[self]][secret[self]].hit]
                /\ opened' = [opened EXCEPT ![self] = verified[snap[self]][secret[self]].opened]
                /\ pc' = [pc EXCEPT ![self] = "A_unlock1"]
                /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                snapMu, semOf, inFlight, waitQ, ready, 
                                cancelled, cur, localSrv, doneGen, due, 
                                restart, last, cfg, addQ, localTools, secret, 
                                op, snap, servers, todoS, sname, todoK, key, 
                                grant, view, run, outcome, startGen, authGen, 
                                runCur, callGen >>

A_unlock1(self) == /\ pc[self] = "A_unlock1"
                   /\ snapMu' = [snapMu EXCEPT ![snap[self]] = Free]
                   /\ LET cached == hit[self] IN
                        /\ hit' = [hit EXCEPT ![self] = FALSE]
                        /\ IF cached
                              THEN /\ grant' = [grant EXCEPT ![self] = [snap |-> snap[self], servers |-> servers[self] \cup opened[self]]]
                                   /\ pc' = [pc EXCEPT ![self] = "G_build"]
                                   /\ UNCHANGED << todoS, sname, todoK, key, 
                                                   outcome >>
                              ELSE /\ IF KeyedServers(snapCfg[snap[self]]) = {}
                                         THEN /\ outcome' = [outcome EXCEPT ![self] = "401"]
                                              /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                              /\ UNCHANGED << todoS, sname, 
                                                              todoK, key >>
                                         ELSE /\ \E s \in KeyedServers(snapCfg[snap[self]]):
                                                   LET k == FirstKey(Keys(snapCfg[snap[self]], s)) IN
                                                     /\ todoS' = [todoS EXCEPT ![self] = KeyedServers(snapCfg[snap[self]]) \ {s}]
                                                     /\ sname' = [sname EXCEPT ![self] = s]
                                                     /\ key' = [key EXCEPT ![self] = k]
                                                     /\ todoK' = [todoK EXCEPT ![self] = Keys(snapCfg[snap[self]], s) \ {k}]
                                              /\ pc' = [pc EXCEPT ![self] = "V_verify"]
                                              /\ UNCHANGED outcome
                                   /\ grant' = grant
                   /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                   semOf, inFlight, waitQ, ready, cancelled, 
                                   cur, localSrv, doneGen, due, restart, last, 
                                   cfg, addQ, localTools, secret, op, snap, 
                                   servers, opened, view, run, startGen, 
                                   authGen, runCur, callGen >>

V_verify(self) == /\ pc[self] = "V_verify"
                  /\ LET match == (key[self] = secret[self]) IN
                       LET nowOpen == IF match THEN opened[self] \cup {sname[self]} ELSE opened[self] IN
                         /\ opened' = [opened EXCEPT ![self] = nowOpen]
                         /\ IF ~match /\ todoK[self] # {}
                               THEN /\ LET k == FirstKey(todoK[self]) IN
                                         /\ key' = [key EXCEPT ![self] = k]
                                         /\ todoK' = [todoK EXCEPT ![self] = todoK[self] \ {k}]
                                    /\ pc' = [pc EXCEPT ![self] = "V_verify"]
                                    /\ UNCHANGED << todoS, sname, outcome >>
                               ELSE /\ IF todoS[self] # {}
                                          THEN /\ \E s \in todoS[self]:
                                                    LET k == FirstKey(Keys(snapCfg[snap[self]], s)) IN
                                                      /\ todoS' = [todoS EXCEPT ![self] = todoS[self] \ {s}]
                                                      /\ sname' = [sname EXCEPT ![self] = s]
                                                      /\ key' = [key EXCEPT ![self] = k]
                                                      /\ todoK' = [todoK EXCEPT ![self] = Keys(snapCfg[snap[self]], s) \ {k}]
                                               /\ pc' = [pc EXCEPT ![self] = "V_verify"]
                                               /\ UNCHANGED outcome
                                          ELSE /\ sname' = [sname EXCEPT ![self] = None]
                                               /\ key' = [key EXCEPT ![self] = None]
                                               /\ todoK' = [todoK EXCEPT ![self] = {}]
                                               /\ IF nowOpen = {}
                                                     THEN /\ outcome' = [outcome EXCEPT ![self] = "401"]
                                                          /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                                     ELSE /\ pc' = [pc EXCEPT ![self] = "A_lock2"]
                                                          /\ UNCHANGED outcome
                                               /\ todoS' = todoS
                  /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                  snapMu, semOf, inFlight, waitQ, ready, 
                                  cancelled, cur, localSrv, doneGen, due, 
                                  restart, last, cfg, addQ, localTools, secret, 
                                  op, snap, servers, hit, grant, view, run, 
                                  startGen, authGen, runCur, callGen >>

A_lock2(self) == /\ pc[self] = "A_lock2"
                 /\ snapMu[snap[self]] = Free
                 /\ snapMu' = [snapMu EXCEPT ![snap[self]] = self]
                 /\ pc' = [pc EXCEPT ![self] = "A_write"]
                 /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                 semOf, inFlight, waitQ, ready, cancelled, cur, 
                                 localSrv, doneGen, due, restart, last, cfg, 
                                 addQ, localTools, secret, op, snap, servers, 
                                 hit, opened, todoS, sname, todoK, key, grant, 
                                 view, run, outcome, startGen, authGen, runCur, 
                                 callGen >>

A_write(self) == /\ pc[self] = "A_write"
                 /\ verified' = [verified EXCEPT ![snap[self]][secret[self]] = [hit |-> TRUE, opened |-> opened[self]]]
                 /\ pc' = [pc EXCEPT ![self] = "A_unlock2"]
                 /\ UNCHANGED << mode, file, sig, events, snapCfg, snapMu, 
                                 semOf, inFlight, waitQ, ready, cancelled, cur, 
                                 localSrv, doneGen, due, restart, last, cfg, 
                                 addQ, localTools, secret, op, snap, servers, 
                                 hit, opened, todoS, sname, todoK, key, grant, 
                                 view, run, outcome, startGen, authGen, runCur, 
                                 callGen >>

A_unlock2(self) == /\ pc[self] = "A_unlock2"
                   /\ snapMu' = [snapMu EXCEPT ![snap[self]] = Free]
                   /\ grant' = [grant EXCEPT ![self] = [snap |-> snap[self], servers |-> servers[self] \cup opened[self]]]
                   /\ pc' = [pc EXCEPT ![self] = "G_build"]
                   /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                   semOf, inFlight, waitQ, ready, cancelled, 
                                   cur, localSrv, doneGen, due, restart, last, 
                                   cfg, addQ, localTools, secret, op, snap, 
                                   servers, hit, opened, todoS, sname, todoK, 
                                   key, view, run, outcome, startGen, authGen, 
                                   runCur, callGen >>

G_build(self) == /\ pc[self] = "G_build"
                 /\ \E o \in Ops:
                      LET tbl == Table(snapCfg[grant[self].snap], grant[self].servers, grant[self].snap) IN
                        /\ op' = [op EXCEPT ![self] = o]
                        /\ view' = [view EXCEPT ![self] = tbl]
                        /\ IF o = "list"
                              THEN /\ outcome' = [outcome EXCEPT ![self] = "list"]
                                   /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                   /\ UNCHANGED << run, runCur >>
                              ELSE /\ IF tbl[o] # 0
                                         THEN /\ run' = [run EXCEPT ![self] = [name |-> o, gen |-> tbl[o]]]
                                              /\ runCur' = [runCur EXCEPT ![self] = cur]
                                              /\ pc' = [pc EXCEPT ![self] = "T_args"]
                                              /\ UNCHANGED outcome
                                         ELSE /\ outcome' = [outcome EXCEPT ![self] = "unknown"]
                                              /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                              /\ UNCHANGED << run, runCur >>
                 /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                 snapMu, semOf, inFlight, waitQ, ready, 
                                 cancelled, cur, localSrv, doneGen, due, 
                                 restart, last, cfg, addQ, localTools, secret, 
                                 snap, servers, hit, opened, todoS, sname, 
                                 todoK, key, grant, startGen, authGen, callGen >>

L_lookup(self) == /\ pc[self] = "L_lookup"
                  /\ \E o \in Ops:
                       /\ op' = [op EXCEPT ![self] = o]
                       /\ IF o = "list"
                             THEN /\ view' = [view EXCEPT ![self] = localSrv]
                                  /\ outcome' = [outcome EXCEPT ![self] = "list"]
                                  /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                  /\ UNCHANGED << run, runCur >>
                             ELSE /\ IF localSrv[o] # 0
                                        THEN /\ run' = [run EXCEPT ![self] = [name |-> o, gen |-> localSrv[o]]]
                                             /\ runCur' = [runCur EXCEPT ![self] = cur]
                                             /\ pc' = [pc EXCEPT ![self] = "T_args"]
                                             /\ UNCHANGED outcome
                                        ELSE /\ outcome' = [outcome EXCEPT ![self] = "unknown"]
                                             /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                             /\ UNCHANGED << run, runCur >>
                                  /\ view' = view
                  /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                  snapMu, semOf, inFlight, waitQ, ready, 
                                  cancelled, cur, localSrv, doneGen, due, 
                                  restart, last, cfg, addQ, localTools, secret, 
                                  snap, servers, hit, opened, todoS, sname, 
                                  todoK, key, grant, startGen, authGen, 
                                  callGen >>

T_args(self) == /\ pc[self] = "T_args"
                /\ \/ /\ outcome' = [outcome EXCEPT ![self] = "badargs"]
                      /\ pc' = [pc EXCEPT ![self] = "Reply"]
                      /\ UNCHANGED <<cancelled, secret, op, snap, servers, hit, opened, todoS, sname, todoK, key, grant, view, run, startGen, authGen, runCur, callGen>>
                   \/ /\ LET g == run[self].gen IN
                           /\ secret' = [secret EXCEPT ![self] = None]
                           /\ op' = [op EXCEPT ![self] = None]
                           /\ snap' = [snap EXCEPT ![self] = 0]
                           /\ servers' = [servers EXCEPT ![self] = {}]
                           /\ hit' = [hit EXCEPT ![self] = FALSE]
                           /\ opened' = [opened EXCEPT ![self] = {}]
                           /\ todoS' = [todoS EXCEPT ![self] = {}]
                           /\ sname' = [sname EXCEPT ![self] = None]
                           /\ todoK' = [todoK EXCEPT ![self] = {}]
                           /\ key' = [key EXCEPT ![self] = None]
                           /\ grant' = [grant EXCEPT ![self] = NoGrant]
                           /\ view' = [view EXCEPT ![self] = NoTools]
                           /\ run' = [run EXCEPT ![self] = NoRun]
                           /\ outcome' = [outcome EXCEPT ![self] = None]
                           /\ startGen' = [startGen EXCEPT ![self] = 0]
                           /\ authGen' = [authGen EXCEPT ![self] = 0]
                           /\ runCur' = [runCur EXCEPT ![self] = 0]
                           /\ cancelled' = [cancelled EXCEPT ![self] = FALSE]
                           /\ callGen' = [callGen EXCEPT ![self] = g]
                           /\ IF semOf[g] = 0
                                 THEN /\ pc' = [pc EXCEPT ![self] = "T_run"]
                                 ELSE /\ pc' = [pc EXCEPT ![self] = "T_acquire"]
                /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                snapMu, semOf, inFlight, waitQ, ready, cur, 
                                localSrv, doneGen, due, restart, last, cfg, 
                                addQ, localTools >>

T_acquire(self) == /\ pc[self] = "T_acquire"
                   /\ LET g == callGen[self] IN
                        LET s == semOf[g] IN
                          IF cancelled[self]
                             THEN /\ callGen' = [callGen EXCEPT ![self] = 0]
                                  /\ outcome' = [outcome EXCEPT ![self] = "cancelled"]
                                  /\ pc' = [pc EXCEPT ![self] = "Reply"]
                                  /\ UNCHANGED << inFlight, waitQ >>
                             ELSE /\ IF inFlight[s] < Limit[snapCfg[g]] /\ waitQ[s] = << >>
                                        THEN /\ inFlight' = [inFlight EXCEPT ![s] = inFlight[s] + 1]
                                             /\ pc' = [pc EXCEPT ![self] = "T_run"]
                                             /\ waitQ' = waitQ
                                        ELSE /\ waitQ' = [waitQ EXCEPT ![s] = Append(waitQ[s], self)]
                                             /\ pc' = [pc EXCEPT ![self] = "T_wait"]
                                             /\ UNCHANGED inFlight
                                  /\ UNCHANGED << outcome, callGen >>
                   /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                   snapMu, semOf, ready, cancelled, cur, 
                                   localSrv, doneGen, due, restart, last, cfg, 
                                   addQ, localTools, secret, op, snap, servers, 
                                   hit, opened, todoS, sname, todoK, key, 
                                   grant, view, run, startGen, authGen, runCur >>

T_wait(self) == /\ pc[self] = "T_wait"
                /\ ready[self] \/ cancelled[self]
                /\ IF cancelled[self]
                      THEN /\ LET g == callGen[self] IN
                                LET s == semOf[g] IN
                                  LET lim == Limit[snapCfg[g]] IN
                                    LET front == ~ready[self] /\ Head(waitQ[s]) = self IN
                                      LET q == IF ready[self] THEN waitQ[s] ELSE Without(waitQ[s], self) IN
                                        LET n == IF ready[self] THEN inFlight[s] - 1 ELSE inFlight[s] IN
                                          LET k == IF ready[self] \/ (front /\ n < lim) THEN Wake(q, n, lim) ELSE 0 IN
                                            /\ inFlight' = [inFlight EXCEPT ![s] = n + k]
                                            /\ waitQ' = [waitQ EXCEPT ![s] = Waiting(q, k)]
                                            /\ ready' = [c \in Clients |-> c # self /\ (ready[c] \/ c \in Woken(q, k))]
                           /\ callGen' = [callGen EXCEPT ![self] = 0]
                           /\ outcome' = [outcome EXCEPT ![self] = "cancelled"]
                           /\ pc' = [pc EXCEPT ![self] = "Reply"]
                      ELSE /\ ready' = [ready EXCEPT ![self] = FALSE]
                           /\ pc' = [pc EXCEPT ![self] = "T_run"]
                           /\ UNCHANGED << inFlight, waitQ, outcome, callGen >>
                /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                snapMu, semOf, cancelled, cur, localSrv, 
                                doneGen, due, restart, last, cfg, addQ, 
                                localTools, secret, op, snap, servers, hit, 
                                opened, todoS, sname, todoK, key, grant, view, 
                                run, startGen, authGen, runCur >>

T_run(self) == /\ pc[self] = "T_run"
               /\ TRUE
               /\ pc' = [pc EXCEPT ![self] = "T_release"]
               /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                               snapMu, semOf, inFlight, waitQ, ready, 
                               cancelled, cur, localSrv, doneGen, due, restart, 
                               last, cfg, addQ, localTools, secret, op, snap, 
                               servers, hit, opened, todoS, sname, todoK, key, 
                               grant, view, run, outcome, startGen, authGen, 
                               runCur, callGen >>

T_release(self) == /\ pc[self] = "T_release"
                   /\ LET g == callGen[self] IN
                        LET s == semOf[g] IN
                          LET lim == Limit[snapCfg[g]] IN
                            LET q == IF s = 0 THEN << >> ELSE waitQ[s] IN
                              LET k == IF s = 0 THEN 0 ELSE Wake(q, inFlight[s] - 1, lim) IN
                                IF s # 0
                                   THEN /\ inFlight' = [inFlight EXCEPT ![s] = inFlight[s] - 1 + k]
                                        /\ waitQ' = [waitQ EXCEPT ![s] = Waiting(q, k)]
                                        /\ ready' = [c \in Clients |-> ready[c] \/ c \in Woken(q, k)]
                                   ELSE /\ TRUE
                                        /\ UNCHANGED << inFlight, waitQ, ready >>
                   /\ callGen' = [callGen EXCEPT ![self] = 0]
                   /\ pc' = [pc EXCEPT ![self] = "Done"]
                   /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                                   snapMu, semOf, cancelled, cur, localSrv, 
                                   doneGen, due, restart, last, cfg, addQ, 
                                   localTools, secret, op, snap, servers, hit, 
                                   opened, todoS, sname, todoK, key, grant, 
                                   view, run, outcome, startGen, authGen, 
                                   runCur >>

Reply(self) == /\ pc[self] = "Reply"
               /\ secret' = [secret EXCEPT ![self] = None]
               /\ op' = [op EXCEPT ![self] = None]
               /\ snap' = [snap EXCEPT ![self] = 0]
               /\ servers' = [servers EXCEPT ![self] = {}]
               /\ hit' = [hit EXCEPT ![self] = FALSE]
               /\ opened' = [opened EXCEPT ![self] = {}]
               /\ todoS' = [todoS EXCEPT ![self] = {}]
               /\ sname' = [sname EXCEPT ![self] = None]
               /\ todoK' = [todoK EXCEPT ![self] = {}]
               /\ key' = [key EXCEPT ![self] = None]
               /\ grant' = [grant EXCEPT ![self] = NoGrant]
               /\ view' = [view EXCEPT ![self] = NoTools]
               /\ run' = [run EXCEPT ![self] = NoRun]
               /\ outcome' = [outcome EXCEPT ![self] = None]
               /\ startGen' = [startGen EXCEPT ![self] = 0]
               /\ authGen' = [authGen EXCEPT ![self] = 0]
               /\ runCur' = [runCur EXCEPT ![self] = 0]
               /\ cancelled' = [cancelled EXCEPT ![self] = FALSE]
               /\ pc' = [pc EXCEPT ![self] = "Done"]
               /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, 
                               snapMu, semOf, inFlight, waitQ, ready, cur, 
                               localSrv, doneGen, due, restart, last, cfg, 
                               addQ, localTools, callGen >>

client(self) == Begin(self) \/ A_lock1(self) \/ A_read(self)
                   \/ A_unlock1(self) \/ V_verify(self) \/ A_lock2(self)
                   \/ A_write(self) \/ A_unlock2(self) \/ G_build(self)
                   \/ L_lookup(self) \/ T_args(self) \/ T_acquire(self)
                   \/ T_wait(self) \/ T_run(self) \/ T_release(self)
                   \/ Reply(self)

C_cancel == /\ pc["caller"] = "C_cancel"
            /\ \E c \in {x \in Clients : pc[x] \in {"T_acquire", "T_wait"} /\ ~cancelled[x]}:
                 cancelled' = [cancelled EXCEPT ![c] = TRUE]
            /\ pc' = [pc EXCEPT !["caller"] = "C_cancel"]
            /\ UNCHANGED << mode, file, sig, events, snapCfg, verified, snapMu, 
                            semOf, inFlight, waitQ, ready, cur, localSrv, 
                            doneGen, due, restart, last, cfg, addQ, localTools, 
                            secret, op, snap, servers, hit, opened, todoS, 
                            sname, todoK, key, grant, view, run, outcome, 
                            startGen, authGen, runCur, callGen >>

caller == C_cancel

Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == operator \/ reloader \/ caller
           \/ (\E self \in Clients: client(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(reloader)
        /\ \A self \in Clients : WF_vars(client(self))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

-----------------------------------------------------------------------------
Gens == 1..Len(snapCfg)

Lim(g)     == Limit[snapCfg[g]]
Sems       == 1..Len(inFlight)
SemGens(s) == {g \in Gens : semOf[g] = s}
SemLim(s)  == Lim(CHOOSE g \in SemGens(s) : TRUE)
Calls(s)   == {c \in Clients : callGen[c] # 0 /\ semOf[callGen[c]] = s}
Running(s) == {c \in Calls(s) : pc[c] = "T_run"}
Holding(s) ==
  {c \in Calls(s) :
     \/ pc[c] \in {"T_run", "T_release"}
     \/ pc[c] = "T_wait" /\ ready[c]}
Waiters(s) == {c \in Calls(s) : pc[c] = "T_wait"}
Queued(s)  == {waitQ[s][i] : i \in 1..Len(waitQ[s])}

InCache      == {"A_read", "A_unlock1", "A_write", "A_unlock2"}
Applying     == pc["reloader"] \in {"A_store", "A_add", "A_remove"}

TypeOK ==
  /\ mode \in Modes
  /\ file \in Files
  /\ sig \in BOOLEAN /\ restart \in BOOLEAN
  /\ events \in 0..MaxEvents /\ due \in Nat
  /\ Len(verified) = Len(snapCfg) /\ Len(snapMu) = Len(snapCfg)
  /\ \A g \in Gens : snapMu[g] \in Clients \cup {Free}
  /\ Len(semOf) = Len(snapCfg) /\ Len(waitQ) = Len(inFlight)
  /\ \A g \in Gens : semOf[g] \in 0..Len(inFlight)
  /\ \A s \in Sems :
       /\ SemGens(s) # {}
       /\ inFlight[s] \in 0..SemLim(s) /\ Queued(s) \subseteq Clients
  /\ ready \in [Clients -> BOOLEAN] /\ cancelled \in [Clients -> BOOLEAN]
  /\ cur = Len(snapCfg)
  /\ doneGen \in {cur, cur - 1} /\ doneGen >= 1
  /\ \A t \in AllTools : localSrv[t] \in 0..cur
  /\ last \in Versions /\ cfg \in ValidVersions
  /\ \A c \in Clients :
       /\ secret[c] \in Presentable /\ op[c] \in Ops \cup {None}
       /\ snap[c] \in 0..cur /\ authGen[c] \in 0..cur
       /\ startGen[c] \in 0..cur
       /\ servers[c] \subseteq Servers /\ opened[c] \subseteq Servers
       /\ hit[c] \in BOOLEAN /\ (hit[c] => pc[c] = "A_unlock1")
       /\ todoS[c] \subseteq Servers /\ todoK[c] \subseteq AllKeys
       /\ sname[c] \in Servers \cup {None} /\ key[c] \in AllKeys \cup {None}
       /\ (key[c] # None) <=> (pc[c] = "V_verify")
       /\ grant[c].snap \in 0..cur /\ grant[c].servers \subseteq Servers
       /\ \A t \in AllTools : view[c][t] \in 0..cur
       /\ run[c].name \in AllTools \cup {None} /\ run[c].gen \in 0..cur
       /\ outcome[c] \in {None, "401", "list", "unknown", "badargs", "cancelled"}
       /\ callGen[c] \in 0..cur
       /\ (callGen[c] # 0) <=> (pc[c] \in {"T_acquire", "T_wait", "T_run", "T_release"})

-----------------------------------------------------------------------------
CacheMutex ==
  \A c \in Clients, g \in Gens :
    (snapMu[g] = c) <=> (pc[c] \in InCache /\ snap[c] = g)

VerifySound ==
  \A c \in Clients : pc[c] = "V_verify" =>
    /\ mode = "http" /\ snap[c] = authGen[c]
    /\ secret[c] \notin {None, Malformed}
    /\ snapMu[snap[c]] # c
    /\ key[c] \in Keys(snapCfg[snap[c]], sname[c])
    /\ todoK[c] \subseteq Keys(snapCfg[snap[c]], sname[c]) \ {key[c]}
    /\ secret[c] \notin Keys(snapCfg[snap[c]], sname[c]) \ (todoK[c] \cup {key[c]})
    /\ todoS[c] \subseteq KeyedServers(snapCfg[snap[c]]) \ {sname[c]}
    /\ opened[c] =
         {s \in KeyedServers(snapCfg[snap[c]]) \ (todoS[c] \cup {sname[c]}) :
            secret[c] \in Keys(snapCfg[snap[c]], s)}

AuthSound ==
  \A c \in Clients : mode = "http" =>
    /\ \A s \in grant[c].servers : Opens(snapCfg[authGen[c]], secret[c], s)
    /\ \A t \in AllTools :
         view[c][t] # 0 => Opens(snapCfg[authGen[c]], secret[c], ServerOf[t])
    /\ run[c] # NoRun => Opens(snapCfg[authGen[c]], secret[c], ServerOf[run[c].name])

AuthExact ==
  \A c \in Clients : mode = "http" =>
    /\ grant[c] # NoGrant =>
         grant[c].servers = {s \in Servers : Opens(snapCfg[authGen[c]], secret[c], s)}
    /\ outcome[c] = "401" =>
         /\ secret[c] # None
         /\ \A s \in Servers : secret[c] \notin Keys(snapCfg[authGen[c]], s)

CacheConsistent ==
  \A g \in Gens, k \in Presentable :
    verified[g][k].hit =>
      /\ verified[g][k].opened # {}
      /\ verified[g][k].opened = {s \in Servers : k \in Keys(snapCfg[g], s)}

CacheReadSound ==
  \A c \in Clients : (pc[c] = "A_unlock1" /\ hit[c]) =>
    /\ opened[c] # {}
    /\ opened[c] = {s \in Servers : secret[c] \in Keys(snapCfg[snap[c]], s)}

SameGeneration ==
  \A c \in Clients : mode = "http" =>
    /\ grant[c] # NoGrant => grant[c].snap = authGen[c]
    /\ \A t \in AllTools : view[c][t] \in {0, authGen[c]}
    /\ run[c] # NoRun =>
         /\ run[c].gen = authGen[c]
         /\ run[c].name \in Cfg[snapCfg[run[c].gen]][ServerOf[run[c].name]].tools

Revocation ==
  \A c \in Clients : (mode = "http" /\ authGen[c] # 0) => authGen[c] >= startGen[c]

RemovedSecretRejected ==
  \A c \in Clients : (mode = "http" /\ grant[c] # NoGrant /\ secret[c] # None) =>
    \E g \in startGen[c]..cur :
      /\ g = authGen[c]
      /\ \E s \in Servers : secret[c] \in Keys(snapCfg[g], s)

RemovedToolNotRun ==
  \A c \in Clients : run[c] # NoRun =>
    \E g \in startGen[c]..cur :
      /\ g = run[c].gen
      /\ run[c].name \in ToolsOf(snapCfg[g])

SnapshotsValid == \A g \in Gens : snapCfg[g] \in ValidVersions

InvalidKeepsConfig ==
  [][(\/ last = Invalid
      \/ last' = Invalid
      \/ pc["reloader"] = "W_wake" /\ file \in {Invalid, Missing}) =>
       UNCHANGED << cur, snapCfg, localSrv, localTools, doneGen >>]_vars

TransportFixed == [][mode' = mode]_vars

ReloadsExact ==
  Len(snapCfg) = 1 + due - (IF pc["reloader"] = "A_store" THEN 1 ELSE 0)

NoSpuriousReload == due <= events

SignalForcesReload ==
  [][(sig /\ ~sig' /\ file \in ValidVersions) =>
       (pc'["reloader"] = "A_store" /\ cfg' = file /\ last' = file)]_vars

LastApplied ==
  /\ last \in {cfg, Invalid}
  /\ Applying => last = cfg
  /\ pc["reloader"] # "A_store" => snapCfg[cur] = cfg

RestartNoted ==
  pc["reloader"] # "A_store" => (restart <=> NeedsRestart(snapCfg[cur], mode))

LocalConverged ==
  /\ mode = "http" => localSrv = NoTools
  /\ (mode = "local" /\ doneGen = cur) => localSrv = Table(snapCfg[cur], Servers, cur)

LocalUpdateWindow ==
  (mode = "local" /\ doneGen # cur) =>
    \A t \in AllTools :
      /\ localSrv[t] \in {0, doneGen, cur}
      /\ t \in ToolsOf(snapCfg[doneGen]) => localSrv[t] # 0
      /\ localSrv[t] = doneGen => t \in ToolsOf(snapCfg[doneGen])
      /\ localSrv[t] = cur => t \in ToolsOf(snapCfg[cur])

FileEventuallyLoaded ==
  \A v \in ValidVersions :
    []<>(file # v \/ (snapCfg[cur] = v /\ doneGen = cur))

RequestsComplete == <>[](\A c \in Clients : pc[c] = "Done")

SemaphoreInherited ==
  /\ \A g \in Gens : (semOf[g] = 0) <=> (Lim(g) = 0)
  /\ \A g \in Gens \ {1} : (semOf[g] = semOf[g - 1]) <=> (Lim(g) = Lim(g - 1))
  /\ \A g, h \in Gens :
       (g < h /\ semOf[g] # 0 /\ semOf[g] = semOf[h]) =>
         \A i \in g..h : semOf[i] = semOf[g]

ConcurrencyBound ==
  \A s \in Sems : Cardinality(Running(s)) <= SemLim(s)

ConcurrencyHoldsAcrossReload ==
  \A g, h \in Gens :
    (g <= h /\ Lim(g) > 0 /\ \A i \in g..h : Lim(i) = Lim(g)) =>
      Cardinality({c \in Clients : pc[c] = "T_run" /\ callGen[c] \in g..h})
        <= Lim(g)

SlotsReleased ==
  /\ \A s \in Sems : inFlight[s] = Cardinality(Holding(s))
  /\ \A c \in Clients :
       (pc[c] \in {"T_acquire", "T_wait"}) => semOf[callGen[c]] # 0

WaitQueueConsistent ==
  \A s \in Sems :
    /\ Cardinality(Queued(s)) = Len(waitQ[s])
    /\ Queued(s) = {c \in Waiters(s) : ~ready[c]}
    /\ waitQ[s] # << >> => inFlight[s] = SemLim(s)

WaitExits ==
  [][\A c \in Clients :
       (pc[c] = "T_wait" /\ pc'[c] # "T_wait") =>
         (pc'[c] = "T_run" \/ outcome'[c] = "cancelled")]_vars

WaitersAdmitted == []<>(\A s \in Sems : Waiters(s) = {})

NoRequestDeadlock ==
  (\E c \in Clients : pc[c] # "Done") => (\E c \in Clients : ENABLED client(c))

-----------------------------------------------------------------------------

ProbeHTTPNoRevokedRunAfterReload ==
  \A c \in Clients : (mode = "http" /\ run[c] # NoRun) =>
    /\ run[c].name \in ToolsOf(snapCfg[runCur[c]])
    /\ Opens(snapCfg[runCur[c]], secret[c], ServerOf[run[c].name])

ProbeLocalNoRemovedToolAfterStore ==
  \A c \in Clients : (mode = "local" /\ run[c] # NoRun) =>
    run[c].name \in ToolsOf(snapCfg[runCur[c]])

ProbeLocalListOneGeneration ==
  \A c \in Clients : (mode = "local" /\ outcome[c] = "list") =>
    \A t1, t2 \in AllTools :
      (view[c][t1] # 0 /\ view[c][t2] # 0) => view[c][t1] = view[c][t2]
=============================================================================
