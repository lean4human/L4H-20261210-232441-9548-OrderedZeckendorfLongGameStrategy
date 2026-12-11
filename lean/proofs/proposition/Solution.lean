-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Digit.Carry.OrderedGame.Completion

open D5.S1.Digit.Carry.OrderedGame

private def upstreamAction : OrderedZeckendorfAction → Action
  | .switch => .switch
  | .ones => .ones
  | .twos => .twos
  | .split i => .split i
  | .merge i => .merge i

private def targetAction : Action → OrderedZeckendorfAction
  | .switch => .switch
  | .ones => .ones
  | .twos => .twos
  | .split i => .split i
  | .merge i => .merge i

private theorem upstreamTargetAction (a : Action) : upstreamAction (targetAction a) = a := by
  cases a <;> rfl

private theorem moveToUpstream {p a s t} (h : OrderedZeckendorfMove p a s t) :
    Move p (upstreamAction a) s t := by
  cases h with
  | switch P S i j hij => exact Move.switch P S i j hij
  | ones P S => exact Move.ones P S
  | twos P S => exact Move.twos P S
  | split P S i => exact Move.split P S i
  | merge P S i => exact Move.merge P S i

private theorem moveFromUpstream {p a s t} (h : Move p a s t) :
    OrderedZeckendorfMove p (targetAction a) s t := by
  cases h with
  | switch P S i j hij => exact OrderedZeckendorfMove.switch P S i j hij
  | ones P S => exact OrderedZeckendorfMove.ones P S
  | twos P S => exact OrderedZeckendorfMove.twos P S
  | split P S i => exact OrderedZeckendorfMove.split P S i
  | merge P S i => exact OrderedZeckendorfMove.merge P S i

private theorem priorityAgreement (a : OrderedZeckendorfAction) :
    orderedZeckendorfPriority a = priority (upstreamAction a) := by
  cases a <;> rfl

private theorem preferredAgreement (p : Nat) (a : OrderedZeckendorfAction)
    (q : Nat) (b : OrderedZeckendorfAction) :
    orderedZeckendorfPreferred p a q b ↔
      Preferred p (upstreamAction a) q (upstreamAction b) := by
  unfold orderedZeckendorfPreferred Preferred
  rw [priorityAgreement a, priorityAgreement b]

private theorem lgsMoveToUpstream {p a s t} (h : orderedZeckendorfLGSMove p a s t) :
    LGSMove p (upstreamAction a) s t := by
  refine ⟨moveToUpstream h.1, ?_⟩
  intro q b u other hp
  apply h.2 q (targetAction b) u (moveFromUpstream other)
  apply (preferredAgreement q (targetAction b) p a).mpr
  simpa only [upstreamTargetAction] using hp

private theorem lgsMoveFromUpstream {p a s t} (h : LGSMove p a s t) :
    orderedZeckendorfLGSMove p (targetAction a) s t := by
  refine ⟨moveFromUpstream h.1, ?_⟩
  intro q b u other hp
  apply h.2 q (upstreamAction b) u (moveToUpstream other)
  have hp' := (preferredAgreement q b p (targetAction a)).mp hp
  simpa only [upstreamTargetAction] using hp'

private theorem terminalToUpstream {s : List Nat} (h : orderedZeckendorfTerminal s) :
    Terminal s := by
  intro p a t move
  exact h t ⟨p, targetAction a, moveFromUpstream move⟩

private theorem terminalFromUpstream {s : List Nat} (h : Terminal s) :
    orderedZeckendorfTerminal s := by
  rintro t ⟨p, a, move⟩
  exact h p (upstreamAction a) t (moveToUpstream move)

private theorem lgsRunFromUpstream {s t k w} (h : LGSPath s t k w) :
    OrderedZeckendorfRun orderedZeckendorfLGSStep s t k := by
  induction h with
  | nil s => exact .nil s
  | cons move _ ih => exact .cons ⟨_, _, lgsMoveFromUpstream move⟩ ih

private theorem lgsRunToUpstream {s t k}
    (h : OrderedZeckendorfRun orderedZeckendorfLGSStep s t k) :
    ∃ w, LGSPath s t k w := by
  induction h with
  | nil s => exact ⟨0, .nil s⟩
  | cons step _ ih =>
    obtain ⟨_, _, move⟩ := step
    obtain ⟨w, tail⟩ := ih
    exact ⟨_, .cons (lgsMoveToUpstream move) tail⟩

private theorem legalRunToUpstream {s t k}
    (h : OrderedZeckendorfRun orderedZeckendorfStep s t k) :
    ∃ w, Path s t k w := by
  induction h with
  | nil s => exact ⟨0, .nil s⟩
  | cons step _ ih =>
    obtain ⟨_, _, move⟩ := step
    obtain ⟨w, tail⟩ := ih
    exact ⟨_, .cons (moveToUpstream move) tail⟩

theorem wishpool_solution : wishpool_target_prop := by
  have source : Conjecture17 := D5.S1.Digit.Carry.OrderedGame.result
  unfold Conjecture17 at source
  rcases source with ⟨complete, maximal⟩
  unfold wishpool_target_prop
  constructor
  · intro n hn
    obtain ⟨t, k, w, run, stop⟩ := complete n hn
    exact ⟨t, k, lgsRunFromUpstream run, terminalFromUpstream stop⟩
  · intro n hn g gl h hl gr gt hr ht
    obtain ⟨gw, gpath⟩ := lgsRunToUpstream gr
    obtain ⟨hw, hpath⟩ := legalRunToUpstream hr
    exact maximal n hn g gl gw h hl hw
      gpath (terminalToUpstream gt) hpath (terminalToUpstream ht)
