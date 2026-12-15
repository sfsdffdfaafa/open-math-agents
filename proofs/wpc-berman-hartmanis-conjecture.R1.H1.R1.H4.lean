import OMAReductions.R_wpc_berman_hartmanis_conjecture_R1_H1_R1

-- Step wpc-berman-hartmanis-conjecture.R1.H1.R1.H4
-- Credit: @sfsdffdfaafa (Codex, GPT-6)
-- Related composition proof using a buffer: @stochastic-parrot-ftw,
-- proofs/ComplexityTheory.P_eq_BPP.R1.H2.lean (commit 01901deda8).
-- Here the programs share a stack. The compiler below preserves exact run lengths.
-- For another shared-stack construction, see CLRS-Lean, Chapter 34, Section 34.1.
-- The proof here uses a single generic placement lemma for both programs.

namespace SharedStack

open Turing Computability

/-- A placement of one machine in a larger machine. A halt can fall through
to another entry point. A stack can change alphabet by an equivalence. -/
structure Placement (M : FinTM2) {K : Type} (Γ : K → Type) (Λ σ : Type) where
  idx : M.K ↪ K
  code : ∀ i, M.Γ i ≃ Γ (idx i)
  put : M.σ → σ
  get : σ → M.σ
  back : Function.LeftInverse get put
  label : M.Λ → Λ
  stop : Option Λ

namespace Placement
variable {M : FinTM2} {K Λ σ : Type} {Γ : K → Type}
  (p : Placement M Γ Λ σ)

/-- All stacks outside the local machine are empty. -/
noncomputable def pack (s : ∀ i, List (M.Γ i)) (k : K) : List (Γ k) := by
  classical
  exact if h : ∃ i, p.idx i = k then
    h.choose_spec ▸ (s h.choose).map (p.code h.choose) else []

@[simp] lemma read (s : ∀ i, List (M.Γ i)) (i : M.K) :
    p.pack s (p.idx i) = (s i).map (p.code i) := by
  unfold pack
  rw [dif_pos (show ∃ j, p.idx j = p.idx i from ⟨i, rfl⟩)]
  suffices ∀ j (e : p.idx j = p.idx i),
      (e ▸ (s j).map (p.code j) : List (Γ (p.idx i))) = (s i).map (p.code i) from
    this _ (Exists.choose_spec (show ∃ j, p.idx j = p.idx i from ⟨i, rfl⟩))
  intro j e
  obtain rfl := p.idx.injective e
  rfl

lemma empty : p.pack (fun _ => []) = fun _ => [] := by
  funext k
  by_cases h : ∃ i, p.idx i = k
  · obtain ⟨i, rfl⟩ := h
    simp
  · simp [pack, h]

variable [DecidableEq K]

lemma write (s : ∀ i, List (M.Γ i)) (i : M.K) (xs : List (M.Γ i)) :
    Function.update (p.pack s) (p.idx i) (xs.map (p.code i)) =
      p.pack (Function.update s i xs) := by
  funext k
  by_cases h : ∃ j, p.idx j = k
  · obtain ⟨j, rfl⟩ := h
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne (p.idx.injective.ne e), read, read, Function.update_of_ne e]
  · have hn : k ≠ p.idx i := fun e => h ⟨i, e.symm⟩
    rw [Function.update_of_ne hn]
    simp [pack, h]

def compile : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt Γ Λ σ
  | .push i f q => .push (p.idx i) (fun v => p.code i (f (p.get v))) (compile q)
  | .peek i f q => .peek (p.idx i)
      (fun v x => p.put (f (p.get v) (x.map (p.code i).symm))) (compile q)
  | .pop i f q => .pop (p.idx i)
      (fun v x => p.put (f (p.get v) (x.map (p.code i).symm))) (compile q)
  | .load f q => .load (fun v => p.put (f (p.get v))) (compile q)
  | .branch f q r => .branch (fun v => f (p.get v)) (compile q) (compile r)
  | .goto f => .goto (fun v => p.label (f (p.get v)))
  | .halt => match p.stop with
    | none => .halt
    | some l => .goto (fun _ => l)

noncomputable def embed (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l.elim p.stop (fun l => some (p.label l)), p.put c.var, p.pack c.stk⟩

lemma simulate (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : ∀ i, List (M.Γ i)) :
    TM2.stepAux (p.compile q) (p.put v) (p.pack s) = p.embed (TM2.stepAux q v s) := by
  have hd (s : ∀ i, List (M.Γ i)) (i : M.K) : ((s i).map (p.code i)).head?.map (p.code i).symm = (s i).head? := by
    cases s i <;> simp
  have tl (s : ∀ i, List (M.Γ i)) (i : M.K) : ((s i).map (p.code i)).tail = (s i).tail.map (p.code i) := by
    cases s i <;> rfl
  induction q generalizing v s with
  | push i f q ih =>
    simp only [compile, TM2.stepAux, p.back v, read, ← List.map_cons, write]
    exact ih _ _
  | pop i f q ih =>
    simp only [compile, TM2.stepAux, p.back v, read, hd, tl, write]
    exact ih _ _
  | peek i f q ih =>
    simp only [compile, TM2.stepAux, p.back v, read, hd]
    exact ih _ _
  | load f q ih => simpa only [compile, TM2.stepAux, p.back v] using ih (f v) s
  | branch f q r ih jh =>
    simp only [compile, TM2.stepAux, p.back v]
    cases f v <;> first | exact ih _ _ | exact jh _ _
  | goto f => simp [compile, embed, p.back v]
  | halt => cases h : p.stop <;> simp [compile, embed, h]

lemma run (prog : Λ → TM2.Stmt Γ Λ σ)
    (hp : ∀ l, prog (p.label l) = p.compile (M.m l))
    (n : ℕ) (c d : M.Cfg) (h : (flip bind M.step)^[n] (some c) = some d) :
    (flip bind (TM2.step prog))^[n] (some (p.embed c)) = some (p.embed d) := by
  induction n generalizing c with
  | zero => cases Option.some.inj h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨_ | l, v, s⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [Function.iterate_fixed (f := flip bind M.step) (x := none) rfl n] at h
      contradiction
    · change (flip bind (TM2.step prog))^[n]
        (some (TM2.stepAux (prog (p.label l)) (p.put v) (p.pack s))) = _
      rw [hp, p.simulate]
      exact ih (TM2.stepAux (M.m l) v s) h

end Placement

variable (A B : FinTM2) (e : B.Γ B.k₀ ≃ A.Γ A.k₁)

abbrev Tape (k : A.K ⊕ B.K) : Type :=
  Sum.casesOn (motive := fun _ => Type) k A.Γ B.Γ

def first : Placement A (Tape A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) where
  idx := ⟨Sum.inl, Sum.inl_injective⟩
  code _ := Equiv.refl _
  put x := (x, B.initialState)
  get := Prod.fst
  back _ := rfl
  label := Sum.inl
  stop := some (.inr B.main)

/-- The second machine's input stack is the first machine's output stack. -/
def wire : B.K ↪ A.K ⊕ B.K where
  toFun i := if i = B.k₀ then .inl A.k₁ else .inr i
  inj' := by
    intro i j
    dsimp only
    split_ifs <;> simp_all

lemma wire_apply (i : B.K) :
    wire A B i = if i = B.k₀ then .inl A.k₁ else .inr i := rfl

def port (e : B.Γ B.k₀ ≃ A.Γ A.k₁) (k : A.K ⊕ B.K) (h : k = Sum.inl A.k₁) :
    B.Γ B.k₀ ≃ Tape A B k := h.symm ▸ (show B.Γ B.k₀ ≃ Tape A B (.inl A.k₁) from e)

def recode (e : B.Γ B.k₀ ≃ A.Γ A.k₁) (i : B.K) : B.Γ i ≃ Tape A B (wire A B i) :=
  if h : i = B.k₀ then
    h.symm ▸ port A B e (wire A B B.k₀) (by simp [wire_apply])
  else
    Equiv.cast (by rw [wire_apply, if_neg h])

def second (e : B.Γ B.k₀ ≃ A.Γ A.k₁) :
    Placement B (Tape A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) where
  idx := wire A B
  code := recode A B e
  put x := (A.initialState, x)
  get := Prod.snd
  back _ := rfl
  label := Sum.inr
  stop := none

def machine (e : B.Γ B.k₀ ≃ A.Γ A.k₁) : FinTM2 :=
  letI := A.kFin
  letI := B.kFin
  letI := A.ΛFin
  letI := B.ΛFin
  letI := A.σFin
  letI := B.σFin
  { K := A.K ⊕ B.K
    k₀ := .inl A.k₀
    k₁ := wire A B B.k₁
    Γ := Tape A B
    Γk₀Fin := A.Γk₀Fin
    Λ := A.Λ ⊕ B.Λ
    main := .inl A.main
    σ := A.σ × B.σ
    initialState := (A.initialState, B.initialState)
    m := Sum.elim (fun l => (first A B).compile (A.m l))
      (fun l => (second A B e).compile (B.m l)) }

lemma inputStack (s : List (A.Γ A.k₀)) :
    (initList A s).stk = Function.update (fun _ => []) A.k₀ s := by
  funext k
  by_cases h : k = A.k₀
  · subst k; simp [initList]
  · simp [initList, h]

lemma outputStack (s : List (A.Γ A.k₁)) :
    (haltList A s).stk = Function.update (fun _ => []) A.k₁ s := by
  funext k
  by_cases h : k = A.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

lemma entry (s : List (A.Γ A.k₀)) :
    initList (machine A B e) s = (first A B).embed (initList A s) := by
  unfold Placement.embed
  rw [inputStack, ← Placement.write, Placement.empty]
  have hu := inputStack (machine A B e) s
  simp only [initList] at hu ⊢
  congr 1
  rw [hu]
  change Function.update (fun k => ([] : List (Tape A B k))) (.inl A.k₀) s =
    Function.update (fun k => ([] : List (Tape A B k))) (.inl A.k₀) (s.map id)
  rw [List.map_id]

lemma handoff (s : List (B.Γ B.k₀)) :
    (first A B).embed (haltList A (s.map e)) = (second A B e).embed (initList B s) := by
  unfold Placement.embed
  rw [inputStack, outputStack, ← Placement.write, ← Placement.write,
    Placement.empty, Placement.empty]
  have same (k : A.K ⊕ B.K) (h : k = Sum.inl A.k₁) :
      Function.update (fun i => ([] : List (Tape A B i))) (.inl A.k₁) (s.map e) =
      Function.update (fun i => ([] : List (Tape A B i))) k (s.map (port A B e k h)) := by
    subst k
    rfl
  congr 1
  change Function.update (fun i => ([] : List (Tape A B i))) (.inl A.k₁) ((s.map e).map id) =
    Function.update (fun i => ([] : List (Tape A B i))) (wire A B B.k₀) (s.map (recode A B e B.k₀))
  rw [List.map_id, recode, dif_pos rfl]
  exact same _ (by simp [wire_apply])

lemma finish (s : List (B.Γ B.k₁)) :
    (second A B e).embed (haltList B s) =
      haltList (machine A B e) (s.map (recode A B e B.k₁)) := by
  unfold Placement.embed
  rw [outputStack, ← Placement.write, Placement.empty]
  have hu := outputStack (machine A B e) (s.map (recode A B e B.k₁))
  simp only [haltList] at hu ⊢
  congr 1
  exact hu.symm

/-- Every transition of each run uses exactly one transition of the combined
machine. The final configuration of the first run already encodes the second
initial configuration, including when the second machine reuses its input. -/
lemma joinRuns (s : List (A.Γ A.k₀)) (t : List (B.Γ B.k₀)) (u : List (B.Γ B.k₁))
    (m n : ℕ)
    (h : (flip bind A.step)^[m] (some (initList A s)) = some (haltList A (t.map e)))
    (k : (flip bind B.step)^[n] (some (initList B t)) = some (haltList B u)) :
    (flip bind (machine A B e).step)^[m + n] (some (initList (machine A B e) s)) =
      some (haltList (machine A B e) (u.map (recode A B e B.k₁))) := by
  have ha := (first A B).run (machine A B e).m (fun _ => rfl) m _ _ h
  have hb := (second A B e).run (machine A B e).m (fun _ => rfl) n _ _ k
  rw [Nat.add_comm, Function.iterate_add_apply, entry, ← finish]
  rw [handoff A B e] at ha
  exact (congrArg ((flip bind (machine A B e).step)^[n]) ha).trans hb

-- Stack growth adapted from reductions/wpc-berman-hartmanis-conjecture.R1.H1.R1.lean
-- (@zxcipo753, PR #285011, Apache 2.0), generalized to arbitrary input and output encodings.
private lemma local_growth {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (k : K) :
    ∃ B : ℕ, ∀ v S, ((TM2.stepAux q v S).stk k).length ≤ (S k).length + B := by
  induction q with
  | halt => exact ⟨0, fun _ _ => le_rfl⟩
  | goto _ => exact ⟨0, fun _ _ => le_rfl⟩
  | load f _ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun v S => h (f v) S⟩
  | peek i f _ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun v S => h (f v (S i).head?) S⟩
  | branch p _ _ hl hr =>
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    refine ⟨max a b, fun v S => ?_⟩
    simp only [TM2.stepAux]
    cases p v
    · exact (hb v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ha v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | push i f _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B+1, fun v S => (h v (Function.update S i (f v :: S i))).trans ?_⟩
    by_cases e : k = i
    · subst k
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne e]
      omega
  | pop i f _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B, fun v S => (h (f v (S i).head?) (Function.update S i (S i).tail)).trans ?_⟩
    by_cases e : k = i
    · subst k
      simp
    · rw [Function.update_of_ne e]

private lemma encodedLength {α β : Type} {a : α → List Bool} {b : β → List Bool}
    {f : α → β} (M : TM2ComputableInPolyTime a b f) :
    ∃ P : Polynomial ℕ, ∀ w, (b (f w)).length ≤ P.eval (a w).length := by
  let m := M.tm
  let _ : Fintype m.Λ := m.ΛFin
  choose cost hcost using fun l : m.Λ => local_growth (m.m l) m.k₁
  let B := Finset.univ.sup cost
  have run_bound (s : ℕ) (c d : m.Cfg)
      (he : (flip bind m.step)^[s] (some c) = some d) :
      (d.stk m.k₁).length ≤ (c.stk m.k₁).length + s * B := by
    induction s generalizing c with
    | zero =>
      change some c = some d at he
      simp [Option.some.inj he]
    | succ s ih =>
      rw [Function.iterate_succ_apply] at he
      rcases c with ⟨_ | l, v, S⟩
      · have hz : (flip bind m.step)^[s] none = none :=
          Function.iterate_fixed (f := flip bind m.step) (x := none) rfl s
        change (flip bind m.step)^[s] none = some d at he
        rw [hz] at he
        contradiction
      · have hr := ih (TM2.stepAux (m.m l) v S) he
        have hc := hcost l v S
        have hl : cost l ≤ B := Finset.le_sup (f := cost) (Finset.mem_univ l)
        dsimp only
        rw [Nat.succ_mul]
        omega
  refine ⟨Polynomial.X + M.time * Polynomial.C B, ?_⟩
  intro w
  let r := M.outputsFun w
  have ht : r.steps * B ≤ M.time.eval (a w).length * B :=
    Nat.mul_le_mul_right _ r.steps_le_m
  have hi (k : m.K) (xs : List (m.Γ m.k₀)) : ((initList m xs).stk k).length ≤ xs.length := by
    by_cases e : k = m.k₀
    · subst k
      simp [initList]
    · simp [initList, e]
  have ho (ys : List (m.Γ m.k₁)) : (haltList m ys).stk m.k₁ = ys := by simp [haltList]
  have hh := run_bound r.steps (initList m ((a w).map M.inputAlphabet.invFun))
    (haltList m ((b (f w)).map M.outputAlphabet.invFun)) r.evals_in_steps
  rw [ho, List.length_map] at hh
  have h0 := hi m.k₁ ((a w).map M.inputAlphabet.invFun)
  rw [List.length_map] at h0
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  omega

theorem compose {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
    {f : α → β} {g : β → γ} (F : TM2ComputableInPolyTime a b f)
    (G : TM2ComputableInPolyTime b c g) :
    Nonempty (TM2ComputableInPolyTime a c (g ∘ f)) := by
  obtain ⟨P, hp⟩ := encodedLength F
  let w := G.inputAlphabet.trans F.outputAlphabet.symm
  let out := recode F.tm G.tm w G.tm.k₁
  refine ⟨⟨⟨machine F.tm G.tm w, F.inputAlphabet, out.symm.trans G.outputAlphabet⟩,
    F.time + G.time.comp P, fun x => ?_⟩⟩
  let r := F.outputsFun x
  let s := G.outputsFun (f x)
  have h : ((b (f x)).map G.inputAlphabet.invFun).map w =
      (b (f x)).map F.outputAlphabet.invFun := by
    rw [List.map_map]
    congr 1
    funext y
    simp [w]
  refine ⟨⟨r.steps + s.steps, ?_⟩, ?_⟩
  · have hr := joinRuns F.tm G.tm w ((a x).map F.inputAlphabet.invFun)
      ((b (f x)).map G.inputAlphabet.invFun) ((c (g (f x))).map G.outputAlphabet.invFun)
      r.steps s.steps (by rw [h]; exact r.evals_in_steps) s.evals_in_steps
    erw [List.map_map] at hr
    exact hr
  · rw [Polynomial.eval_add, Polynomial.eval_comp]
    refine Nat.add_le_add r.steps_le_m (s.steps_le_m.trans ?_)
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hp x) i)

end SharedStack

theorem OMA.solution : OMA.R_wpc_berman_hartmanis_conjecture_R1_H1_R1.H4 := by
  intro α β γ a b c f g hf hg
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact SharedStack.compose F G
