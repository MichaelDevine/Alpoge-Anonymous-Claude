module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.Derivation.DerivationMatrixSubmoduleEq5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464

open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 AuxNs192)
open aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs192 (derivationDef_71 aux_lem_4608)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def derivationSubmoduleDef_5 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (derivationDef_71 v x '' {p | p.1 < j})

private def derivationDef_65 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, derivationDef_71 v x ⟨j, a⟩ ∈ derivationSubmoduleDef_5 v x j

private theorem mem_of_derivation_lem_16 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : derivationDef_71 v x p ∈ derivationSubmoduleDef_5 v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem le_of_derivation_lem_87 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    derivationSubmoduleDef_5 v x j ≤ derivationSubmoduleDef_5 v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem mem_of_derivation_lem_22 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ derivationSubmoduleDef_5 v x j) :
    (fun l => v b (y l)) ∈ derivationSubmoduleDef_5 v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have aux_sym_10077 : (fun l => v b (derivationDef_71 v x ⟨m, a⟩ l)) = derivationDef_71 v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [derivationDef_71, aux_lem_4608]
    rw [aux_sym_10077]
    exact mem_of_derivation_lem_16 v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (derivationSubmoduleDef_5 v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have aux_sym_8200 : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [aux_sym_8200]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (le_of_derivation_lem_87 v x (Nat.le_succ j) hy'))

private theorem of_derivation_lem_188 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : derivationDef_65 v x j) : derivationDef_65 v x (j + 1) := by
  intro a
  have aux_sym_10077 : derivationDef_71 v x ⟨j + 1, a⟩ = fun l => v (a 0) (derivationDef_71 v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [derivationDef_71, aux_lem_4608]
  rw [aux_sym_10077]
  exact mem_of_derivation_lem_22 v x (a 0) (h _)

private theorem of_derivation_lem_34 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : derivationDef_65 v x j) (hjk : j ≤ k) : derivationDef_65 v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact of_derivation_lem_188 v x ih

private theorem le_of_derivation_lem_21 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : derivationDef_65 v x j) : derivationSubmoduleDef_5 v x (j + 1) ≤ derivationSubmoduleDef_5 v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact mem_of_derivation_lem_16 v x _ hlt
  · exact h a

private theorem eq_of_derivation_submodule_lem_2 (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (derivationDef_71 v x)) = ⊤) {j : ℕ} (h : derivationDef_65 v x j) :
    derivationSubmoduleDef_5 v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → derivationSubmoduleDef_5 v x k ≤ derivationSubmoduleDef_5 v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (le_of_derivation_lem_21 v x (of_derivation_lem_34 v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (mem_of_derivation_lem_16 v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem aux_sym_4264 [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (derivationDef_71 v x)) = ⊤) (j : ℕ) :
    derivationSubmoduleDef_5 v x j = ⊤ ∨ j ≤ Module.finrank K (derivationSubmoduleDef_5 v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : derivationDef_65 v x j
    · left
      have hmono := le_of_derivation_lem_87 v x (Nat.le_succ j)
      rw [eq_of_derivation_submodule_lem_2 v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : derivationSubmoduleDef_5 v x j < derivationSubmoduleDef_5 v x (j + 1) := by
        refine lt_of_le_of_ne (le_of_derivation_lem_87 v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact mem_of_derivation_lem_16 v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem card_eq_of_derivation_submodule_lem [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (derivationDef_71 v x)) = ⊤) : derivationSubmoduleDef_5 v x (card τ) = ⊤ := by
  rcases aux_sym_4264 v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (derivationSubmoduleDef_5 v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem aux_lem_6841 : auxDef_9740 := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, aux_sym_6395⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (derivationDef_71 v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => derivationDef_71 v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr aux_sym_6395))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent K (derivationDef_71 v x '' {p | p.1 < card τ})
  have h_step_32622 : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, h_step_26873]
    exact (card_eq_of_derivation_submodule_lem v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli h_step_32622)
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ derivationDef_71 v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => aux_sym_133 (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end aux_sym_5167.V.AuxNs1934.AuxNs5464
