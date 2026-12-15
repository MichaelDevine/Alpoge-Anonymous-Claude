module
public import Proofs.MatrixLinear.MatrixLinearNs2320DetNeZero
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2320
open Matrix

theorem sum_lt_lem_104 {τ R : Type} [Fintype τ] [LinearOrder τ] [CommRing R] (X : τ → τ → R) :
    ∑ k, ∑ l, X k l + ∑ k, ∑ l, (if k < l then (1 : R) else 0) * (X k l - X l k) =
      ∑ k, X k k + 2 * ∑ k, ∑ l, (if k < l then (1 : R) else 0) * X k l := by
  have hsplit : ∀ k l, X k l = (if k < l then (1 : R) else 0) * X k l +
      (if l < k then (1 : R) else 0) * X k l + (if k = l then X k l else 0) := by
    intro k l
    rcases lt_trichotomy k l with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  have e1 : ∑ k, ∑ l, X k l = ∑ k, ∑ l, (if k < l then (1 : R) else 0) * X k l +
      ∑ k, ∑ l, (if l < k then (1 : R) else 0) * X k l + ∑ k, X k k := by
    conv_lhs => enter [2, k, 2, l]; rw [hsplit k l]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : ∑ k, ∑ l, (if k < l then (1 : R) else 0) * X l k =
      ∑ k, ∑ l, (if l < k then (1 : R) else 0) * X k l := Finset.sum_comm
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e1, e2]
  ring

variable {F τ n : Type} [Field F] [CharZero F] [Fintype n] [DecidableEq n] [Fintype τ] [LinearOrder τ]

theorem det_exists_of_submodule_matrix_lem (B : τ → Matrix n n F) (a : n → F)
    (hB : ∀ t, (B t).IsSymm) (det_exists_lem_30 : ∀ x, (∀ t, B t *ᵥ x = 0) → x = 0)
    (hA : diagonal a ∈ Submodule.span F (Set.range B))
    (IsConvexMeasureExistsPred82 : ∀ t i i', a i = 0 → a i' = 0 → B t i i' = 0) :
    ∃ N ∈ submoduleMatrixMatrixDef_4 B, N.det ≠ 0 := by
  classical
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  let f : τ × n → n → F := fun p i => if a i = 0 then B p.1 p.2 i else 0
  obtain ⟨J, val_fld_6232, -, h_mem_hyp_2074, hind⟩ := exists_linearIndepOn_extension (K := F) (v := f)
    (linearIndepOn_empty (R := F) (v := f)) (Set.empty_subset {p : τ × n | a p.2 ≠ 0})
  have h_eq_hyp_1068 : ∀ p ∈ J, a p.2 ≠ 0 := fun p hp => val_fld_6232 hp
  have h_step_hyp_7524 : ∀ y : n → F, (∀ i, a i ≠ 0 → y i = 0) → (∀ p ∈ J, f p ⬝ᵥ y = 0) → y = 0 := by
    intro y hy matrix_eq_zero_lem_168
    let W : Submodule F (n → F) :=
      { carrier := {v | v ⬝ᵥ y = 0}
        add_mem' := fun {u v} hu core_arithmetic_eq_lem_15176 => by simp_all [add_dotProduct]
        zero_mem' := by simp
        smul_mem' := fun c v core_arithmetic_eq_lem_15176 => by simp_all [smul_dotProduct] }
    have hT : ∀ p : τ × n, a p.2 ≠ 0 → f p ⬝ᵥ y = 0 := by
      intro p hp
      have h1 : f p ∈ Submodule.span F (f '' J) := h_mem_hyp_2074 ⟨p, hp, rfl⟩
      have h2 : Submodule.span F (f '' J) ≤ W :=
        Submodule.span_le.mpr (by rintro _ ⟨q, hq, rfl⟩; exact matrix_eq_zero_lem_168 q hq)
      exact h2 h1
    apply det_exists_lem_30
    intro t
    funext j
    simp only [mulVec, dotProduct, Pi.zero_apply]
    by_cases hj : a j = 0
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : a i = 0
      · rw [IsConvexMeasureExistsPred82 t j i hj hi, zero_mul]
      · rw [hy i hi, mul_zero]
    · rw [← hT (t, j) hj]
      simp only [dotProduct, f]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : a i = 0
      · simp [hi]
      · simp [hi, hy i hi]
  let coreArithmeticDef_926 : τ → n → F := fun k j => if (k, j) ∈ J then (a j)⁻¹ else 0
  let h_step_hyp_20830 : τ → τ → n → F := fun k l j => if (k, j) ∈ J ∧ (l, j) ∈ J then (a j)⁻¹ else 0
  let σ : τ → τ → F := fun k l => if k < l then 1 else 0
  let M₁ : Matrix n n F := ∑ k, (B k * diagonal (coreArithmeticDef_926 k) * diagonal a - diagonal a * diagonal (coreArithmeticDef_926 k) * B k)
  let M₂ : Matrix n n F := ∑ k, ∑ l, σ k l •
    (B k * diagonal (h_step_hyp_20830 k l) * B l - B l * diagonal (h_step_hyp_20830 k l) * B k)
  have hM₁ : M₁ ∈ submoduleMatrixMatrixDef_4 B :=
    Submodule.sum_mem _ fun k _ => matrix_linear_mem_of_submodule_matrix_lem_10 B k _ hA
  have hM₂ : M₂ ∈ submoduleMatrixMatrixDef_4 B :=
    Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, l, _, rfl⟩))
  have hA' : diagonal a ∈ submoduleMatrixMatrixDef_4 B := submodule_le_of_matrix_lem_2 B hA
  have h_step_hyp_8964 : ∀ v : n → F, M₁ *ᵥ v = ∑ k, (B k *ᵥ (diagonal (coreArithmeticDef_926 k) *ᵥ (diagonal a *ᵥ v)) -
      diagonal a *ᵥ (diagonal (coreArithmeticDef_926 k) *ᵥ (B k *ᵥ v))) := by
    intro v
    simp only [M₁, sum_mulVec, sub_mulVec, ← mulVec_mulVec]
  have h_step_hyp_19402 : ∀ v : n → F, M₂ *ᵥ v = ∑ k, ∑ l, σ k l • (B k *ᵥ (diagonal (h_step_hyp_20830 k l) *ᵥ (B l *ᵥ v)) -
      B l *ᵥ (diagonal (h_step_hyp_20830 k l) *ᵥ (B k *ᵥ v))) := by
    intro v
    simp only [M₂, sum_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
  suffices h_step_hyp_59480 : ∀ y₀ y₁ y₂ : n → F, diagonal a *ᵥ y₀ = 0 → diagonal a *ᵥ y₁ + M₁ *ᵥ y₀ = 0 →
      diagonal a *ᵥ y₂ + M₁ *ᵥ y₁ + M₂ *ᵥ y₀ = 0 → y₀ = 0 by
    obtain ⟨s, hs⟩ := det_ne_zero_of_matrix_lem_6 (diagonal a) M₁ M₂ h_step_hyp_59480
    exact ⟨_, add_mem (add_mem hA' (Submodule.smul_mem _ s hM₁)) (Submodule.smul_mem _ _ hM₂), hs⟩
  intro y₀ y₁ y₂ h0 h1 h2
  obtain ⟨w, hw⟩ : ∃ w : τ → n → F, ∀ l, B l *ᵥ y₀ = w l := ⟨_, fun l => rfl⟩
  have h_step_hyp_42908 : ∀ d u : n → F, diagonal d *ᵥ u = fun j => d j * u j := fun d u => funext (mulVec_diagonal d u)
  have hy₀ : ∀ j, a j ≠ 0 → y₀ j = 0 := fun j hj => by
    have := congrFun h0 j
    rw [mulVec_diagonal, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hj
  have hy₁ : ∀ j, a j ≠ 0 → y₁ j = ∑ l, coreArithmeticDef_926 l j * w l j := fun j hj => by
    have := congrFun h1 j
    rw [Pi.add_apply, h_step_hyp_8964, h0] at this
    simp only [mulVec_zero, zero_sub] at this
    simp only [hw, h_step_hyp_42908, Finset.sum_apply, Pi.neg_apply, Pi.zero_apply, Finset.sum_neg_distrib] at this
    apply mul_left_cancel₀ hj
    rw [Finset.mul_sum]
    linear_combination this
  have hsym : ∀ k l j, h_step_hyp_20830 k l j = h_step_hyp_20830 l k j := fun k l j =>
    if_congr and_comm rfl rfl
  let g : τ → n → F := fun k j => h_step_hyp_20830 k k j * w k j + 2 * ∑ l, σ k l * (h_step_hyp_20830 k l j * w l j)
  have artin_galois_le_lem_3434 : ∀ i, a i = 0 → ∑ k, ∑ j, B k i j * g k j = 0 := by
    intro i hi
    let X : τ → τ → F := fun k l => ∑ j, B k i j * (h_step_hyp_20830 k l j * w l j)
    have h2i := congrFun h2 i
    rw [Pi.add_apply, Pi.add_apply, mulVec_diagonal, hi, zero_mul, zero_add, h_step_hyp_8964, h_step_hyp_19402] at h2i
    simp only [hw, h_step_hyp_42908, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hi,
      zero_mul, mul_zero, sub_zero] at h2i
    have hX1 : ∀ k, (B k *ᵥ fun j => coreArithmeticDef_926 k j * (a j * y₁ j)) i = ∑ l, X k l := by
      intro k
      simp only [X, mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      by_cases hkj : (k, j) ∈ J
      · have haj := h_eq_hyp_1068 _ hkj
        simp only [coreArithmeticDef_926, h_step_hyp_20830, hkj, true_and, if_true]
        rw [← mul_assoc, inv_mul_cancel₀ haj, one_mul, hy₁ j haj]
      · simp [coreArithmeticDef_926, h_step_hyp_20830, hkj]
    have hX2 : ∀ k l, (B k *ᵥ fun j => h_step_hyp_20830 k l j * w l j) i = X k l := fun k l => rfl
    have h_le_hyp_8760 : ∀ k l, (B l *ᵥ fun j => h_step_hyp_20830 k l j * w k j) i = X l k := fun k l => by
      simp only [X, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym k l j]
    simp only [hX1, hX2, h_le_hyp_8760] at h2i
    rw [sum_lt_lem_104 X] at h2i
    rw [← h2i, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, X, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hg0 : ∀ p : τ × n, p ∉ J → g p.1 p.2 = 0 := by
    intro p hp
    simp [g, h_step_hyp_20830, hp]
  have hsum : ∑ x : J, g x.1.1 x.1.2 • f x = 0 := by
    calc ∑ x : J, g x.1.1 x.1.2 • f x
        = ∑ p ∈ Finset.univ.filter (· ∈ J), g p.1 p.2 • f p :=
          (Finset.sum_subtype _ (by simp) (fun p => g p.1 p.2 • f p)).symm
      _ = ∑ p, g p.1 p.2 • f p := Finset.sum_filter_of_ne fun p _ h => by
          by_contra hp
          exact h (by rw [hg0 p hp, zero_smul])
      _ = 0 := by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          by_cases hi : a i = 0
          · rw [Fintype.sum_prod_type, ← artin_galois_le_lem_3434 i hi]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [f, hi, if_true]
            rw [(hB k).apply i j, mul_comm]
          · simp [f, hi]
  have h_step_hyp_36114 : ∀ p ∈ J, g p.1 p.2 = 0 := fun p hp =>
    Fintype.linearIndependent_iff.mp hind (fun x : J => g x.1.1 x.1.2) hsum ⟨p, hp⟩
  have h_ideal_hyp_148 : ∀ p ∈ J, w p.1 p.2 = 0 := by
    by_contra h_step_hyp_23802
    push_neg at h_step_hyp_23802
    let S := Finset.univ.filter (fun p : τ × n => p ∈ J ∧ w p.1 p.2 ≠ 0)
    obtain ⟨p, hpS, h_step_hyp_17222⟩ := S.exists_max_image Prod.fst (by
      obtain ⟨p, hp, h_eq_hyp_6708⟩ := h_step_hyp_23802
      exact ⟨p, by simp [S, hp, h_eq_hyp_6708]⟩)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
    obtain ⟨h_le_hyp_14680, h_eq_hyp_6708⟩ := hpS
    have mvpoly_poly_ideal_exists_lem_42 : ∑ l, σ p.1 l * (h_step_hyp_20830 p.1 l p.2 * w l p.2) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlt : p.1 < l
      · by_cases hl : (l, p.2) ∈ J
        · have hz : w l p.2 = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            have := h_step_hyp_17222 (l, p.2) (by simp [S, hl, coeff_ne_zero_of_val_lem])
            exact absurd this (not_le.mpr hlt)
          rw [hz, mul_zero, mul_zero]
        · simp [h_step_hyp_20830, hl]
      · simp [σ, hlt]
    have hgp := h_step_hyp_36114 p h_le_hyp_14680
    have hg : g p.1 p.2 = h_step_hyp_20830 p.1 p.1 p.2 * w p.1 p.2 + 2 * ∑ l, σ p.1 l * (h_step_hyp_20830 p.1 l p.2 * w l p.2) := rfl
    rw [hg, mvpoly_poly_ideal_exists_lem_42, mul_zero, add_zero] at hgp
    simp only [h_step_hyp_20830, Prod.mk.eta, h_le_hyp_14680, and_self, if_true] at hgp
    exact h_eq_hyp_6708 ((mul_eq_zero.mp hgp).resolve_left (inv_ne_zero (h_eq_hyp_1068 p h_le_hyp_14680)))
  apply h_step_hyp_7524 y₀ hy₀
  intro p hp
  have hfp : f p ⬝ᵥ y₀ = w p.1 p.2 := by
    rw [← hw]
    simp only [dotProduct, mulVec, f]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    · simp [hi, hy₀ i hi]
  rw [hfp]
  exact h_ideal_hyp_148 p hp

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2320
