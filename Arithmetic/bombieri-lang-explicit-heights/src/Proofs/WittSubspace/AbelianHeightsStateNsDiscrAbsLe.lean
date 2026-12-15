import Proofs.WittSubspace.AbelianHeightsStateNsLogHeightSubmodule
import Proofs.WittSubspace.PolynomialRingsNs106Prod66

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open WittSubspaceNs424 NumberField Height MvPolynomial Module V V.PolynomialRingsNs106 V.PolynomialRingsNs106.WittSubspaceNs962

namespace WittSubspaceNs292

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem witt_subspace_le_lem_94 {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ IsMvpolyPolyFinPlaceExistsPred2 β Λ x := by
  unfold IsMvpolyPolyFinPlaceExistsPred2
  refine finsum_nonneg fun w => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem witt_subspace_eq_lem_1986 {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) {c : B → F}
    (hc : ∀ b, c b ≠ 0) : IsMvpolyPolyFinPlaceExistsPred2 β Λ (fun l => c (β l) * x l) = IsMvpolyPolyFinPlaceExistsPred2 β Λ x := by
  have key : ∀ (w : FinitePlace F) (l l' : ι), β l' = β l →
      (w (c (β l) * x l) < w (c (β l') * x l') ↔ w (x l) < w (x l')) := by
    intro w l l' h
    rw [h, map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left (FinitePlace.pos_iff.mpr (hc _))
  classical
  unfold IsMvpolyPolyFinPlaceExistsPred2
  refine finsum_congr fun w => if_congr ?_ rfl rfl
  exact exists_congr fun l => and_congr_right fun _ => exists_congr fun l' => and_congr_right fun h => key w l l' h

theorem witt_subspace_eq_lem_2748 (S : System) {F : Type} [Field F] [NumberField F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (b : S.B) : logHeightDef S.β (fun l => c (S.β l) * x l) b = logHeightDef S.β x b := by
  simp only [logHeightDef]
  rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
    funext fun l => by simp [l.2]]
  exact logHeight_smul_eq_logHeight _ (hc b)

theorem witt_subspace_eq_lem_420 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) {I J : S.σ → S.σ ⊕ S.ν}
    (hI : S.β ∘ I = S.β ∘ Sum.inl) (matrix_eq_zero_lem_168 : S.β ∘ J = S.β ∘ Sum.inl) :
    abelianHeightsDef_496 Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) I J =
      abelianHeightsDef_496 Λ x v I J := by
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)).det =
      (Matrix.of fun s t => v s (I t)).det := by
    have hM : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)) =
        Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I t)) *
          Matrix.diagonal (fun t => c (S.β (.inl t))) := by
      ext s t
      have h_le_hyp_15188 : S.β (I t) = S.β (.inl t) := congrFun hI t
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, h_le_hyp_15188]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp [hc]
  simp only [abelianHeightsDef_496]
  rw [diff_det_eq_of_matrix_lem_6]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · have h_le_hyp_15188 : S.β (I t) = S.β (.inl t) := congrFun hI t
    have hJt : S.β (J t) = S.β (.inl t) := congrFun matrix_eq_zero_lem_168 t
    rw [h_le_hyp_15188, hJt, mul_div_mul_left _ _ (hc _)]
  · rfl

theorem witt_subspace_eq_lem_184 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] {c : S.B → F}
    (hc : ∀ b, c b ≠ 0) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) :
    logHeightSubmoduleDetDef S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
      logHeightSubmoduleDetDef S Λ x v := by
  unfold logHeightSubmoduleDetDef
  congr 1
  funext p
  exact witt_subspace_eq_lem_420 S Λ hc x v p.2.1 p.2.2

theorem witt_subspace_eq_lem_3332 (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.MatrixLinearNs104 x v) :
    S.MatrixLinearNs104 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
  choose k hk using S.homogeneous
  have diff_deriv_eq_lem_12 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (prodDef_66 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (deriv_eq_of_mvpoly_poly_lem_54 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_46 (hk i), h1, mul_zero]
  · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
        Matrix.diagonal (fun i => prodDef_66 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
          Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, diff_deriv_eq_lem_12]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => mvpoly_poly_ne_zero_lem_322 hc _) h2)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
  · beta_reduce
    rw [h3]
    split_ifs with h
    · subst h
      simp [hc]
    · simp
  · beta_reduce
    have h_abs_hyp_36 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
        ((c (S.β (.inl s)))⁻¹ * prodDef_66 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
      rw [diff_deriv_eq_lem_12]
      have := hc (S.β l)
      field_simp
    rw [Finset.sum_congr rfl fun l _ => h_abs_hyp_36 l, ← Finset.mul_sum, h4, mul_zero]

theorem witt_subspace_prop_lem_950 (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {e e' : ℕ}
    (he : e ≤ e') {x : S.σ ⊕ S.ν → F} (h : S.Exceptional e (fun l => c (S.β l) * x l)) : S.Exceptional e' x := by
  obtain ⟨H, h_ne_zero_hyp_280, hHs, h_step_hyp_24646⟩ := h
  refine ⟨H, h_ne_zero_hyp_280, convex_measure_le_lem_1580 he hHs, ?_⟩
  obtain ⟨polynomialRingsDef_150, h_le_hyp_1824⟩ := hHs.1
  have hs := matrix_linear_eq_of_mvpoly_poly_lem_46 (β := S.β ∘ Sum.inl) h_le_hyp_1824 c (x ∘ Sum.inl)
  have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = prodDef_66 c polynomialRingsDef_150 * aeval (x ∘ Sum.inl) H := hs
  rw [h_step_hyp_24646] at hs'
  exact (mul_eq_zero.mp hs'.symm).resolve_left (mvpoly_poly_ne_zero_lem_322 hc _)

end WittSubspaceNs292

open WittSubspaceNs292

theorem witt_subspace_eq_lem_176 : WittSubspaceNs292 := by
  intro S Λ 𝒟 a b ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ _ _ _ => Or.inr ?_⟩
    have : Subsingleton {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) //
        S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} :=
      ⟨fun p q => Subtype.ext (Prod.ext (funext fun s => (hσ.false s).elim) (funext fun s => (hσ.false s).elim))⟩
    rw [logHeightSubmoduleDetDef, logHeight_eq_zero_of_subsingleton]
    have h1 := witt_subspace_le_lem_94 S.β Λ x
    have h2 : 0 ≤ (a : ℝ) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) (discr_abs_le_lem_22 F)
    have h3 : 0 ≤ ε * ∑ k, logHeightDef S.β x k := mul_nonneg hε.le (Finset.sum_nonneg fun k _ => logHeight_nonneg _)
    have h4 : 0 ≤ ∑ s, logHeightDef S.β x (S.β (.inl s)) := Finset.sum_nonneg fun s _ => logHeight_nonneg _
    simp only [zero_mul, add_zero]
    linarith
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ k, ∃ s, (∃ t, S.β (.inl t) = k) → S.β (.inl s) = k := fun k => by
    by_cases h : ∃ t, S.β (.inl t) = k
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.IsWittSubspaceEqPred1426 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hd hΛ hx _ => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, mvpoly_poly_prop_lem_158 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun k => (x (.inl (lead k)))⁻¹ with h_step_hyp_13634
  have hc : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (hz _)
  have h_step_hyp_58122 : S.IsWittSubspaceNeZeroPred14 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_step_hyp_13634]
    exact inv_mul_cancel₀ (hz _)
  have h_eq_hyp_8132 : ∀ l ∈ Λ, c (S.β l) * x l ≠ 0 := fun l hl => mul_ne_zero (hc _) (hΛ l hl)
  rcases hB F _ _ hd h_eq_hyp_8132 (witt_subspace_eq_lem_3332 S hc hx) h_step_hyp_58122 with hE | hle
  · exact Or.inl (witt_subspace_prop_lem_950 S hc (le_max_left e 1) hE)
  · right
    simp only [witt_subspace_eq_lem_184 S Λ hc x v, witt_subspace_eq_lem_2748 S hc x, witt_subspace_eq_lem_1986 S.β Λ x hc] at hle
    exact hle

end Arithmetic2.AbelianHeightsStateNs
