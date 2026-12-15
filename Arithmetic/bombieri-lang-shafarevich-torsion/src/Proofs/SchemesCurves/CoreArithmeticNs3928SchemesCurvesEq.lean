import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm
import Proofs.CoreArithmetic.CoreArithmeticNs3928DetNeZero

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs3928
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative

variable {F α κ : Type} [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {i : F →+* Algebraic2} {G H : IsDiffDerivNormLePred F} {t : IsPolynomialRingsExistsPred124 α (PolynomialRingsNs1702 i G)} {t' : IsPolynomialRingsExistsPred124 κ (PolynomialRingsNs1702 i H)}

theorem schemes_curves_eq_of_matrix_lem_18 (ht' : IsMatrixInjIffPred t') {f : G ⟶ H} {a b : Matrix κ α ℤ} (ha : CombinatoricsGraphNs978 t t' f a)
    (hb : CombinatoricsGraphNs978 t t' f b) : a = b := by
  ext k l
  apply core_arithmetic_eq_of_zmod_lem_188
  intro n
  have h := (ht' n).1 ((ha n (Pi.single l 1)).symm.trans (hb n (Pi.single l 1)))
  have h2 := congrFun (congrArg Multiplicative.toAdd h) k
  first
  | simpa [mulVec_single_one] using h2
  | simpa using h2
  | (simp [mulVec, dotProduct, Pi.single_apply] at h2; exact h2)

theorem schemes_curves_not_of_matrix_lem (ht : IsMatrixInjIffPred t) {f : G ⟶ H} {a : Matrix κ α ℤ} (ha : CombinatoricsGraphNs978 t t' f a)
    {v : α → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hav : a *ᵥ v = 0) : ¬ (kernel i f).Finite := by
  intro hfin
  haveI := hfin.to_subtype
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    exact core_arithmetic_eq_lem_15176 (funext h)
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (Nat.card (kernel i f) + (v j).natAbs + 1)
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hn : (n : ℕ) = p := rfl
  haveI : Fact (Nat.Prime (n : ℕ)) := ⟨hp⟩
  let w : α → ZMod n := fun k => (v k : ZMod n)
  have hw : IsAbsPropPred2 (ZMod n) a *ᵥ w = 0 := by
    funext k
    have h0 := congrArg (Int.cast : ℤ → ZMod n) (congrFun hav k)
    simp only [mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h0
    simp only [IsAbsPropPred2, mulVec, dotProduct, Matrix.map_apply, w, Pi.zero_apply]
    first | exact h0 | simpa using h0
  let φ : ZMod n → kernel i f := fun c => ⟨t n (Multiplicative.ofAdd (c • w)), by
    show t n (Multiplicative.ofAdd (c • w)) ≫ f.hom.hom = 1
    rw [ha n, Matrix.mulVec_smul, hw, smul_zero, ofAdd_zero, map_one]⟩
  have hφ : Function.Injective φ := by
    intro c c' hcc
    have h1 : Multiplicative.ofAdd (c • w) = Multiplicative.ofAdd (c' • w) :=
      (ht n).1 (congrArg Subtype.val hcc)
    have h2 := congrFun (congrArg Multiplicative.toAdd h1) j
    simp only [toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, w] at h2
    exact mul_right_cancel₀ (zmod_ne_lem_10 (v j) n hj (by omega)) h2
  have hc := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_zmod] at hc
  omega

theorem ncard_abs_le_of_finrank_lem (ht : IsMatrixInjIffPred t) {f : G ⟶ H} {δ : ℕ} (hδ : 0 < δ)
    (hk : ∀ P ∈ kernel i f, P ^ δ = 1) :
    (kernel i f).encard ≤ ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
  let n : ℕ+ := ⟨δ, hδ⟩
  have hsub : kernel i f ⊆ Set.range (t n) := fun P hP =>
    MonoidHom.mem_range.mp (((ht n).2 P).2 (hk P hP))
  calc (kernel i f).encard ≤ (Set.range (t n)).encard := by
        first | exact Set.encard_le_encard hsub | exact Set.encard_mono hsub
    _ ≤ (Set.univ : Set (Multiplicative (α → ZMod n))).encard := by
        rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
        rw [Set.encard_univ]
        exact card_zmod_eq_lem α n

end TorsionPoints.P.CoreArithmeticNs3928

open TorsionPoints.P.CoreArithmeticNs3928 in
theorem TorsionPoints.P.schemes_curves_eq_lem_3722 : TorsionPoints.CoreArithmeticNs3928 := by
  intro F α κ _ _ _ _ _ i G H t t' U X Y ht ht' hD hXY hU hfin
  obtain ⟨f, hf⟩ := hfin
  obtain ⟨a, haU, matrix_linear_mem_lem_2736, -⟩ := hD.mat f
  have hinj : ∃ a ∈ U, ∃ δ, TorsionPoints.AbelianHeightsNs216 a δ := by
    rcases det_ne_zero_of_matrix_lem_58 a with h | ⟨v, core_arithmetic_eq_lem_15176, hav⟩
    · exact ⟨a, haU, h⟩
    · exact absurd hf (schemes_curves_not_of_matrix_lem ht matrix_linear_mem_lem_2736 core_arithmetic_eq_lem_15176 hav)
  obtain ⟨b, h_subset_hyp_30, δ, h_le_hyp_14378, hδ⟩ := hU hinj
  obtain ⟨f', hf'⟩ := hD.mor b h_subset_hyp_30
  obtain ⟨b', -, h_le_hyp_12820, hk⟩ := hD.mat f'
  have h_ne_zero_hyp_1932 : b' = b := schemes_curves_eq_of_matrix_lem_18 ht' h_le_hyp_12820 hf'
  subst h_ne_zero_hyp_1932
  refine ⟨f', (ncard_abs_le_of_finrank_lem ht hδ.1 (hk δ hδ)).trans ?_⟩
  exact_mod_cast (Nat.pow_le_pow_left h_le_hyp_14378 _).trans hXY
