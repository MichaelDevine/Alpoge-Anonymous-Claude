import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.ConvexMeasureConeNs2Den

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs510.W
open MvPolynomial Set
open UniformBounds (CombinatoricsGraphNs470 ArtinGaloisNs1958 submodule_iff_lem_30)
open UniformPoints2.MatrixLinearNs652

theorem polynomial_rings_exists_lem (abelian_heights_le_lem_94 : UniformPoints2.W.IsAbsExistsPred366) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.W.ArtinGaloisStruct484 := by
  intro s k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 _ _ _ M _ x l u x1 top artin_galois_mem_lem_1100 rel polynomial_rings_exists_lem_180 _ j f hf
  have lv := matrix_linear_eq_lem_10882 k K fg σ z D polynomial_rings_iff_lem_218
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => ConvexMeasureConeNs2.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (s + 1) * (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (s + 1) * (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (s + 1) * (p q).totalDegree) (Finset.mem_univ q)⟩
  have matrix_linear_le_lem_2338 : ∀ O m t γ, ArtinGaloisNs1958 D O m t γ → O.valuation f * γ ≤ 1 → ArtinGaloisNs1958 D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ CombinatoricsGraphNs470 D l := submodule_iff_lem_30.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := polynomial_rings_exists_lem_180.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ CombinatoricsGraphNs470 D (l * n) := fun n => by
    induction n with
    | zero => exact submodule_iff_lem_30.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (CombinatoricsGraphNs470 D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ polynomial_rings_exists_lem_180.2.1 h1
  refine artin_galois_mem_lem_1100 _ _ fun O b J go => ?_
  obtain ⟨w, i, val_iff_lem_160, -⟩ := go.1.2.2
  obtain ⟨IsConvexMeasureLePred102, -, ⟨π, hπ⟩, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O w i val_iff_lem_160
  rcases hf O b J π go hπ with g | g
  · have l := he (b, J)
    rw [add_mul, one_mul] at l
    obtain ⟨tb, h1⟩ : IsTranscendenceBasis k (fun a => x (J a) / x b) ∧ O.valuation π ^ e ≤ O.valuation (aeval (fun a => x (J a) / x b) (p (b, J))) := by
      rcases go.2 with coreArithmeticDef_570 | ⟨r, i', d⟩
      · exact ⟨coreArithmeticDef_570.2.elim fun _ h => h.1.tb, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_right l)).trans ((core_arithmetic_eq_lem_4714 k K fg σ z D polynomial_rings_iff_lem_218 O _ IsConvexMeasureLePred102.2 coreArithmeticDef_570).2.2 π hπ _ (p0 (b, J)))⟩
      · exact ⟨d.1, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_left l)).trans (((abelian_heights_le_lem_94 k K fg σ z D polynomial_rings_iff_lem_218 _ x top s _ i' x1 rel r).2 O π d hπ).1 _ (p0 (b, J)))⟩
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) tb O IsConvexMeasureLePred102.2 fun a => go.1.2.1 _)
    rw [map_mul, mul_comm] at h2
    exact matrix_linear_le_lem_2338 O _ t _ (g e t ht) ((mul_le_mul_right h1 _).trans h2)
  · exact matrix_linear_le_lem_2338 O _ t _ (submodule_iff_lem_30.1 ht O IsConvexMeasureLePred102) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end UniformPoints2.CoreArithmeticNs510.W
