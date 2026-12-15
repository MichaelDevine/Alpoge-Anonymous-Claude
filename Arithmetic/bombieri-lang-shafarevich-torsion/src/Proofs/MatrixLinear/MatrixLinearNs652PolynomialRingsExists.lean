import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.ConvexMeasureConeNs2Den

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs652
open MvPolynomial Set
open UniformBounds (CombinatoricsGraphNs470 ArtinGaloisNs1958 submodule_iff_lem_30)

theorem polynomial_rings_exists_lem (artin_galois_eq_lem_6502 : UniformPoints2.IsPolynomialRingsExistsPred170) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.ArtinGaloisStruct484 := by
  intro s k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ac ne M _ x l u x1 top matrix_linear_le_lem_2338 _ polynomial_rings_exists_lem_180 _ j f hf
  obtain ⟨co, artin_galois_mem_lem_1100⟩ := artin_galois_eq_lem_6502 k K fg σ z D polynomial_rings_iff_lem_218 (Fin M) x top ac x1 matrix_linear_le_lem_2338
  have lv := matrix_linear_eq_lem_10882 k K fg σ z D polynomial_rings_iff_lem_218
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => ConvexMeasureConeNs2.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (p q).totalDegree) (Finset.mem_univ q)⟩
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
  refine artin_galois_mem_lem_1100 _ _ fun O b pd => ?_
  obtain ⟨w, i, val_iff_lem_160, -⟩ := pd.2.2
  obtain ⟨IsConvexMeasureLePred102, -, ⟨π, hπ⟩, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O w i val_iff_lem_160
  rcases hf O b π pd hπ with g | g
  · obtain ⟨J, coreArithmeticDef_570⟩ := co O b pd
    have h1 := (core_arithmetic_eq_lem_4714 k K fg σ z D polynomial_rings_iff_lem_218 O _ IsConvexMeasureLePred102.2 coreArithmeticDef_570).2.2 π hπ _ (p0 (b, J))
    obtain ⟨core_arithmetic_le_lem_1694, D', h_step_hyp_38630, -⟩ := coreArithmeticDef_570
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) h_step_hyp_38630.tb O IsConvexMeasureLePred102.2 core_arithmetic_le_lem_1694)
    rw [map_mul, mul_comm] at h2
    exact matrix_linear_le_lem_2338 O _ t _ (g e t ht)
      ((mul_le_mul_right ((pow_le_pow_right_of_le_one' hπ.2.1.le (he (b, J))).trans h1) _).trans h2)
  · exact matrix_linear_le_lem_2338 O _ t _ (submodule_iff_lem_30.1 ht O IsConvexMeasureLePred102) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end UniformPoints2.MatrixLinearNs652
