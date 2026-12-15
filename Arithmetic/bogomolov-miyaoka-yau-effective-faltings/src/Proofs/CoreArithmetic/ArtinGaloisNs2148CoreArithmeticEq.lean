import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Module

namespace CoreArithmeticNs1662

theorem core_arithmetic_eq_zero_of_finrank_card_lem {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype ι] (φ : ι → Module.Dual k V)
    (h : finrank k V = Fintype.card ι) :
    (∀ c : ι → k, ∑ i, c i • φ i = 0 → c = 0) ↔ ∀ q : V, (∀ i, φ i q = 0) → q = 0 := by
  classical
  constructor
  · intro hc q hq
    let T : (ι → k) →ₗ[k] Module.Dual k V :=
      ∑ i, (LinearMap.proj i : (ι → k) →ₗ[k] k).smulRight (φ i)
    have hT : ∀ c, T c = ∑ i, c i • φ i := by
      intro c
      simp [T, LinearMap.sum_apply]
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c h0
      exact hc c (by rw [← hT]; exact h0)
    have hdim : finrank k (ι → k) = finrank k (Module.Dual k V) := by
      rw [Module.finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq, h]
    have hsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    rw [← Module.forall_dual_apply_eq_zero_iff k q]
    intro f
    obtain ⟨c, rfl⟩ := hsurj f
    rw [hT, LinearMap.sum_apply]
    simp [hq]
  · intro hq c hc
    let L : V →ₗ[k] (ι → k) := LinearMap.pi φ
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q h0
      exact hq q fun i => congrFun h0 i
    have hdim : finrank k V = finrank k (ι → k) := by
      rw [Module.finrank_fintype_fun_eq_card, h]
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    funext j
    obtain ⟨q, hq'⟩ := hsurj (Pi.single j 1)
    have core_arithmetic_eq_lem_15176 : ∀ i, φ i q = (Pi.single j (1 : k) : ι → k) i := fun i => congrFun hq' i
    have h1 := LinearMap.congr_fun hc q
    rw [LinearMap.sum_apply] at h1
    simp only [LinearMap.smul_apply, core_arithmetic_eq_lem_15176, smul_eq_mul, LinearMap.zero_apply] at h1
    simpa [Pi.single_apply] using h1

end CoreArithmeticNs1662

open CoreArithmeticNs1662 in
theorem core_arithmetic_eq_lem_17532 : IsPolynomialRingsEqPred806 := by
  intro hL hP k F _ _ _ _ X ι _ d a hg hcard hlift
  obtain ⟨_, θ, matrix_linear_exists_of_surj_lem, matrix_linear_exists_of_mvpoly_poly_lem_80, -, -⟩ := hP k F X
  have : FiniteDimensional k (X.R 2 0) := hL.val_fld_3990 k F _
  have IsPolyCoeffNatDegLePred6 : 2 * (genus k F : ℤ) - 2 < ((2 : ℤ) • X.K + 0).deg_ne_lem := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hL.val_fld_2456 k F X]
    omega
  have hdim : finrank k (X.R 2 0) = Fintype.card ι := by
    have h1 : (finrank k (X.R 2 0) : ℤ) = ((2 : ℤ) • X.K + 0).deg_ne_lem + 1 - genus k F :=
      hL.val_fld_3828 k F _ IsPolyCoeffNatDegLePred6
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hL.val_fld_2456 k F X] at h1
    omega
  have key := core_arithmetic_eq_zero_of_finrank_card_lem (fun i => θ (d i)) hdim
  have hθ : ∀ c : ι → k, θ (∑ i, c i • d i) = ∑ i, c i • θ (d i) := by
    intro c
    simp
  constructor
  · intro h q hq hz
    have hc : ∀ c : ι → k, ∑ i, c i • θ (d i) = 0 → c = 0 := fun c hc =>
      h c ((matrix_linear_exists_of_mvpoly_poly_lem_80 _).mp (by rw [hθ]; exact hc))
    have h0 := key.mp hc ⟨q, hq⟩ fun i => (matrix_linear_exists_of_surj_lem (d i) (a i) (hlift i) ⟨q, hq⟩).symm.trans (hz i)
    exact congrArg Subtype.val h0
  · intro h c hc
    refine key.mpr (fun q hz => Subtype.ext (h q.1 q.2 fun i => ?_)) c ?_
    · exact (matrix_linear_exists_of_surj_lem (d i) (a i) (hlift i) q).trans (hz i)
    · rw [← hθ]
      exact (matrix_linear_exists_of_mvpoly_poly_lem_80 _).mpr hc

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
