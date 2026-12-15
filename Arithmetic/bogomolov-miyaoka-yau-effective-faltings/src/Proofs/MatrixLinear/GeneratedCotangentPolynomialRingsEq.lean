module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
public import Proofs.MatrixLinear.GeneratedCotangentMatrixLinearExists
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq
import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNe

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace PolynomialRingsNs116
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : PolynomialRingsNs116 k r)

private theorem polynomial_rings_eq_lem_7244 (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    Arithmetic2.AmpleCotangent.Tangent2 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.polynomial_rings_ne_zero_lem_480, fun i => ⟨hρ i, ?_⟩⟩
  rw [← deriv_eq_of_mvpoly_poly_lem_214, hρ i, map_zero]

private theorem matrix_linear_prop_lem_1000 {deg : ι → ℕ} (IsPolyCoeffNatDegLePred6 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : Arithmetic2.AmpleCotangent.Tangent2 ρ Z.ξ Z.ξ := by
  refine ⟨Z.polynomial_rings_ne_zero_lem_480, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (IsPolyCoeffNatDegLePred6 i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  matrix_linear_eq_zero_lem_780 Z.ξ Z.adjoin δ h

private theorem sum_eq_lem_1006 {deg : ι → ℕ} (IsPolyCoeffNatDegLePred6 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : ArtinGaloisHelpersNs4 ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.sum_eq_lem_32 ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.polynomial_rings_eq_lem_7244 hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.val_ne_lem_10 Z.K Z.ξ Z.ξ (Z.matrix_linear_prop_lem_1000 IsPolyCoeffNatDegLePred6 hρ)).mpr ⟨1, by simp⟩ a b
  have h_abs_hyp_36 : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => h_abs_hyp_36 l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end PolynomialRingsNs116

theorem matrix_linear_mem_lem_1874 : MvpolyPolySubmoduleStruct10 := by
  intro k _ _ r ι ρ deg IsPolyCoeffNatDegLePred6 ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.artin_galois_eq_lem_7100 b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).artin_galois_eq_of_mvpoly_poly_lem]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, PolynomialRingsNs116.artin_galois_eq_lem_7100, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.artin_galois_eq_lem_7100 b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.sum_eq_lem_32 ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.artin_galois_eq_lem_7100 b) • Z.deriv_sum_eq_lem_42 (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.sum_eq_lem_1006 IsPolyCoeffNatDegLePred6 ω hρ a hb]
      simp [PolynomialRingsNs116.deriv_sum_eq_lem_42, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have sumDef_264 : ∀ a, Z.sum_eq_lem_32 ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.sum_eq_lem_32 ω a (∑ i, v i • Z.D i) = f (fun i => Z.sum_eq_lem_32 ω a (Z.D i)) := by
        rw [hf]
        simp only [PolynomialRingsNs116.sum_eq_lem_32, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.polynomial_rings_eq_lem_7244 hρ (∑ i, v i • Z.D i)
    have core_arithmetic_eq_lem_7230 : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (sumDef_264 a)
    obtain ⟨t, ht⟩ := (ω.val_ne_lem_10 Z.K Z.ξ _ hT).mp core_arithmetic_eq_lem_7230
    have matrix_linear_exists_lem_1318 : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have prop_fld_1244 : ∑ i, v i • Z.D i = 0 :=
      Z.polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 _ fun l => by simpa [matrix_linear_exists_lem_1318] using congrFun ht l
    have abs_sum_le_lem_246 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v prop_fld_1244
    exact core_arithmetic_eq_zero_lem_46 (LinearMap.ext fun w => by simp [hf, abs_sum_le_lem_246])
  · intro polynomial_rings_eq_lem_148 a δ δ'
    have hc := polynomial_rings_eq_lem_148 Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.polynomial_rings_eq_lem_7244 hρ δ)
      (Z.polynomial_rings_eq_lem_7244 hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have h_step_hyp_50248 : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [PolynomialRingsNs116.sum_eq_lem_32, map_sum, Derivation.leibniz, smul_eq_mul, deriv_eq_of_mvpoly_poly_lem_214,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination h_step_hyp_50248 l

end Corollaries.GeneratedCotangent
