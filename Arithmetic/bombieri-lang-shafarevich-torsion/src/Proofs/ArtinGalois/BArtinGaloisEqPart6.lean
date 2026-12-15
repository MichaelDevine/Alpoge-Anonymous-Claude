import Proofs.CoreArithmetic.BCoreArithmeticStruct84
import Proofs.ArtinGalois.ArtinGaloisNs2176TensorLiouville2
import Proofs.PolynomialRings.PolynomialRingsAlgNsAlgCoreArithmeticEq
import Proofs.ArtinGalois.ArtinGaloisNs2706MvpolyPolyExists
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces Arithmetic2 Arithmetic2.Hyperbolic

namespace ProjectiveVarieties.B

theorem artin_galois_eq_lem_8248 : Log2.PolynomialRingsNs2212 → SmoothHypersurfaces.PolynomialRingsStruct350 → PolynomialRingsStruct306 := by
  intro lm artin_galois_eq_lem_276 k E _ _ _ _ T t submoduleDef_184
  have fg : (⊤ : IntermediateField k E).FG := submoduleDef_184 ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := ProjectiveVarieties.ArtinGaloisNs2706.MatrixLinearStruct10 fg
  obtain ⟨M, x, x0, polynomial_rings_exists_lem_116, coreArithmeticDef_134, sqrtDef_2, sum_eq_lem_416⟩ := ArtinGaloisNs2176.polynomial_rings_exists_lem_6 t submoduleDef_184
  obtain ⟨δ, hδ⟩ := (artin_galois_eq_lem_276 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, polynomial_rings_exists_lem_116, coreArithmeticDef_134⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (polynomial_rings_exists_lem_116 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.artin_galois_eq_lem_7100 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s IsNormLePred22 using fun b => PolynomialRingsNs1896.abs_sum_le_of_matrix_det_lem (A := Y.artin_galois_eq_lem_7100 b) (P := fun σ => ArtinGaloisNs2176.IsMatrixDetPrimeExistsPred2 δ (fun i => Y.x i / Y.x b) (Y.artin_galois_eq_lem_7100 b) σ) fun q u => by
    obtain ⟨z, a, l, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := h b q u
    exact ArtinGaloisNs2176.sum_ne_zero_of_abs_lem (γ := fun i => Y.x i / Y.x b) (A := Y.artin_galois_eq_lem_7100 b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (PolynomialRingsNs1896.matrix_linear_eq_zero_of_det_lem Y.adjoin_x Y.x_zero (Y.x_ne b)) hδ q (fun i => (matrix_linear_mem_lem_1776 i).1) matrix_linear_ne_zero_lem_38
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.artin_galois_eq_lem_7100 ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o val_fld_5954 => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := ArtinGaloisNs2176.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.artin_galois_eq_lem_7100 ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, PolynomialRingsAlgNs.MatrixLinearStruct10 (artin_galois_eq_lem_276 k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨matrix_linear_le_lem_238 _ (d3 ν i).1, matrix_linear_le_lem_238 _ (d3 ν i).2.1, matrix_linear_le_lem_1950 _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := sqrtDef_2 a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (polynomial_rings_exists_lem_116 (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := PolynomialRingsNs1896.matrix_linear_exists_lem_14 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := IsNormLePred22 b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => ArtinGaloisNs2176.core_arithmetic_prop_lem_12 O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (sum_eq_lem_416 (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => val_fld_5954 g

end ProjectiveVarieties.B
