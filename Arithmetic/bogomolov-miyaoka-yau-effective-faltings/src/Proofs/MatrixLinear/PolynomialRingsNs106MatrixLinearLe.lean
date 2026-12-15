import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_le_lem_1178 : IsMatrixLinearEqPred490 := by
  intro cl hK h_step_hyp_12358 k F _ _ _ _ X b i hg
  have h_lt_hyp_1028 : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.val_fld_3990 k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let artin_galois_exists_lem_488 := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (artin_galois_exists_lem_488 m : F))
  have prop_fld_1538 : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have h_step_hyp_51816 : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range artin_galois_exists_lem_488) := by
      rw [artin_galois_exists_lem_488.span_eq]
      exact Submodule.mem_top
    have h_mem_hyp_2074 := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at h_mem_hyp_2074
    exact Submodule.span_le_restrictScalars k F _ h_mem_hyp_2074
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ matrix_det_eq_lem_252 X.D i with hW
  have val_fld_3796 : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine matrix_linear_prop_of_submodule_lem_96 (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (h_step_hyp_51816 q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 val_fld_3796
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have IsZmodLePred2 : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨matrix_linear_mem_of_submodule_lem_98 (fun g _ => Submodule.mem_top) hx.1, matrix_linear_mem_lem_360 f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui h_ideal_mem_hyp_54 h_eq_hyp_4496 h_step_hyp_16228 hsum using fun j => h_step_hyp_12358 k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (IsZmodLePred2 _ (bN j).2).1
  let PolynomialRingsNs1206 : SchemesCurvesNs8 k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (core_arithmetic_eq_lem_300 k (u x.1 x.2))
  have h_step_hyp_4904 : ∀ (x : Σ j, Fin (r j)) Q, |core_arithmetic_eq_lem_300 k (u x.1 x.2) Q| ≤ PolynomialRingsNs1206 Q := by
    intro x Q
    have hQ : PolynomialRingsNs1206 Q = ∑ y : (Σ j, Fin (r j)), |core_arithmetic_eq_lem_300 k (u y.1 y.2) Q| := by
      simp only [PolynomialRingsNs1206, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |core_arithmetic_eq_lem_300 k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have h_step_hyp_61816 : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ matrixDef_200 k PolynomialRingsNs1206 := by
    intro x
    rw [cl.val_fld_2362]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.matrix_linear_le_lem_2294 _
    · refine Or.inr ?_
      have h1 := h_step_hyp_4904 x Q
      rw [supp_eq_lem cl.val_fld_6160 h0] at h1
      linarith [neg_abs_le (Q.nat_deg_exists_lem (u x.1 x.2))]
  refine ⟨max 0 (PolynomialRingsNs1206.deg_ne_lem + genus k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have polynomial_rings_lt_lem_106 : PolynomialRingsNs1206.deg_ne_lem + genus k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, h_lt_hyp_1032⟩ := ((hK k F X).2 (a • X.K - PolynomialRingsNs1206)).2.2.2.1 (by
    rw [tot_deg_le_of_mvpoly_poly_lem_258, matrix_linear_eq_lem_10116, cl.val_fld_2456 k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ genus k F - 2)])
  have val_fld_6544 : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (CoreArithmeticNs3092 X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ CoreArithmeticNs3092 X a b i := by
      refine ⟨?_, matrix_linear_mem_lem_360 η (IsZmodLePred2 _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine matrix_linear_mem_of_submodule_lem_96 ?_ (h_step_hyp_16228 j l)
      have := ((hK k F X).2 (a • X.K - PolynomialRingsNs1206)).2.1 PolynomialRingsNs1206 η hη (u j l) (h_step_hyp_61816 ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (CoreArithmeticNs3092 X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ h_lt_hyp_1032, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have mvpoly_poly_coeff_eq_lem_106 := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at mvpoly_poly_coeff_eq_lem_106
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact val_fld_6544 j) mvpoly_poly_coeff_eq_lem_106

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
