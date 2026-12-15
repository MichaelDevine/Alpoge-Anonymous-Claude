import Proofs.ArtinGalois.ArtinGaloisNs1846ProdMem156

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module

theorem det_mem_of_matrix_lem_26 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem artin_galois_eq_lem_924 (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct204) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem sum_exists_lem_248 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (h_sum_hyp_218 : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (matrix_linear_eq_lem_10524 : ∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → ∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨PolynomialRingsNs1990, hV1, hy1⟩ := hc
  have sumDef_200 : β' a ≠ 0 := fun e => hy1 (e ▸ PolynomialRingsNs1990.V.zero_mem)
  obtain ⟨t, t0, ht, matrix_linear_eq_zero_lem_172, hV0, h1⟩ := tensorLiouvilleDef_6 h hW cl.1 cl.2.1 sumDef_200
  have IsMatrixLinearExistsPred212 : W.valuation t⁻¹ < 1 := by
    refine (val_iff_lem_18 W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro absDef_436; apply hy1
    have := PolynomialRingsNs1990.V.mul_mem _ _ (ht PolynomialRingsNs1990 hV1) ((artin_galois_mem_lem_718 PolynomialRingsNs1990 t).2 absDef_436)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, h_step_hyp_53576⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with h_step_hyp_8376
  have h_val_hyp_244 : matrix_linear_eq_zero_lem_172.V.valuation y' = 1 := by rw [h_step_hyp_8376, Valuation.map_mul, hp1 matrix_linear_eq_zero_lem_172 hV0, h1, one_mul]
  refine (coeff_val_lt_lem_2 h hW hf y' h_step_hyp_53576 ?_ matrix_linear_eq_zero_lem_172 hV0).ne h_val_hyp_244
  intro b hb q n hq
  obtain ⟨q', hq', h_step_hyp_5242⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_step_hyp_53576 hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((prod_mem_lem_156 h hW hf hq).symm.trans (prod_mem_lem_156 h hW hf hq'))
  subst qq
  refine (coeff_val_iff_lem_2 h hW hf hV0 h_step_hyp_5242).1 ?_ n
  rw [← prod_mem_lem_156 h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, h_step_hyp_8376, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, h_sum_hyp_218, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact val_lt_lem_310 matrix_linear_eq_zero_lem_172.V ((coeff_val_iff_lem matrix_linear_eq_zero_lem_172 _).2 IsMatrixLinearExistsPred212) (matrix_linear_eq_zero_lem_172.V.mul_mem _ _
    ((matrix_linear_eq_zero_lem_172.V.valuation_le_one_iff _).1 (hp1 matrix_linear_eq_zero_lem_172 hV0).le) (matrix_linear_eq_lem_10524 b (artin_galois_mem_lem_1194 h hW hf hb) a matrix_linear_eq_zero_lem_172 hV0))

theorem matrix_det_val_mem_lem (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (h_le_hyp_6160 : ∀ a, β a ∈ tendsto_eq_lem_112 W.toSubring f)
    (matrix_linear_eq_lem_10524 : ∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → ∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := separable_exists_lem_6 hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', h_sum_hyp_218⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, artin_galois_eq_lem_924 β hB⟩
  have MvpolyPolyDerivStruct48 : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have matrix_linear_eq_lem_9940 : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [h_sum_hyp_218]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [matrix_linear_eq_lem_9940]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, h_sum_hyp_218, β.repr_self, Finsupp.single_apply]
  intro V hV
  have IsMvpolyPolyDerivEqPred2 : ∀ a, β' a ∈ V.V := fun a => sum_exists_lem_248 h hW hf β β' h_sum_hyp_218 matrix_linear_eq_lem_10524 a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => artin_galois_mem_lem_1194 h hW hf (h_le_hyp_6160 a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact det_mem_of_matrix_lem_26 V.V.toSubring _ fun a c => sum_prop_of_witt_card_lem h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det MvpolyPolyDerivStruct48)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => artin_galois_mem_lem_1194 h hW hf (h_le_hyp_6160 a) V' hV'
  have coreArithmeticDef_2596 := mem β' fun a V' hV' => sum_exists_lem_248 h hW hf β β' h_sum_hyp_218 matrix_linear_eq_lem_10524 a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 coreArithmeticDef_2596)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1846
