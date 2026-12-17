import Proofs.IntermediateField.IntermediateFieldValuationPolyEq22

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4087
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module

theorem det_mem_of_matrix_subring_lem_2 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_sym_1202 (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct152) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem aux_mem_lem_1970 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (h_step_35907 : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (aux_sym_8282 : ∀ x, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) → ∀ a, ∀ V ∈ aux_decl_481 W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ aux_decl_481 W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨aux_sym_9435, hV1, hy1⟩ := hc
  have aux_sym_3129 : β' a ≠ 0 := fun e => hy1 (e ▸ aux_sym_9435.V.zero_mem)
  obtain ⟨t, t0, ht, aux_sym_1489, hV0, h1⟩ := aux_sym_226 h hW cl.1 cl.2.1 aux_sym_3129
  have aux_sym_4070 : W.valuation t⁻¹ < 1 := by
    refine (aux_iff_lem_60 W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro aux_sym_8248; apply hy1
    have := aux_sym_9435.V.mul_mem _ _ (ht aux_sym_9435 hV1) ((aux_sym_5914 aux_sym_9435 t).2 aux_sym_8248)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, h_step_47421⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with h_step_7367
  have h_step_40997 : aux_sym_1489.V.valuation y' = 1 := by rw [h_step_7367, Valuation.map_mul, hp1 aux_sym_1489 hV0, h1, one_mul]
  refine (coeff_lt_lem_5 h hW hf y' h_step_47421 ?_ aux_sym_1489 hV0).ne h_step_40997
  intro b hb q n hq
  obtain ⟨q', hq', h_step_4602⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_step_47421 hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((aux_sym_4869 h hW hf hq).symm.trans (aux_sym_4869 h hW hf hq'))
  subst qq
  refine (coeff_aeval_iff_of_poly_lem_2 h hW hf hV0 h_step_4602).1 ?_ n
  rw [← aux_sym_4869 h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, h_step_7367, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, h_step_35907, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact aux_lt_lem_1337 aux_sym_1489.V ((aux_sym_3768 aux_sym_1489 _).2 aux_sym_4070) (aux_sym_1489.V.mul_mem _ _
    ((aux_sym_1489.V.valuation_le_one_iff _).1 (hp1 aux_sym_1489 hV0).le) (aux_sym_8282 b (aux_mem_lem_2364 h hW hf hb) a aux_sym_1489 hV0))

theorem matrix_det_eq_lem_39 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (h_step_22145 : ∀ a, β a ∈ aux_sym_2147 W.toSubring f)
    (aux_sym_8282 : ∀ x, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) → ∀ a, ∀ V ∈ aux_decl_481 W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ aux_decl_481 W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := aux_lem_9664 hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', h_step_35907⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, aux_sym_1202 β hB⟩
  have aux_sym_10133 : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have aux_sym_7858 : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [h_step_35907]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [aux_sym_7858]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, h_step_35907, β.repr_self, Finsupp.single_apply]
  intro V hV
  have aux_sym_3480 : ∀ a, β' a ∈ V.V := fun a => aux_mem_lem_1970 h hW hf β β' h_step_35907 aux_sym_8282 a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => aux_mem_lem_2364 h hW hf (h_step_22145 a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ aux_decl_481 W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact det_mem_of_matrix_subring_lem_2 V.V.toSubring _ fun a c => aux_lem_22558 h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det aux_sym_10133)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => aux_mem_lem_2364 h hW hf (h_step_22145 a) V' hV'
  have aux_sym_9827 := mem β' fun a V' hV' => aux_mem_lem_1970 h hW hf β β' h_step_35907 aux_sym_8282 a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 aux_sym_9827)

end aux_sym_5167.AuxNs99.AuxNs4087
