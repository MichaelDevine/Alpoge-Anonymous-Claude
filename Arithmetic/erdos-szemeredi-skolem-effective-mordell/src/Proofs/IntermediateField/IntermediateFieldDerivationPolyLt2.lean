module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyMem2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq7
public import Proofs.IntermediateField.IntermediateFieldPolyFinsuppEq2
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

omit [IsAlgClosed k] [IsAlgClosed aux_sym_1352] in
private theorem AuxNs4300.lt_of_derivation_lem_133 {t : L} (ht : R.AuxNs4300 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (aux_sym_6589 : R.valuationDef f < 1) : R.valuationDef (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | aux_sym_706
  · simp
  obtain ⟨c, hc⟩ := ht.aux_eq_lem_3014 aux_sym_706
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := aux_iff_lem_1694.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.valuationDef (algebraMap k L c⁻¹) = R.valuationDef f := by
    have h := congrArg R.valuationDef e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have aux_sym_7270 : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [aux_sym_7270, Algebra.smul_def, map_mul, hvc]
  calc R.valuationDef f * R.valuationDef (d (c • f)) ≤ R.valuationDef f * 1 :=
        mul_le_mul_of_nonneg_left (aux_iff_lem_1694.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed aux_sym_1352] in
private theorem AuxNs4300.eq_of_derivation_lem_344 {t : L} (ht : R.AuxNs4300 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.aux_sym_269 f = R.aux_sym_269 g) :
    R.aux_sym_269 (d f) = R.aux_sym_269 (d g) := by
  have aux_sym_6589 : R.valuationDef (f - g) < 1 :=
    (aux_iff_lem_54 (sub_mem hf hg)).1 (by rw [aux_eq_lem_7224 hf hg, hfg, sub_self])
  have h := ht.lt_of_derivation_lem_133 d hd aux_sym_6589
  rw [map_sub] at h
  have h0 := (aux_iff_lem_54 (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [aux_eq_lem_7224 (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed aux_sym_1352] in
theorem AuxNs4300.derivation_eq_lem_19 {t : L} (ht : R.AuxNs4300 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ aux_sym_3338 : Derivation aux_sym_1352 aux_sym_1288 aux_sym_1288, ∀ f ∈ R.W, R.aux_sym_269 (d f) = aux_sym_3338 (R.aux_sym_269 f) := by
  choose lift h_step_18362 hlift using R.aux_eq_lem_5833
  have hφ : ∀ f ∈ R.W, R.aux_sym_269 (d (lift (R.aux_sym_269 f))) = R.aux_sym_269 (d f) :=
    fun f hf => ht.eq_of_derivation_lem_344 d hd (h_step_18362 _) hf (hlift _)
  let φ : aux_sym_1288 →ₗ[aux_sym_1352] aux_sym_1288 :=
    { toFun := fun b => R.aux_sym_269 (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.aux_sym_269 (lift b + lift c) := by
          rw [aux_eq_lem_8275 (h_step_18362 b) (h_step_18362 c), hlift, hlift]
        rw [e, hφ _ (add_mem (h_step_18362 b) (h_step_18362 c)), map_add,
          aux_eq_lem_8275 (hd _ (h_step_18362 b)) (hd _ (h_step_18362 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.aux_eq_lem_7284 a
        have hs := aux_eq_lem_9274 hα (h_step_18362 b)
        have e : R.auxDef_8635 α • b = R.aux_sym_269 (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (aux_eq_lem_9274 hα (hd _ (h_step_18362 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.aux_sym_269 (lift b * lift c) := by
      rw [aux_eq_lem_5377 (h_step_18362 b) (h_step_18362 c), hlift, hlift]
    have hb := hd _ (h_step_18362 b)
    have hc := hd _ (h_step_18362 c)
    show R.aux_sym_269 (d (lift (b * c))) = b • R.aux_sym_269 (d (lift c)) + c • R.aux_sym_269 (d (lift b))
    rw [e, hφ _ (mul_mem (h_step_18362 b) (h_step_18362 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      aux_eq_lem_8275 (mul_mem (h_step_18362 b) hc) (mul_mem (h_step_18362 c) hb), aux_eq_lem_5377 (h_step_18362 b) hc,
      aux_eq_lem_5377 (h_step_18362 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem AuxNs4300.aux_lem_598 {x : L} (hx : R.AuxNs4300 x) (hs : auxDef_12956 k x)
    (hs' : auxDef_12956 aux_sym_1352 (R.aux_sym_269 x)) : R.AuxNs456 x := by
  obtain ⟨y, hy, hfr⟩ := hx.finrank_mem_lem hs'
  have hmem : ∀ f ∈ R.W, aux_sym_1376 k x f ∈ R.W := fun f hf =>
    hfr.mem_of_derivation_lem_44 hy hs' (aux_sym_1376 k x) (by rw [aux_eq_lem_14274 hs]; exact one_mem _) hf
  obtain ⟨aux_sym_3338, hdb⟩ := hx.derivation_eq_lem_19 (aux_sym_1376 k x) hmem
  have h1 : aux_sym_3338 (R.aux_sym_269 x) = 1 := by rw [← hdb x hx.mem, aux_eq_lem_14274 hs, aux_eq_lem_7411]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, eq_of_derivation_lem_793 hs' aux_sym_3338, Derivation.smul_apply, h1, one_smul]

private theorem aux_le_lem_127 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem AuxNs168.aux_exists_lem_185 (h : R.AuxNs168) :
    ∃ x, R.AuxNs4300 x ∧ auxDef_12956 aux_sym_1352 (R.aux_sym_269 x) := by
  classical
  obtain ⟨t, ht⟩ := h.fld_1539
  obtain ⟨Q, hQ⟩ := aux_lem_5192 ht.transcendental (0 : aux_sym_1352)
  have h_step_40429 : Q.1 (R.aux_sym_269 t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := finset_ne_zero_lem_5 ht.transcendental h_step_40429
  obtain ⟨m₁, hm₁⟩ := ht.aux_eq_lem_5306 h.aux_sym_9579
  set m := max m₀ m₁
  obtain ⟨b, hbL, aux_sym_989, h_step_53993, h_step_23559⟩ := hm₀ m (le_max_left _ _) (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻.support
  obtain ⟨a, h_step_4123, h_step_24638, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have h_step_47469 : Transcendental aux_sym_1352 b := by
    rw [alg_hom_iff_lem_7]
    rintro ⟨c, rfl⟩
    rw [aux_sym_360.alg_hom_eq_zero_lem_20] at h_step_53993
    exact zero_ne_one h_step_53993
  have hle : m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻ ≤ (aux_sym_3308 aux_sym_1352 b)⁻ := by
    intro P
    by_cases hP : P ∈ (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((aux_iff_lem_815).2 h_step_40429)
      have h_step_26621 := h_step_23559 P hP hPQ
      rw [← aux_eq_lem_1001] at h_step_26621
      rw [negPart_def (aux_sym_3308 aux_sym_1352 b), Finsupp.sup_apply, Finsupp.neg_apply, h_step_26621, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (aux_sym_3308 aux_sym_1352 b)) P
  refine ⟨a, aux_lem_22961 (hab ▸ h_step_47469) (nsmul_nonneg (negPart_nonneg _) m) h_step_4123 ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.aux_eq_lem_14262, ← map_nsmul]
    exact aux_le_lem_127 hle
  · rw [hab]
    exact ⟨h_step_47469, aux_lem_27349 Q h_step_53993⟩

theorem AuxNs168.aux_exists_lem_234 [CharZero k] (h : R.AuxNs168) : ∃ x, R.AuxNs456 x := by
  obtain ⟨x, hx, hs'⟩ := h.aux_exists_lem_185
  have aux_sym_6778 := aux_lem_4948 hx.transcendental
  have := aux_lem_9664 aux_sym_6778
  exact ⟨x, hx.aux_lem_598 ⟨aux_sym_6778, inferInstance⟩ hs'⟩

end AuxNs353

end aux_sym_5167.aux_sym_3096
