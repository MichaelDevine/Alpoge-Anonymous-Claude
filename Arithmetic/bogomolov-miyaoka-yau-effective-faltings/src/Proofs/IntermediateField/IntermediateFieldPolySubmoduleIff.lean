module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationDefs3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

theorem aux_iff_lem_1694 {f : L} : f ∈ R.W ↔ R.valuationDef f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem aux_eq_lem_9073 (f : L) (hf : f ∈ R.W) : R.aux_sym_269 f = R.aux_sym_5004 ⟨f, hf⟩ := by
  simp [aux_sym_269, hf]

private theorem aux_eq_lem_9947 (a : k) (ha : a ∈ R.algHomComapDef_15) :
    R.auxDef_8635 a = R.aux_sym_10811 ⟨a, ha⟩ := by
  simp [auxDef_8635, ha]

theorem aux_eq_lem_8651 (f : R.W) : R.aux_sym_269 f = R.aux_sym_5004 f :=
  aux_eq_lem_9073 _ f.2

theorem aux_eq_zero_lem_384 {f : L} (hf : f ∉ R.W) : R.aux_sym_269 f = 0 := by
  simp [aux_sym_269, hf]

theorem aux_eq_lem_3715 (a : R.algHomComapDef_15) : R.auxDef_8635 a = R.aux_sym_10811 a :=
  aux_eq_lem_9947 _ a.2

@[simp] theorem aux_eq_zero_lem_1071 : R.aux_sym_269 0 = 0 := by
  rw [aux_eq_lem_9073 0 (zero_mem _), ← map_zero R.aux_sym_5004]
  rfl

@[simp] theorem aux_eq_lem_7411 : R.aux_sym_269 1 = 1 := by
  rw [aux_eq_lem_9073 1 (one_mem _), ← map_one R.aux_sym_5004]
  rfl

theorem aux_eq_lem_8275 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.aux_sym_269 (f + g) = R.aux_sym_269 f + R.aux_sym_269 g := by
  rw [aux_eq_lem_9073 _ (add_mem hf hg), aux_eq_lem_9073 _ hf, aux_eq_lem_9073 _ hg, ← map_add]
  rfl

theorem aux_eq_lem_6373 (f : L) : R.aux_sym_269 (-f) = -R.aux_sym_269 f := by
  by_cases hf : f ∈ R.W
  · rw [aux_eq_lem_9073 _ (neg_mem hf), aux_eq_lem_9073 _ hf, ← map_neg]
    rfl
  · rw [aux_eq_zero_lem_384 hf, aux_eq_zero_lem_384 (by rwa [neg_mem_iff]), neg_zero]

theorem aux_eq_lem_7224 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.aux_sym_269 (f - g) = R.aux_sym_269 f - R.aux_sym_269 g := by
  rw [sub_eq_add_neg, aux_eq_lem_8275 hf (neg_mem hg), aux_eq_lem_6373, sub_eq_add_neg]

theorem aux_eq_lem_5377 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.aux_sym_269 (f * g) = R.aux_sym_269 f * R.aux_sym_269 g := by
  rw [aux_eq_lem_9073 _ (mul_mem hf hg), aux_eq_lem_9073 _ hf, aux_eq_lem_9073 _ hg, ← map_mul]
  rfl

theorem aux_eq_lem_15916 (f : L) (n : ℕ) : R.aux_sym_269 (f ^ n) = R.aux_sym_269 f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [aux_eq_lem_9073 _ (pow_mem hf n), aux_eq_lem_9073 _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have aux_sym_706 : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have aux_sym_5406 : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n aux_sym_706),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [aux_eq_zero_lem_384 aux_sym_5406, aux_eq_zero_lem_384 hf, zero_pow n.succ_ne_zero]

theorem sum_eq_of_finset_lem_95 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.aux_sym_269 (∑ i ∈ s, f i) = ∑ i ∈ s, R.aux_sym_269 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux_eq_lem_8275 (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem prod_eq_of_finset_lem_3 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.aux_sym_269 (∏ i ∈ s, f i) = ∏ i ∈ s, R.aux_sym_269 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      aux_eq_lem_5377 (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem aux_iff_lem_54 {f : L} (hf : f ∈ R.W) : R.aux_sym_269 f = 0 ↔ R.valuationDef f < 1 := by
  rw [aux_eq_lem_9073 _ hf, R.fld_311]

theorem aux_iff_lem_649 {f : L} : R.aux_sym_269 f ≠ 0 ↔ R.valuationDef f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, aux_iff_lem_54 hf, not_lt]
    exact ⟨fun h => le_antisymm (aux_iff_lem_1694.1 hf) h, fun h => h.ge⟩
  · rw [aux_eq_zero_lem_384 hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (aux_iff_lem_1694.2 h.le) hf⟩

private theorem aux_eq_zero_lem_1530 {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.aux_sym_269 f = 0 := by
  by_contra h
  have h1 := aux_iff_lem_649.1 h
  exact hinv (aux_iff_lem_1694.2 (by rw [map_inv₀, h1, inv_one]))

theorem aux_eq_lem_14107 (f : L) : R.aux_sym_269 f⁻¹ = (R.aux_sym_269 f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← aux_eq_lem_5377 hf hinv, mul_inv_cancel₀ h0, aux_eq_lem_7411]
    · rw [aux_eq_zero_lem_384 hinv, aux_eq_zero_lem_1530 hinv, inv_zero]
  · rw [aux_eq_zero_lem_384 hf, inv_zero,
      aux_eq_zero_lem_1530 (f := f⁻¹) (by rwa [inv_inv])]

theorem aux_eq_lem_11679 {f g : L} (hf : f ∈ R.W) (hg : R.valuationDef g = 1) :
    f / g ∈ R.W ∧ R.aux_sym_269 (f / g) = R.aux_sym_269 f / R.aux_sym_269 g := by
  have hinv : g⁻¹ ∈ R.W := aux_iff_lem_1694.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, aux_eq_lem_5377 hf hinv, aux_eq_lem_14107, div_eq_mul_inv]

theorem aux_eq_lem_5833 (b : aux_sym_1288) : ∃ f ∈ R.W, R.aux_sym_269 f = b := by
  obtain ⟨f, rfl⟩ := R.aux_sym_1472 b
  exact ⟨f, f.2, aux_eq_lem_8651 f⟩

theorem aux_eq_lem_7284 (b : aux_sym_1352) : ∃ a ∈ R.algHomComapDef_15, R.auxDef_8635 a = b := by
  obtain ⟨a, rfl⟩ := R.fld_1440 b
  exact ⟨a, a.2, aux_eq_lem_3715 a⟩

theorem alg_hom_eq_lem_411 (a : k) :
    R.aux_sym_269 (algebraMap k L a) = algebraMap aux_sym_1352 aux_sym_1288 (R.auxDef_8635 a) := by
  by_cases ha : a ∈ R.algHomComapDef_15
  · rw [aux_eq_lem_9073 _ ha, aux_eq_lem_9947 _ ha]
    exact R.alg_hom_comap_fld ⟨a, ha⟩
  · rw [aux_eq_zero_lem_384 ha]
    simp [auxDef_8635, ha]

theorem alg_hom_iff_lem_69 {a : k} (ha : a ∈ R.algHomComapDef_15) :
    R.auxDef_8635 a = 0 ↔ R.valuationDef (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap aux_sym_1352 aux_sym_1288).injective, ← alg_hom_eq_lem_411,
    aux_iff_lem_54 ha]

theorem aux_eq_lem_9274 {a : k} {f : L} (ha : a ∈ R.algHomComapDef_15) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.aux_sym_269 (a • f) = R.auxDef_8635 a • R.aux_sym_269 f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [aux_eq_lem_5377 ha hf, alg_hom_eq_lem_411]⟩

private def ringHomAlgHomDef_31 (R : AuxNs353 k L aux_sym_1352 aux_sym_1288) : R.algHomComapDef_15 →+* R.W :=
  (algebraMap k L).restrict R.algHomComapDef_15 R.W fun _ ha => ha

private theorem alg_hom_eq_lem_104 :
    R.aux_sym_5004.comp (ringHomAlgHomDef_31 R) = (algebraMap aux_sym_1352 aux_sym_1288).comp R.aux_sym_10811 :=
  RingHom.ext fun a => R.alg_hom_comap_fld a

private theorem aeval_eval_lem_3 {x : L} (hx : x ∈ R.W) (p : R.algHomComapDef_15[X]) :
    aeval x p = ((p.eval₂ (ringHomAlgHomDef_31 R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem aeval_eval_eq_of_poly_lem_9 {x : L} (hx : x ∈ R.W) (p : R.algHomComapDef_15[X]) :
    R.aux_sym_5004 (p.eval₂ (ringHomAlgHomDef_31 R) ⟨x, hx⟩) = aeval (R.aux_sym_269 x) (p.map R.aux_sym_10811) := by
  rw [hom_eval₂, alg_hom_eq_lem_104, aeval_def, eval₂_map, aux_eq_lem_9073 _ hx]

theorem aux_lem_21921 {x : L} (hx : x ∈ R.W) (p : R.algHomComapDef_15[X]) :
    aeval x p ∈ R.W ∧ R.aux_sym_269 (aeval x p) = aeval (R.aux_sym_269 x) (p.map R.aux_sym_10811) := by
  rw [aeval_eval_lem_3 hx]
  exact ⟨Subtype.prop _, by rw [aux_eq_lem_8651, aeval_eval_eq_of_poly_lem_9]⟩

theorem mem_of_poly_lem_5 {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.algHomComapDef_15[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.aux_sym_269 (aevalAeval x y p) =
      aevalAeval (R.aux_sym_269 x) (R.aux_sym_269 y) (p.map (mapRingHom R.aux_sym_10811)) := by
  let E : R.algHomComapDef_15[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (ringHomAlgHomDef_31 R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.algHomComapDef_15[X][X] →ₐ[R.algHomComapDef_15] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact aeval_eval_lem_3 hx a
    · simp [E]
  have h2 : R.aux_sym_5004.comp E = ((aevalAeval (R.aux_sym_269 x) (R.aux_sym_269 y) :
      aux_sym_1352[X][X] →ₐ[aux_sym_1352] aux_sym_1288) : _ →+* aux_sym_1288).comp (mapRingHom (mapRingHom R.aux_sym_10811)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact aeval_eval_eq_of_poly_lem_9 hx a
    · simp [E, aux_eq_lem_9073 _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, aux_eq_lem_8651]
  exact congrArg (fun φ : _ →+* aux_sym_1288 => φ p) h2

theorem alg_hom_eq_of_coeff_lem_3 {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.algHomComapDef_15) :
    ∃ q : R.algHomComapDef_15[X], q.map (algebraMap R.algHomComapDef_15 k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.algHomComapDef_15 k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem iff_of_submodule_lem_20 {E : Submodule k L} {b : aux_sym_1288} :
    b ∈ R.submoduleDef_56 E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.aux_sym_269 f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [aux_eq_zero_lem_1071, aux_eq_zero_lem_384 hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, aux_eq_zero_lem_1071⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, h_step_44254, rfl⟩ := hb
    obtain ⟨g, h_step_5022, h_step_11129, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE h_step_5022, add_mem h_step_44254 h_step_11129, aux_eq_lem_8275 h_step_44254 h_step_11129⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, h_step_44254, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.aux_eq_lem_7284 c
    exact ⟨a • f, E.smul_mem a hfE, (aux_eq_lem_9274 ha h_step_44254).1, (aux_eq_lem_9274 ha h_step_44254).2⟩

theorem iff_of_submodule_lem_4 {E : Submodule k L} {E' : Submodule aux_sym_1352 aux_sym_1288} :
    R.submoduleDef_56 E ≤ E' ↔ ∀ f ∈ E, R.aux_sym_269 f ∈ E' := by
  rw [submoduleDef_56, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem aux_eq_lem_1877 {x : L} (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) :
    R.valuationDef x = 1 :=
  aux_iff_lem_649.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem aux_eq_lem_3467 {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem AuxNs4300.aux_decl_130 {x : L} (hx : R.AuxNs4300 x) : R.AuxNs4300 x⁻¹ := by
  have h1 := aux_eq_lem_1877 hx.transcendental
  refine ⟨aux_iff_lem_1694.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [aux_eq_lem_14107]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [aux_eq_lem_14107, aux_eq_lem_3467, aux_eq_lem_3467]
    exact hx.finrank_eq

theorem AuxNs6404.aux_lem_417 {K : Type} [Field K] [Algebra K L] (h : R.AuxNs6404 K) : R.AuxNs168 := by
  obtain ⟨x, hx⟩ := h.fld_1539
  exact ⟨⟨_, hx⟩, h.aux_sym_9579⟩

theorem AuxNs168.aux_lem_28941 (h : R.AuxNs168) : R.AuxNs6404 L := by
  obtain ⟨x, hx⟩ := h.fld_1539
  refine ⟨⟨x, by simpa using hx⟩, h.aux_sym_9579, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.aux_eq_lem_5833 b
  exact subset_adjoin aux_sym_1352 _ ⟨f, by simpa using hf⟩

end AuxNs353

end aux_sym_5167.aux_sym_3096
