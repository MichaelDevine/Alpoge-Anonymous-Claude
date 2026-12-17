import Proofs.IntermediateField.IntermediateFieldValuationPolyIff

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4087
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem sum_lem_128 (V : AuxNs5 L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    V.aux_sym_27 (∑ i ∈ s, g i) = ∑ i ∈ s, V.aux_sym_27 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.aux_sym_2057]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.aux_sym_3771 (hg a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct152) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem aeval_mem_of_poly_coeff_lem {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) {p : K[X]} (hp : ∀ n, p.coeff n ∈ W) :
    V.aux_sym_27 (aeval f p) ∈ (ResidueField W)⟮V.aux_sym_27 f⟯ := by
  have aux_sym_3082 := aux_sym_4011 h hW hV
  have hm : ∀ i, algebraMap K L (p.coeff i) * f ^ i ∈ V.V := fun i =>
    V.V.mul_mem _ _ ((aux_sym_5914 V _).2 (hp i)) (V.V.pow_mem aux_sym_3082 i)
  rw [aeval_eq_sum_range, sum_lem_128 _ _ _ (fun i _ => by rw [Algebra.smul_def]; exact hm i)]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, V.aux_sym_6601 ((aux_sym_5914 V _).2 (hp i)) (V.V.pow_mem aux_sym_3082 i), V.aux_eq_lem_5221 aux_sym_3082]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [show algebraMap K L (p.coeff i) = algebraMap K L ((⟨p.coeff i, hp i⟩ : W) : K) from rfl, V.aux_sym_4371]
  exact IntermediateField.algebraMap_mem _ _

theorem aux_sym_4630 (hf : Transcendental K f) {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) {r : L} (hr : r ∈ K⟮f⟯)
    (h_step_24458 : r ∈ V.V) : V.aux_sym_27 r ∈ (ResidueField W)⟮V.aux_sym_27 f⟯ := by
  obtain ⟨p, u, hu, hu1, e⟩ := aux_sym_4111 h hW hf hr
  have h_step_20920 := aeval_eq_of_poly_coeff_lem h hW hf hV hu hu1
  have aux_sym_3999 := (V.V.valuation_le_one_iff _).1 h_step_20920.le
  have hp : V.aux_sym_27 (aeval f p) = V.aux_sym_27 r * V.aux_sym_27 (aeval f u) := by rw [← e, V.aux_sym_6601 h_step_24458 aux_sym_3999]
  have hu0 : V.aux_sym_27 (aeval f u) ≠ 0 := V.aux_iff_lem_786.2 h_step_20920
  have : V.aux_sym_27 r = V.aux_sym_27 (aeval f p) / V.aux_sym_27 (aeval f u) := by rw [hp, mul_div_cancel_right₀ _ hu0]
  rw [this]
  have hpW := (aux_sym_10512 h hW hV p).1 (e ▸ V.V.mul_mem _ _ h_step_24458 aux_sym_3999)
  exact div_mem (aeval_mem_of_poly_coeff_lem h hW hV hpW) (aeval_mem_of_poly_coeff_lem h hW hV hu)

theorem aux_eq_lem_12959 {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) {μ : V.auxDef_206} (hμ : μ ∈ (ResidueField W)⟮V.aux_sym_27 f⟯) :
    ∃ r ∈ K⟮f⟯, r ∈ V.V ∧ V.aux_sym_27 r = μ := by
  induction hμ using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨f, mem_adjoin_simple_self K f, aux_sym_4011 h hW hV, rfl⟩
  | algebraMap a =>
    obtain ⟨w, rfl⟩ := residue_surjective a
    exact ⟨algebraMap K L w, IntermediateField.algebraMap_mem _ _, (aux_sym_5914 V _).2 w.2, V.aux_sym_4371 w⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h_step_24458, rfl⟩ := hx
    obtain ⟨s, hs, h_step_7101, rfl⟩ := hy
    exact ⟨r + s, add_mem hr hs, V.V.add_mem _ _ h_step_24458 h_step_7101, V.aux_sym_3771 h_step_24458 h_step_7101⟩
  | inv x _ hx =>
    obtain ⟨r, hr, h_step_24458, rfl⟩ := hx
    by_cases h0 : V.aux_sym_27 r = 0
    · exact ⟨0, zero_mem _, V.V.zero_mem, by rw [h0, inv_zero, V.aux_sym_2057]⟩
    have u := V.aux_iff_lem_786.1 h0
    exact ⟨r⁻¹, inv_mem hr, (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one]), V.aux_eq_lem_11444 u⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, h_step_24458, rfl⟩ := hx
    obtain ⟨s, hs, h_step_7101, rfl⟩ := hy
    exact ⟨r * s, mul_mem hr hs, V.V.mul_mem _ _ h_step_24458 h_step_7101, V.aux_sym_6601 h_step_24458 h_step_7101⟩

theorem aux_sym_4791 (hf : Transcendental K f) {ι : Type} [_root_.Finite ι] {a : ι → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (aux_sym_8036 : ∃ i, a i ≠ 0) : ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ aux_decl_481 W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ i0, a i0 ≠ 0 ∧ ∀ V ∈ aux_decl_481 W f, V.V.valuation (a i0 / algebraMap K L t) = 1 := by
  obtain ⟨aux_sym_1489, hV0⟩ := (h.closure K L W hW f hf).2.1
  choose c hc using fun i => aux_sym_5600 h hW aux_sym_1489 (a i)
  obtain ⟨i0, aux_sym_8999, hmax⟩ := Set.exists_max_image {i | a i ≠ 0} (fun i => W.valuation (c i)) (Set.toFinite _) aux_sym_8036
  have c0 : ∀ i, a i ≠ 0 → c i ≠ 0 := fun i hi z => by
    have := hc i; simp only [z, map_zero, Valuation.zero_iff] at this; exact hi this
  have aux_sym_2396 := (_root_.map_ne_zero (algebraMap K L)).2 (c0 i0 aux_sym_8999)
  have aux_sym_4150 : ∀ i, a i / algebraMap K L (c i0) ∈ aux_sym_1489.V := fun i => by
    by_cases hi : a i = 0
    · simp [hi]
    rw [← aux_sym_1489.V.valuation_le_one_iff, map_div₀, hc i, ← map_div₀, ← map_div₀, aux_sym_1489.V.valuation_le_one_iff,
      aux_sym_5914, ← aux_iff_lem_597 W (c0 i0 aux_sym_8999)]
    exact hmax i hi
  have aux_sym_5071 : aux_sym_1489.V.valuation (a i0 / algebraMap K L (c i0)) = 1 := by
    rw [map_div₀, hc i0, div_self ((Valuation.ne_zero_iff _).2 aux_sym_2396)]
  have hF : ∀ i, a i / algebraMap K L (c i0) ∈ K⟮f⟯ := fun i =>
    div_mem (ha i) (IntermediateField.algebraMap_mem _ _)
  refine ⟨c i0, c0 i0 aux_sym_8999, fun i V hV => aux_mem_lem_2016 h hW hf (hF i) hV0 hV (aux_sym_4150 i), i0, aux_sym_8999, fun V hV => ?_⟩
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (aux_mem_lem_2016 h hW hf (hF i0) hV0 hV (aux_sym_4150 i0)))
    (not_lt.1 fun hl => ?_)
  have := aux_lt_lem_1322 h hW hf (hF i0) hV hV0 hl
  rw [aux_sym_5071] at this; exact lt_irrefl _ this

end aux_sym_5167.AuxNs99.AuxNs4087
