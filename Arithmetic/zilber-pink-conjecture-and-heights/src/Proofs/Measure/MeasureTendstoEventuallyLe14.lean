module

public import Proofs.Measure.MeasureTendstoEventually23
public import Proofs.Measure.MeasurableMeasureIntegrable148
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.TendstoEventuallyNhds20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L] {T K : L} {x : aux_sym_6440 L} {c : ℝ}

theorem aux_le_lem_5400 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    aux_sym_6129 (aux_sym_294 T) x - aux_sym_6129 (aux_sym_294 K) x ≤ c * (val T - val K) := by
  haveI := Fact.mk h
  rw [← aux_eq_lem_6573 K T x, ← show aux_sym_127 (Set.Icc K T) = val T - val K from aux_sym_7861.aux_eq_lem_1032 ⊤,
      ← aux_eq_lem_12277]
  refine aux_le_lem_1525 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [aux_eq_lem_12571 ha]
    exact le_top
  · rw [aux_eq_lem_3421 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem aux_le_lem_8477 (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ aux_sym_6129 (aux_sym_294 T) x - aux_sym_6129 (aux_sym_294 K) x := by
  haveI := Fact.mk h
  rw [← aux_eq_lem_6573 K T x, ← show aux_sym_127 (Set.Icc K T) = val T - val K from aux_sym_7861.aux_eq_lem_1032 ⊤,
      ← aux_eq_lem_12277]
  refine aux_le_lem_1525 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [aux_eq_lem_12571 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [aux_eq_lem_3421 ha]
    exact bot_le
private theorem aux_le_lem_3383 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (aux_sym_294 T).step a ⊓ (aux_sym_294 K).step b ≤ (aux_sym_294 (T ⊔ K)).step a ⊓ (aux_sym_294 (T ⊓ K)).step b := by
  simp only [aux_sym_4019]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem aux_eq_lem_11909 (T K : L) : aux_sym_294 T ⊞₂ aux_sym_294 K = aux_sym_294 (T ⊔ K) ⊞₂ aux_sym_294 (T ⊓ K) := by
  refine aux_eq_lem_1030 (fun a b => ?_) (by simp only [aux_eq_lem_2289, aux_eq_lem_8348, AuxStruct315.aux_sym_4634,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (aux_le_lem_3383 T K hab).trans (aux_le_lem_6193 _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (aux_le_lem_3383 K T hab).trans (aux_le_lem_6193 _ _ b a)
theorem aux_le_lem_5322 (x y : aux_sym_6440 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  aux_le_lem_6193 x y a b
end aux_sym_4249.aux_sym_6440

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}

theorem aux_eq_lem_954 : aux_sym_4249.aux_sym_127 S.aux_sym_2816 = 1 :=
  tendsto_nhds_unique S.aux_sym_7520.tendsto_nhds_lem_223 (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem aux_eq_lem_2084 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    aux_sym_10020.aux_sym_6129 (S.aux_decl_920 y i) (S.aux_decl_920 y' i) = aux_sym_10020.aux_sym_6129 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [aux_decl_920, aux_decl_920, aux_sym_10020.aux_sym_3973, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem aux_eq_lem_4034 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.aux_decl_920 y i).step a = (y i).step (a * S.lam i) := by
  rw [aux_decl_920, aux_sym_6440.aux_sym_10291 (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem aux_sym_96.aux_sym_6996 (h : S.aux_sym_96 y x.1) : aux_sym_6440.AuxNs2532 R.U (S.aux_decl_920 y) := by
  refine aux_sym_6440.AuxNs2532.aux_lem_546 fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.aux_decl_920 y', aux_sym_6440.AuxNs2532.aux_lem_250 (a + 1) ?_, ?_⟩
  · filter_upwards [hb, AuxNs2793.aux_le_lem_6335 S] with i hi hl
    refine aux_sym_6440.AuxNs381.aux_eq_lem_10710 ((hi.aux_sym_7862.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.tendsto_nhds_lem_268 h').eventually_lt_const hd] with i hi
    rw [aux_decl_920, aux_decl_920, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem aux_sym_96.aux_eq_lem_7031 (h : S.aux_sym_96 y x.1) :
    aux_sym_6440.AuxNs2532 R.U (S.aux_decl_920 y) ∧ S.aux_sym_7520.aux_decl_25 (S.aux_decl_920 y) = S.aux_sym_240 x := by
  refine ⟨aux_sym_96.aux_sym_6996 h, ?_⟩
  have hr := S.aux_lem_28598 x
  rw [aux_sym_240, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.aux_sym_7520.tendsto_nhds_lem_268 (aux_sym_96.aux_sym_6996 h) (aux_sym_96.aux_sym_6996 hr)) ?_
  simpa only [aux_decl_920, aux_decl_920, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.tendsto_nhds_lem_268 hr
theorem aux_lem_21358 : AuxNs3146 S.aux_sym_240 :=
  ⟨fun x z => show _ = aux_sym_10020.aux_sym_6129 x.1 z.1 from tendsto_nhds_unique
    (S.aux_sym_7520.tendsto_nhds_lem_260 (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 x)) (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 z)))
    (by simpa only [aux_eq_lem_2084] using (S.aux_lem_28598 x).tendsto_nhds_lem_260 (S.aux_lem_28598 z))⟩
theorem aux_eq_zero_lem_481 (x : S.X) : (S.aux_sym_240 x).aux_sym_181 = 0 :=
  tendsto_nhds_unique (S.aux_sym_7520.tendsto_nhds_lem_186 (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 x))) (by
    simpa only [aux_decl_920, aux_sym_6440.aux_sym_1080, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.aux_lem_28598 x).1.mean.tendsto_div_nhds_zero)
theorem aux_injective_lem_249 : Function.Injective S.aux_sym_240 :=
  fun x z e => dist_eq_zero.1 (by rw [← (aux_lem_21358 (S := S)).aux_sym_330 x z, e, dist_self])
private theorem aux_lem_19382 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.aux_sym_205 T ≤ S.aux_sym_205 T' := by
  have e : S.aux_sym_205 T = S.aux_sym_205 (T ⊓ T') := S.aux_sym_7520.aux_eq_lem_16480 (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.aux_sym_4040]
  exact inf_le_right
theorem aux_sym_96.aux_le_lem_2649 (h : S.aux_sym_96 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.aux_sym_205 (fun i => (y i).step (b i)) ≤ (S.aux_sym_240 x).step β := by
  rw [← (aux_sym_96.aux_eq_lem_7031 h).2, S.aux_sym_7520.aux_sym_3316 (aux_sym_96.aux_eq_lem_7031 h).1]
  refine le_iInf₂ fun c hc => aux_lem_19382 ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    AuxNs2793.aux_le_lem_6335 S] with i hi hl
  rw [aux_eq_lem_4034 y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem aux_sym_96.le_of_tendsto_nhds_lem_20 (h : S.aux_sym_96 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.aux_sym_240 x).step β ≤ S.aux_sym_205 fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (aux_sym_96.aux_eq_lem_7031 h).2, S.aux_sym_7520.aux_sym_3316 (aux_sym_96.aux_eq_lem_7031 h).1]
  refine (iInf₂_le c h₂).trans (aux_lem_19382 ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), AuxNs2793.aux_le_lem_6335 S] with i hi hl
  rw [aux_eq_lem_4034 y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem aux_sym_2464.eventually_filter_le_lem_19 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', AuxNs2793.aux_le_lem_6335 S, AuxNs2793.aux_le_lem_4201 R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.aux_lem_171 (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem aux_sym_2464.aux_decl_213 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : S.aux_sym_2464 (T ⊔ T') :=
  let ⟨C, hC⟩ := aux_sym_2464.eventually_filter_le_lem_19 h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem aux_sym_2464.aux_decl_208 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : S.aux_sym_2464 (T ⊓ T') :=
  let ⟨C, hC⟩ := aux_sym_2464.eventually_filter_le_lem_19 h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem aux_sym_2464.eventually_filter_le_lem_14 (h : S.aux_sym_2464 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem aux_sym_2464.tendsto_nhds_lem_82 (h : S.aux_sym_2464 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.aux_sym_92 T)) := by
  obtain ⟨C, hC⟩ := aux_sym_2464.eventually_filter_le_lem_14 h
  refine tendsto_nhds_lem_109 R.U (C := C) ?_
  filter_upwards [hC, AuxNs2793.aux_le_lem_6335 S, AuxNs2793.aux_le_lem_4201 R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem aux_lem_7496 (U : S.A.M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by simp), aux_sym_6440.aux_eq_lem_12890 U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [aux_sym_6440.aux_sym_4019, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem aux_sym_3319 (T : S.AuxNs4330) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← aux_sym_3844.aux_eq_lem_4150, ← AuxNs2793.aux_sym_1852 S.A]
      exact aux_sym_7861.aux_sym_630 _))⟩
theorem aux_lem_8494 (T : S.AuxNs4330) (i : ℕ) : aux_sym_10033.AuxNs2652 (S.aux_sym_10370 T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [aux_sym_10370, h0, aux_sym_10020.zero_smul'] using aux_sym_10033.AuxNs2652.aux_sym_256
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := aux_sym_3319 T i
  have base := ((aux_lem_7496 (T i)).smul (S.lam i)).aux_sym_366 (-⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋)
  simp only [aux_sym_10370, aux_sym_10033.AuxNs2652, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, aux_sym_6440.aux_eq_lem_13615 _ ?_, aux_sym_6440.aux_eq_lem_12890 _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem aux_eq_lem_9505 (T : S.AuxNs4330) (i : ℕ) : S.d.D (S.aux_sym_10370 T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [aux_sym_10370, S.d.aux_sym_2338, S.d.aux_eq_lem_1792, NNReal.coe_natCast]
  ring
private theorem aux_sym_2464.aux_lem_6531 (h : S.aux_sym_2464 T) : S.aux_sym_7570 (S.aux_sym_10370 T) := by
  obtain ⟨C, hC⟩ := aux_sym_2464.eventually_filter_le_lem_14 h
  refine ⟨fun i => ((aux_sym_279.AuxNs1526.aux_sym_294 (h.word i)).smul _).aux_sym_366 _,
    ⟨S.lam, fun i => aux_lem_8494 T i, AuxNs2793.filter_lem_14 S⟩,
    AuxNs2793.filter_of_tendsto_nhds_lem S
      (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [aux_sym_10370, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_lem_8348, AuxNs2793.aux_sym_1852,
      aux_sym_3844.aux_eq_lem_4150, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, AuxNs2793.aux_le_lem_4201 R] with i h₁ h₂
    have h_step_17229 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [aux_eq_lem_9505, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg h_step_17229,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ h_step_17229]
theorem aux_sym_2464.aux_lem_21023 (h : S.aux_sym_2464 T) : S.aux_sym_96 (S.aux_sym_10370 T) (S.aux_decl_224 T).1 := by
  obtain ⟨x, hx⟩ := (aux_sym_2464.aux_lem_6531 h).aux_lem_93 ⟨1, .of_forall fun i => by
    simpa using (aux_lem_8494 T i).aux_sym_7862.aux_sym_9458 (Nat.cast_nonneg _)
      (AuxNs2793.aux_sym_1852 S.A).le⟩
  have ex : ∃ x : S.X, S.aux_sym_96 (S.aux_sym_10370 T) x.1 :=
    ⟨⟨x, AuxNs1071.aux_sym_939 (a := 1) ⟨_, hx, .of_forall fun i => by simpa using aux_lem_8494 T i⟩⟩, hx⟩
  rw [aux_decl_224, dif_pos ex]
  exact ex.choose_spec
theorem aux_sym_2464.aux_eq_lem_7415 (h : S.aux_sym_2464 T) : S.ht (S.aux_sym_10370 T) = -S.aux_sym_92 T := by
  refine aux_eq_lem_6276 ((aux_sym_2464.tendsto_nhds_lem_82 h).neg.congr' ?_)
  filter_upwards [AuxNs2793.aux_le_lem_6335 S, AuxNs2793.aux_le_lem_4201 R] with i h₁ h₂
  rw [aux_eq_lem_9505]
  field_simp
theorem aux_sym_2464.aux_le_lem_3458 (h : S.aux_sym_2464 T) : S.D (S.aux_decl_224 T) ≤ -S.aux_sym_92 T :=
  (S.aux_le_lem_6301 (aux_sym_2464.aux_lem_21023 h)).trans_eq (aux_sym_2464.aux_eq_lem_7415 h)
private theorem aux_lem_24967 (T : S.AuxNs4330) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.aux_decl_920 (S.aux_sym_10370 T) i =
    (aux_sym_6440.aux_sym_294 (T i)).aux_sym_366 (-(((⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have aux_sym_8036 : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [aux_eq_lem_4034 _ hi]
  simp only [aux_sym_10370, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 aux_sym_8036, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem aux_sym_2464.aux_eq_lem_4374 (h : S.aux_sym_2464 T) : S.aux_sym_240 (S.aux_decl_224 T) = (aux_sym_6440.aux_sym_294 (S.aux_sym_205 T)).aux_sym_2728 := by
  obtain ⟨γ, e⟩ : ∃ γ, S.aux_sym_240 (S.aux_decl_224 T) = (aux_sym_6440.aux_sym_294 (S.aux_sym_205 T)).aux_sym_366 γ := ⟨_, by
    rw [← (aux_sym_96.aux_eq_lem_7031 (aux_sym_2464.aux_lem_21023 h)).2,
      S.aux_sym_7520.eq_of_eventually_lem_4 ((AuxNs2793.aux_le_lem_6335 S).mono fun i hi => aux_lem_24967 T hi),
      (S.aux_sym_7520.eq_of_tendsto_nhds_lem_9 (S.aux_sym_7520.aux_eq_lem_1514 T).1 (tendsto_nhds_lem_109 R.U (C := 1) ?_)).2,
      (S.aux_sym_7520.aux_eq_lem_1514 T).2]
    filter_upwards [AuxNs2793.aux_le_lem_6335 S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (aux_sym_3319 T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (aux_sym_3319 T i).2⟩
  rw [← aux_sym_6440.aux_eq_lem_14391 aux_eq_lem_954 _ γ, ← e, aux_sym_6440.aux_sym_2728, aux_eq_zero_lem_481, neg_zero, aux_sym_6440.aux_eq_lem_6083]
theorem aux_sym_2464.aux_eq_lem_13293 (h : S.aux_sym_2464 T) (x : S.X) :
    AuxNs4291.aux_sym_6129 (S.aux_decl_224 T) x = aux_sym_10020.aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.aux_sym_205 T)) (S.aux_sym_240 x) := by
  rw [← (aux_lem_21358 (S := S)).aux_sym_6129, aux_sym_2464.aux_eq_lem_4374 h, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_2540, aux_eq_zero_lem_481, mul_zero,
    add_zero]
theorem aux_sym_2464.dist_le_lem_217 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    dist (S.aux_decl_224 T) (S.aux_decl_224 T') ^ 2 ≤ aux_decl_247 (S.aux_sym_205 T) (S.aux_sym_205 T') := by
  rw [← (aux_lem_21358 (S := S)).aux_sym_330, aux_sym_2464.aux_eq_lem_4374 h, aux_sym_2464.aux_eq_lem_4374 h', ← aux_sym_6440.dist_eq_lem_60]
  exact pow_le_pow_left₀ dist_nonneg (aux_sym_6440.dist_le_lem_184 (aux_eq_lem_954 (S := S)) _ _) 2
private theorem aux_eq_lem_4237 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  have e : ∀ (a b : aux_sym_6440 L) (c : ℝ), a ⊞₂ b.aux_sym_366 c = (a ⊞₂ b).aux_sym_366 c := fun a b c => by
    rw [aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494]
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, e, aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289]
  congr 1
  ring
theorem aux_sym_2464.aux_eq_lem_13121 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    (S.aux_decl_224 T ⊞ S.aux_decl_224 T' : S.X) = S.aux_decl_224 (T ⊔ T') ⊞ S.aux_decl_224 (T ⊓ T') := by
  refine aux_injective_lem_249 ?_
  rw [(aux_lem_21358 (S := S)).box, (aux_lem_21358 (S := S)).box, aux_sym_2464.aux_eq_lem_4374 h, aux_sym_2464.aux_eq_lem_4374 h',
    aux_sym_2464.aux_eq_lem_4374 (h.aux_decl_213 h'), aux_sym_2464.aux_eq_lem_4374 (h.aux_decl_208 h'), aux_eq_lem_4237, aux_eq_lem_4237, S.aux_sym_7061, S.aux_sym_4040,
    aux_sym_6440.aux_eq_lem_11909]
end AuxStruct10
end aux_sym_4249.AuxNs1028
