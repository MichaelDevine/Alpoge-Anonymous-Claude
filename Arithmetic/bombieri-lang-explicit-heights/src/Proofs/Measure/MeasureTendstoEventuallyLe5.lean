module

public import Proofs.Measure.MeasureTendstoEventually4
public import Proofs.Measure.MeasurableMeasureIntegrable43
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.TendstoEventuallyNhds2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L] {T K : L} {x : aux_sym_6440 L} {c : ℝ}

theorem aux_le_lem_5400 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    aux_sym_6129 (aux_sym_294 T) x - aux_sym_6129 (aux_sym_294 K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : aux_sym_81 K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [aux_eq_lem_12571 ha]; exact le_top
    · rw [aux_eq_lem_3421 ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := aux_le_lem_1525 le
  rwa [aux_eq_lem_6573, aux_eq_lem_12277] at mean

theorem aux_le_lem_8477 (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ aux_sym_6129 (aux_sym_294 T) x - aux_sym_6129 (aux_sym_294 K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ aux_sym_81 K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [aux_eq_lem_12571 ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [aux_eq_lem_3421 ha]; exact bot_le
  have mean := aux_le_lem_1525 le
  rwa [aux_eq_lem_6573, aux_eq_lem_12277] at mean

private theorem aux_le_lem_3383 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (aux_sym_294 T).step a ⊓ (aux_sym_294 K).step b ≤ (aux_sym_294 (T ⊔ K)).step a ⊓ (aux_sym_294 (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((aux_sym_294 T).anti h)).trans ?_)
  · simp only [aux_sym_4019]
    split_ifs <;> simp
  · simp only [aux_sym_4019]
    split_ifs <;> simp

theorem aux_eq_lem_11909 (T K : L) : aux_sym_294 T ⊞₂ aux_sym_294 K = aux_sym_294 (T ⊔ K) ⊞₂ aux_sym_294 (T ⊓ K) := by
  refine aux_eq_lem_3528 (fun c => ?_) ?_
  · rw [aux_lem_27740, aux_lem_27740]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (aux_le_lem_3383 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact aux_le_lem_3383 K T h
  · simp only [aux_eq_lem_2289, aux_eq_lem_8348, AuxStruct315.aux_sym_4634, le_refl]

theorem aux_le_lem_5322 (x y : aux_sym_6440 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  aux_le_lem_6193 x y a b

end aux_sym_4249.aux_sym_6440

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}

theorem aux_eq_lem_954 : aux_sym_4249.aux_sym_127 S.aux_sym_2816 = 1 :=
  tendsto_nhds_unique S.aux_sym_7520.tendsto_nhds_lem_223 (by simpa only [AuxNs2793.aux_sym_1852] using tendsto_const_nhds)

private theorem dist_eq_lem_44 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.aux_decl_920 y i) (S.aux_decl_920 y' i) = dist (y i) (y' i) / S.lam i := by
  rw [aux_decl_920, aux_decl_920, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem aux_eq_lem_2084 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    aux_sym_10020.aux_sym_6129 (S.aux_decl_920 y i) (S.aux_decl_920 y' i) = aux_sym_10020.aux_sym_6129 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [aux_decl_920, aux_decl_920, aux_sym_1725, eq_of_nnreal_lem_359, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem aux_eq_lem_6332 (y : ℕ → S.A.M.F) (i : ℕ) : (S.aux_decl_920 y i).aux_sym_181 = (y i).aux_sym_181 / S.lam i := by
  rw [aux_decl_920, aux_sym_6440.aux_sym_1080, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem aux_eq_lem_4034 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.aux_decl_920 y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [aux_decl_920, aux_sym_6440.aux_sym_10291 ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem of_eventually_filter_lem_33 {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    aux_sym_6440.AuxNs2532 R.U (S.aux_decl_920 y) := by
  refine .aux_lem_250 (a + 1) ?_
  filter_upwards [h, S.aux_le_lem_6335] with i hi h₁
  refine ((hi.aux_sym_7862.smul _).mono ?_).aux_eq_lem_10710
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem aux_sym_96.aux_sym_6996 (h : S.aux_sym_96 y x.1) : aux_sym_6440.AuxNs2532 R.U (S.aux_decl_920 y) := by
  refine .aux_lem_546 fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, aux_sym_5829⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.aux_decl_920 y', of_eventually_filter_lem_33 aux_sym_5829, ?_⟩
  simp only [dist_eq_lem_44]
  exact (h.tendsto_nhds_lem_268 rep).eventually_le_const close

theorem aux_sym_96.aux_eq_lem_7031 (h : S.aux_sym_96 y x.1) : aux_sym_6440.AuxNs2532 R.U (S.aux_decl_920 y) ∧ S.aux_sym_7520.aux_decl_25 (S.aux_decl_920 y) = S.aux_sym_240 x := by
  refine ⟨h.aux_sym_6996, dist_eq_zero.1 ?_⟩
  have lim := S.aux_sym_7520.tendsto_nhds_lem_268 h.aux_sym_6996 (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 x))
  simp only [dist_eq_lem_44] at lim
  exact (tendsto_nhds_unique lim (h.tendsto_nhds_lem_268 (S.aux_lem_28598 x))).trans (dist_self _)

theorem aux_lem_21358 : AuxNs3146 S.aux_sym_240 := by
  refine ⟨fun x z => ?_⟩
  have lim := S.aux_sym_7520.tendsto_nhds_lem_260 (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 x)) (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 z))
  simp only [aux_eq_lem_2084] at lim
  exact tendsto_nhds_unique lim (aux_sym_96.tendsto_nhds_lem_260 (S.aux_lem_28598 x) (S.aux_lem_28598 z))

theorem aux_eq_zero_lem_481 (x : S.X) : (S.aux_sym_240 x).aux_sym_181 = 0 := by
  have lim := S.aux_sym_7520.tendsto_nhds_lem_186 (aux_sym_96.aux_sym_6996 (S.aux_lem_28598 x))
  simp only [aux_eq_lem_6332] at lim
  exact tendsto_nhds_unique lim (S.aux_lem_28598 x).1.mean.tendsto_div_nhds_zero

theorem aux_injective_lem_249 : Function.Injective S.aux_sym_240 := fun x z h =>
  dist_eq_zero.1 (by rw [← aux_lem_21358.aux_sym_330, h, dist_self])

private theorem aux_lem_19382 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.aux_sym_205 T ≤ S.aux_sym_205 T' :=
  S.aux_sym_7520.tendsto_nhds_iff_lem_5.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (aux_sym_7315 hi).symm))

theorem aux_sym_96.aux_le_lem_2649 (h : S.aux_sym_96 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.aux_sym_205 (fun i => (y i).step (b i)) ≤ (S.aux_sym_240 x).step β := by
  rw [← h.aux_eq_lem_7031.2, S.aux_sym_7520.aux_sym_3316 h.aux_sym_6996]
  refine le_iInf₂ fun c hc => aux_lem_19382 ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.aux_le_lem_6335] with i hi h₁
  rw [aux_eq_lem_4034 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem aux_sym_96.le_of_tendsto_nhds_lem_20 (h : S.aux_sym_96 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.aux_sym_240 x).step β ≤ S.aux_sym_205 fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.aux_eq_lem_7031.2, S.aux_sym_7520.aux_sym_3316 h.aux_sym_6996]
  refine (iInf₂_le c hc').trans (aux_lem_19382 ?_)
  filter_upwards [hb.eventually_le_const hc, S.aux_le_lem_6335] with i hi h₁
  rw [aux_eq_lem_4034 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem eventually_filter_le_lem_77 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.aux_sym_4491.atTop_mul_atTop₀ AuxNs6363.tendsto_filter_lem_9).eventually_ge_atTop c

private theorem aux_sym_2464.eventually_filter_le_lem_19 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', eventually_filter_le_lem_77 (S := S) 4] with i hi hi' four
  have main := S.d.aux_lem_171 (h.word i) (h'.word i)
  have aux_sym_3781 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem aux_sym_2464.aux_decl_213 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : S.aux_sym_2464 (T ⊔ T') :=
  ⟨fun i => aux_sym_279.aux_lem_28282 (h.word i) (h'.word i), (h.eventually_filter_le_lem_19 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (aux_sym_279.aux_lem_2807 (h.word i) (h'.word i))))⟩

theorem aux_sym_2464.aux_decl_208 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : S.aux_sym_2464 (T ⊓ T') :=
  ⟨fun i => aux_sym_279.aux_lem_2807 (h.word i) (h'.word i), (h.eventually_filter_le_lem_19 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (aux_sym_279.aux_lem_28282 (h.word i) (h'.word i))))⟩

private theorem aux_sym_2464.eventually_filter_le_lem_14 (h : S.aux_sym_2464 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem aux_sym_2464.tendsto_nhds_lem_82 (h : S.aux_sym_2464 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.aux_sym_92 T)) := by
  obtain ⟨C, hC⟩ := h.eventually_filter_le_lem_14
  refine tendsto_nhds_lem_109 R.U (C := C) ?_
  filter_upwards [hC, eventually_filter_le_lem_77 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem aux_lem_7496 (U : S.A.M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by simp), aux_sym_6440.aux_eq_lem_12890 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [aux_sym_6440.aux_sym_4019, low, high]

private theorem aux_sym_3319 (T : S.AuxNs4330) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ aux_sym_3844.aux_sym_6360 (T i) := aux_sym_7861.aux_sym_10201 (T i)
  have h₁ : aux_sym_3844.aux_sym_6360 (T i) ≤ 1 := (aux_sym_7861.aux_sym_630 (T i)).trans_eq (AuxNs2793.aux_sym_1852 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem aux_lem_8494 (T : S.AuxNs4330) (i : ℕ) : aux_sym_10033.AuxNs2652 (S.aux_sym_10370 T i) (S.lam i) := by
  have aux_sym_5829 := (aux_lem_7496 (T i)).smul (S.lam i)
  have shift := aux_sym_3319 T i
  refine ⟨?_, ?_, aux_sym_5829.aux_sym_7862.high _ ?_⟩
  · simpa only [aux_sym_10370, Int.cast_neg] using (aux_sym_5829.aux_sym_366 (-⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋)).1
  · rw [aux_sym_10370, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_lem_33349]
    split_ifs
    · exact aux_sym_6440.aux_eq_lem_12571 (by linarith [shift.2])
    · exact aux_sym_6440.aux_eq_lem_13615 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem aux_eq_lem_13352 (T : S.AuxNs4330) (i : ℕ) : (S.aux_sym_10370 T i).aux_sym_181 = Int.fract (S.lam i * aux_sym_3844.aux_sym_6360 (T i)) := by
  rw [aux_sym_10370, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_lem_8348, AuxNs2793.aux_sym_1852, Int.fract, aux_sym_3844.aux_eq_lem_4150,
    NNReal.coe_natCast]
  ring

private theorem aux_eq_lem_9505 (T : S.AuxNs4330) (i : ℕ) : S.d.D (S.aux_sym_10370 T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [aux_sym_10370, S.d.aux_sym_2338, S.d.aux_eq_lem_1792, NNReal.coe_natCast, mul_neg]

private theorem aux_sym_2464.aux_lem_6531 (h : S.aux_sym_2464 T) : S.aux_sym_7570 (S.aux_sym_10370 T) := by
  refine ⟨fun i => ((aux_sym_279.AuxNs1526.aux_sym_294 (h.word i)).smul _).aux_sym_366 _, ⟨S.lam, aux_lem_8494 T, AuxNs2793.filter_lem_14 S⟩,
    AuxNs2793.filter_of_tendsto_nhds_lem S (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [aux_eq_lem_13352, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.eventually_filter_le_lem_14
    refine .of_bound C ?_
    filter_upwards [hC, AuxNs2793.aux_lem_21404 S] with i hi pos
    rw [aux_eq_lem_9505, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem aux_sym_2464.aux_lem_21023 (h : S.aux_sym_2464 T) : S.aux_sym_96 (S.aux_sym_10370 T) (S.aux_decl_224 T).1 := by
  obtain ⟨w, hw⟩ := h.aux_lem_6531.aux_lem_93 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (aux_lem_8494 T i).aux_sym_7862.aux_sym_9458 (Nat.cast_nonneg _) (AuxNs2793.aux_sym_1852 S.A).le⟩
  have bdd : w ∈ S.AuxNs1071 1 := ⟨_, hw, .of_forall fun i => by simpa using aux_lem_8494 T i⟩
  have ex : ∃ x : S.X, S.aux_sym_96 (S.aux_sym_10370 T) x.1 := ⟨⟨w, AuxNs1071.aux_sym_939 bdd⟩, hw⟩
  rw [aux_decl_224, dite_eq_left ex]
  exact ex.choose_spec

theorem aux_sym_2464.aux_eq_lem_7415 (h : S.aux_sym_2464 T) : S.ht (S.aux_sym_10370 T) = -S.aux_sym_92 T := by
  refine aux_eq_lem_6276 (h.tendsto_nhds_lem_82.neg.congr' ?_)
  filter_upwards [S.aux_le_lem_6335] with i h₁
  rw [aux_eq_lem_9505, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem aux_sym_2464.aux_le_lem_3458 (h : S.aux_sym_2464 T) : S.D (S.aux_decl_224 T) ≤ -S.aux_sym_92 T := (S.aux_le_lem_6301 h.aux_lem_21023).trans_eq h.aux_eq_lem_7415

private theorem aux_lem_24967 (T : S.AuxNs4330) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.aux_decl_920 (S.aux_sym_10370 T) i =
    (aux_sym_6440.aux_sym_294 (T i)).aux_sym_366 (-(((⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_eq_lem_4034 _ hi, aux_sym_10370, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_nhds_lem_248 (T : S.AuxNs4330) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.aux_sym_205 T))) := by
  have small := AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (f := fun i => Int.fract (S.lam i * aux_sym_3844.aux_sym_6360 (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.aux_sym_7520.tendsto_nhds_lem_153 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.aux_le_lem_6335] with i h₁
  rw [Int.fract, aux_sym_3844.aux_eq_lem_4150]
  field_simp
  ring

theorem aux_sym_2464.aux_eq_lem_4374 (h : S.aux_sym_2464 T) : S.aux_sym_240 (S.aux_decl_224 T) = (aux_sym_6440.aux_sym_294 (S.aux_sym_205 T)).aux_sym_2728 := by
  rw [← h.aux_lem_21023.aux_eq_lem_7031.2, S.aux_sym_7520.eq_of_eventually_lem_4 (S.aux_le_lem_6335.mono fun _ => aux_lem_24967 T),
    (S.aux_sym_7520.eq_of_tendsto_nhds_lem_9 (S.aux_sym_7520.aux_eq_lem_1514 T).1 (tendsto_nhds_lem_248 T).neg).2, (S.aux_sym_7520.aux_eq_lem_1514 T).2, aux_sym_6440.aux_sym_2728,
    aux_sym_6440.aux_eq_lem_8348]

theorem aux_sym_2464.aux_eq_lem_13293 (h : S.aux_sym_2464 T) (x : S.X) : AuxNs4291.aux_sym_6129 (S.aux_decl_224 T) x = aux_sym_10020.aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.aux_sym_205 T)) (S.aux_sym_240 x) := by
  rw [← aux_lem_21358.aux_sym_6129, h.aux_eq_lem_4374, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_2540, aux_eq_zero_lem_481, mul_zero, add_zero]

theorem aux_sym_2464.dist_le_lem_217 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') : dist (S.aux_decl_224 T) (S.aux_decl_224 T') ^ 2 ≤ aux_decl_247 (S.aux_sym_205 T) (S.aux_sym_205 T') := by
  rw [← aux_lem_21358.aux_sym_330, h.aux_eq_lem_4374, h'.aux_eq_lem_4374, ← aux_sym_6440.dist_eq_lem_60]
  exact pow_le_pow_left₀ dist_nonneg (aux_sym_6440.dist_le_lem_184 aux_eq_lem_954 _ _) 2

private theorem aux_eq_lem_4237 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

theorem aux_sym_2464.aux_eq_lem_13121 (h : S.aux_sym_2464 T) (h' : S.aux_sym_2464 T') :
    (S.aux_decl_224 T ⊞ S.aux_decl_224 T' : S.X) = S.aux_decl_224 (T ⊔ T') ⊞ S.aux_decl_224 (T ⊓ T') := by
  refine aux_injective_lem_249 ?_
  rw [aux_lem_21358.box, aux_lem_21358.box, h.aux_eq_lem_4374, h'.aux_eq_lem_4374, (h.aux_decl_213 h').aux_eq_lem_4374, (h.aux_decl_208 h').aux_eq_lem_4374, aux_eq_lem_4237, aux_eq_lem_4237,
    S.aux_sym_7061, S.aux_sym_4040, aux_sym_6440.aux_eq_lem_11909]

end AuxStruct10
end aux_sym_4249.AuxNs1028
