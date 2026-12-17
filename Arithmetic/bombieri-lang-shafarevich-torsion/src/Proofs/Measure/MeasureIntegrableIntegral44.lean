module

public import Proofs.Matrix.MatrixFilterEnnrealEqZero

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs3247
open AuxStruct26 AuxStruct26.Sub aux_sym_223
variable {T : aux_sym_223} {n : T.toAuxStruct26.Sub Unit}

theorem integrable_lem_51 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toAuxStruct26.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.aux_sym_9569 (-r) B)).toReal

theorem aux_le_lem_6484 (A B : T.toAuxStruct26.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem aux_eq_lem_5494 (A B : T.L Unit) (r : ℝ) : AuxStruct315.rel A (AuxNs3889.shift r B) = drop A.1 B.1 r := by
  have e : (AuxNs3889.shift r B).1 = T.aux_sym_9569 (-r) B.1 := by rw [T.fld_178, neg_neg]; rfl
  rw [drop, ← e, ← T.fld_2898, ← aux_eq_lem_499 inf_le_left]
  exact (aux_eq_lem_10697 A.2 (A ⊓ AuxNs3889.shift r B).2).symm

theorem aux_sym_9886 (x x' : T.toAuxStruct262.X) (r : ℝ) : AuxNs423.aux_sym_3447 x x' r = drop x.pt.1 x'.pt.1 r := aux_eq_lem_5494 _ _ r

theorem aux_sym_1131 : (AuxNs3889.base : T.L Unit).1 = T.o := AuxStruct26.Sub.aux_eq_lem_16223 T.o

variable {A A' B B' : T.toAuxStruct26.Sub Unit}

theorem aux_eq_lem_136 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, aux_eq_lem_845 (T.fld_1412 _ hB)]

theorem aux_lem_18065 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (aux_ne_lem_71 (T.fld_1412 _ hA) (aux_mem_lem_1060 (-r) hB))
    (T.aux_le_lem_9646 A (aux_sym_9837 (neg_le_neg h) (T.fld_1412 _ hB)))

theorem aux_eq_zero_lem_585 (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.aux_sym_9569 (-a) T.o) (h' : T.aux_sym_9569 b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.fld_1412 _ (aux_mem_lem_1934 (T := T))
  have : A ≤ T.aux_sym_9569 (-r) B :=
    calc A ≤ T.aux_sym_9569 (-r + b) T.o := h.trans (aux_sym_9837 (by linarith) ho)
      _ ≤ T.aux_sym_9569 (-r) B := by
        rw [aux_lem_19528 _ _ ho]
        exact (aux_sym_4375 _ (T.aux_sym_7336 _ _ ho) (T.fld_1412 _ hB)).2 h'
  rw [drop, T.aux_sym_7315 this, ENNReal.toReal_zero]

def aux_sym_296 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.aux_sym_9569 φ T.o ≤ n) (h' : n ≤ T.aux_sym_9569 (-φ) T.o) : T.toAuxStruct262.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.fld_178 (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((aux_eq_lem_845 (T.fld_1412 _ hn)).ge.trans (aux_sym_9837 (neg_nonpos.2 hs) (T.fld_1412 _ hn))).trans this.le
  aux_sym_4056 := by
    simp only [aux_eq_lem_5494, aux_sym_1131]
    exact integrable_lem_51 (aux_lem_18065 hn aux_mem_lem_1934) (a := φ + 0) fun r =>
      aux_eq_zero_lem_585 aux_mem_lem_1934 h' (aux_eq_lem_845 (T.fld_1412 _ aux_mem_lem_1934)).le
  aux_sym_2722 := by
    simp only [aux_eq_lem_5494, aux_sym_1131]
    refine integrable_lem_51 (aux_lem_18065 aux_mem_lem_1934 hn) (a := 0 + φ) fun r => aux_eq_zero_lem_585 hn ?_ h
    rw [neg_zero, aux_eq_lem_845 (T.fld_1412 _ aux_mem_lem_1934)]

theorem dist_le_lem_31 (x x' : T.toAuxStruct262.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.aux_eq_zero_lem_1373, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := AuxNs423.aux_lem_8969 x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, aux_sym_9886, aux_eq_lem_136 x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem aux_lem_575 (x x' : T.toAuxStruct262.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [AuxNs423.integral_dist_eq_lem_3, aux_sym_9886]

theorem dist_le_lem_383 (x x' : T.toAuxStruct262.X) {φ : ℝ} (h₁ : T.aux_sym_9569 φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.aux_sym_9569 (-φ) T.o)
    (h₁' : T.aux_sym_9569 φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.aux_sym_9569 (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := aux_le_lem_5341 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (aux_le_lem_6484 _ _ r) (aux_le_lem_6484 _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← aux_eq_lem_136 x'.pt.2, ← aux_eq_lem_136 x.pt.2]
        exact add_le_add (aux_lem_18065 x.pt.2 x'.pt.2 (le_of_lt hr)) (aux_lem_18065 x'.pt.2 x.pt.2 (le_of_lt hr))
      · have h_step_13460 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), aux_eq_zero_lem_585 x'.pt.2 h₂ h₁' h_step_13460,
          aux_eq_zero_lem_585 x.pt.2 h₂' h₁         h_step_13460, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [aux_lem_575, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toAuxStruct262.X) (φ : ℕ) : T.toAuxStruct262.X :=
  aux_sym_296 (n := x.pt.1 ⊓ T.aux_sym_9569 (-(φ : ℝ)) T.o ⊔ T.aux_sym_9569 φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (aux_mem_lem_1060 _ aux_mem_lem_1934)) (aux_mem_lem_1060 _ aux_mem_lem_1934)) le_sup_right
    (sup_le inf_le_right (aux_sym_9837 (neg_le_self φ.cast_nonneg) (T.fld_1412 _ aux_mem_lem_1934)))

theorem aux_eq_lem_2157 (x : T.toAuxStruct262.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.aux_sym_9569 (-(φ : ℝ)) T.o ⊔ T.aux_sym_9569 φ T.o := rfl

theorem tendsto_nhds_lem_229 (x : T.toAuxStruct262.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, AuxStruct26.Sub.aux_eq_lem_16223, aux_eq_lem_2157]
  rw [add_comm, T.aux_eq_lem_8750 inf_le_left]
  exact add_le_add ((T.aux_le_lem_9646 _ le_sup_left).trans_eq (T.fld_2898 _ _)) le_rfl

theorem aux_le_lem_3534 (x : T.toAuxStruct262.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.fld_1412 _ (aux_mem_lem_1934 (T := T))
  have hx := T.fld_1412 _ x.pt.2
  have hxr : x.pt.1 ≤ T.aux_sym_9569 (-r) x.pt.1 := (aux_eq_lem_845 hx).ge.trans (aux_sym_9837 (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (aux_ne_lem_71 ho (aux_mem_lem_1060 _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (aux_ne_lem_71 hx (aux_mem_lem_1060 _ aux_mem_lem_1934)) ?_)
  · rw [aux_eq_lem_2157, T.aux_eq_lem_8750 (inf_le_left.trans hxr)]
    exact T.aux_le_lem_5168 (T.aux_sym_2354 _ φ.cast_nonneg _ ho) _
  · rw [← T.fld_2898 x.pt.1 (T.aux_sym_9569 (-r) T.o)]
    refine T.aux_le_lem_9646 _ ?_
    rw [aux_eq_lem_2157, aux_eq_lem_4766 _ ((T.C _).inf_mem hx (T.aux_sym_7336 _ _ ho)) (T.aux_sym_7336 _ _ ho), aux_eq_lem_5686 _ hx (T.aux_sym_7336 _ _ ho),
      ← aux_lem_19528 _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (aux_sym_9837 (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendsto_nhds_lem_198 (x : T.toAuxStruct262.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.aux_sym_4056
    have h₂ := x.aux_sym_2722
    simp only [aux_eq_lem_5494, aux_sym_1131] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (aux_lem_18065 (trunc x φ).pt.2 x.pt.2).add (aux_lem_18065 x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (aux_le_lem_6484 _ _ r) (aux_le_lem_6484 _ _ r)
  have aux_sym_6647 : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_nhds_lem_229 x)).congr fun φ => ?_
    rw [aux_eq_lem_136 x.pt.2, aux_eq_lem_136 (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (aux_ne_lem_71 (T.fld_1412 _ (trunc x φ).pt.2) x.pt.2) (aux_ne_lem_71 (T.fld_1412 _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact aux_le_lem_3534 x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) aux_sym_6647))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [aux_lem_575, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end aux_sym_4249.AuxNs3247
