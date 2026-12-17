module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe173
public import Proofs.Measure.MeasureIntegrableIntegralLe45
public import Proofs.Measure.MeasureGaloisNumberFieldLe175
public import Proofs.Measure.MeasureGaloisNumberFieldLe170
public import Proofs.Measure.MeasureGaloisNumberFieldNeZero5
public import Proofs.Galois.GaloisNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberFieldLe214
public import Proofs.General.AuxLtLemmas21

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

theorem aux_lt_lem_1090 {T G e Λ d c : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have aux_sym_4786 : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have h_step_41509 : 0 < G := by linarith
  have h_step_38886 : e ≤ 1 := le_trans he1 (by rw [div_le_one aux_sym_4786]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have h_step_21523 : d ≤ G := hd.trans h_step_41943
  have aux_sym_4071 : c ≤ G := hc.trans h_step_41943
  have h_step_46287 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul aux_sym_4071 hS (by linarith) h_step_41509.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg h_step_41509.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left h_step_38886 (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul h_step_21523 (by linarith) hE h_step_41509.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have aux_sym_5406 : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have h_step_45996 : G ≠ 0 := h_step_41509.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have h_step_6393 : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := aux_sym_5406.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le h_step_38886
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg h_step_41509.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have h_step_19598 : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos h_step_41509 19) (mul_pos (by norm_num) (pow_pos he 18))) h_step_6393
  have h_step_43002 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ h_step_19598]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem aux_le_lem_4226 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (ha' : AuxNs5212 w sc c B m' a') (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m' q') {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    -(sc.e * sc.T ^ 2) ≤ aux_sym_6129 (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q' X') := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_27575 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith)
  obtain ⟨h_step_14040, hIn, -⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_le_lem_138 h_step_14040
  have hxa := R.approx X ha hq hX
  have h_step_18079 := R.approx X' ha' hq' hX'
  have hM := AuxNs3251.dist_le_lem_60 R hc ha ha' hq hq' hX hX'
  have h_step_29987 := aux_lt_lem_1090 hT h_step_41943 he he1 sc.fld_1990 (by linarith [w.card_lem_2.le, w.card_le_lem_138]) h_step_14040
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.le_of_dist_lem_6 hxa h_step_18079 he hS1 hS1 hK0 sc.ω hIn hM h_step_29987
  have h_step_21241 : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  rw [h_step_21241] at key
  have hx0 : 0 ≤ aux_sym_2804 (R.aux_sym_3555 a q X) := aux_sym_6881 _
  have h_step_54125 : 0 ≤ aux_sym_2804 (R.aux_sym_3555 a' q' X') := aux_sym_6881 _
  have h_step_14262 : aux_sym_2804 (R.aux_sym_3555 a q X) ≤ sc.T := AuxNs5404.aux_le_lem_3119 R hc ha hq hX
  have h_step_54937 : aux_sym_2804 (R.aux_sym_3555 a' q' X') ≤ sc.T := AuxNs5404.aux_le_lem_3119 R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + (aux_sym_2804 (R.aux_sym_3555 a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have aux_sym_4352 : r ^ 2 = (aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + (aux_sym_2804 (R.aux_sym_3555 a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h_step_16153 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (aux_sym_2804 (R.aux_sym_3555 a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have aux_sym_4200 : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have h_step_11167 : r ^ 2 = aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 + 2 * (aux_sym_2804 (R.aux_sym_3555 a q X) * sc.e) + aux_sym_2804 (R.aux_sym_3555 a' q' X') ^ 2 +
      2 * (aux_sym_2804 (R.aux_sym_3555 a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [aux_sym_4352]; ring
  have h1 : aux_sym_2804 (R.aux_sym_3555 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_14262 he.le
  have h_step_48525 : aux_sym_2804 (R.aux_sym_3555 a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_54937 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_16153 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, aux_sym_4200, h_step_11167, h1, h_step_48525, h2, h3, h4, h5, he]

theorem aux_le_lem_8864 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_9505 w.W Z) := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_27575 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith)
  have h_step_38886 : sc.e ≤ 1 := by linarith
  obtain ⟨h_step_14040, hIn, -⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_le_lem_138 h_step_14040
  have hxa := R.approx X ha hq hX
  have hFa := aux_sym_9833.Field.AuxNs305.aux_lem_15272 w aux_sym_5944 aux_sym_9572 he h_step_38886 hH
  have hM := MeasureGaloisNs87.dist_le_lem_81 R hc ha hq hX aux_sym_5944
  have h_step_28969 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_step_29987 := aux_sym_9833.Field.AuxNs305.AuxNs1462.aux_lt_lem_1045 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_step_41943 he he1 sc.fld_1990 h_step_28969 le_rfl
    aux_sym_4786.le le_rfl (by linarith [w.card_lem_2.le, w.card_le_lem_138]) h_step_14040 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.le_of_dist_lem_6 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_step_29987
  have h_step_21241 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.W Z) ^ 2 = H Z := aux_eq_lem_12804 aux_sym_5944
  rw [h_step_21241, aux_sym_4641] at key
  have h_step_8519 : 0 ≤ H Z := by rw [← aux_sym_4641]; positivity
  have hx0 : 0 ≤ aux_sym_2804 (R.aux_sym_3555 a q X) := aux_sym_6881 _
  have h_step_14262 : aux_sym_2804 (R.aux_sym_3555 a q X) ≤ sc.T := AuxNs5404.aux_le_lem_3119 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have aux_sym_4352 : r ^ 2 = (aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have h_step_16153 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have aux_sym_4200 : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_11167 : r ^ 2 = aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 + 2 * (aux_sym_2804 (R.aux_sym_3555 a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [aux_sym_4352]; ring
  have h1 : aux_sym_2804 (R.aux_sym_3555 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_14262 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_16153 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right aux_sym_9572 he.le
    linarith
  linarith only [key, hD, aux_sym_4200, h_step_11167, h1, h2, h3, h4, h5, he]

theorem aux_le_lem_4232 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (aux_sym_8534 : aux_sym_788) (hB : aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -sumDef_210 m a - sc.e * sc.T ^ 2 ≤ aux_sym_6129 (R.aux_sym_3555 a q X) (aux_sym_8534.aux_sym_191 w.W) := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_27575 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith)
  have h_step_38886 : sc.e ≤ 1 := by linarith
  obtain ⟨h_step_14040, hIn, -⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_le_lem_138 h_step_14040
  have hnn : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) = aux_sym_2804 (aux_sym_8534.top w.W) := (dist_eq_lem_16 (aux_sym_788.aux_sym_2786 (W := w.W) aux_sym_8534)).1
  have aux_sym_6804 : 0 ≤ aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) := aux_sym_6881 _
  have hN : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := aux_sym_6881 (aux_sym_8534.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := aux_sym_9833.Field.AuxNs305.aux_lem_17305 w aux_sym_8534 aux_sym_9572 he h_step_38886 hN
  have hM := MeasureGaloisNs211.dist_le_lem_321 R hc ha hq hX aux_sym_8534
  have h_step_28969 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_step_29987 := aux_sym_9833.Field.AuxNs305.AuxNs1462.aux_lt_lem_1045 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_step_41943 he he1 sc.fld_1990 h_step_28969 le_rfl
    aux_sym_4786.le le_rfl (by linarith [w.card_lem_2.le, w.card_le_lem_138]) h_step_14040 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.le_of_dist_lem_6 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_step_29987
  have h_step_21241 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have aux_sym_5782 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ aux_sym_5782]]
    exact Real.sqrt_sq he.le
  rw [h_step_21241] at key
  have aux_sym_7333 : 0 ≤ sumDef_210 m a := by
    unfold sumDef_210 integralNnrealFinsetDef_3
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_step_50788 : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := AuxNs26.AuxNs6603.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have h_step_35219 : sumDef_210 m a ≤ sc.T ^ 2 / 4 := AuxNs2470.aux_le_lem_475 ha h_step_50788
  have hx0 : 0 ≤ aux_sym_2804 (R.aux_sym_3555 a q X) := aux_sym_6881 _
  have h_step_14262 : aux_sym_2804 (R.aux_sym_3555 a q X) ≤ sc.T := AuxNs5404.aux_le_lem_3119 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 + 2 * sumDef_210 m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have aux_sym_4074 : s ^ 2 = (aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 + 2 * sumDef_210 m a :=
    Real.sq_sqrt (by positivity)
  have h_step_53037 : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ aux_sym_6804 hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have aux_sym_4200 : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_4906 : s ^ 2 = aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 + 2 * (aux_sym_2804 (R.aux_sym_3555 a q X) * sc.e) + sc.e * sc.e +
      aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 + 2 * sumDef_210 m a := by rw [aux_sym_4074]; ring
  have h1 : aux_sym_2804 (R.aux_sym_3555 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_14262 he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_53037 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_step_27575 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right aux_sym_9572 he.le
    linarith
  linarith only [key, hD, aux_sym_4200, h_step_4906, h1, h2, h3, h4, h5, he]

end aux_sym_10207.AuxNs205.AuxNs6105
