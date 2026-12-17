module

public import Proofs.Measure.MeasureIntegrableNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Polynomial.PolyMatrixIdealNeZero
public import Proofs.Measure.MeasureZmodDistLe65
public import Proofs.Measure.MeasurableMeasureIntegrable99
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasurableMeasureIntegral71

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5048

open MeasureTheory Set
open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L}

theorem integral_lem_21 {cp : FinsetStruct h.toExt} (S : AuxNs2966 h cp p) {x z : h.W.M.F} (hxz : x.aux_sym_181 = z.aux_sym_181)
    {v : h.W.M.F} {R : ℝ} (aux_sym_6589 : aux_sym_6440.AuxNs381 v R) (hfin : (range v.step).Finite) :
    aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 v) - aux_sym_6129 (S.aux_sym_27 z) (S.aux_sym_27 v) =
      ∫ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red (v.step a))) (S.aux_sym_27 x) - aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red (v.step a))) (S.aux_sym_27 z)) := by
  have h_step_54988 : (S.aux_sym_27 x).aux_sym_181 = x.aux_sym_181 := (S.res.aux_eq_lem_3563 x).1
  have h_step_51707 : (S.aux_sym_27 z).aux_sym_181 = z.aux_sym_181 := (S.res.aux_eq_lem_3563 z).1
  have hanti : Antitone (S.aux_sym_27 v).step := (S.aux_sym_27 v).anti
  have hfr : (range (S.aux_sym_27 v).step).Finite := by
    have : range (S.aux_sym_27 v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.aux_sym_4084]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.aux_sym_27 v).step a = ⊤ := fun a ha => by
    rw [aux_sym_5890.aux_sym_4084, aux_sym_6589.low a ha]; exact S.res.aux_sym_8649
  have high : ∀ a ≥ R + 1, (S.aux_sym_27 v).step a = ⊥ := fun a ha => by
    rw [aux_sym_5890.aux_sym_4084, aux_sym_6589.high a (by linarith)]; exact aux_sym_5890.aux_eq_lem_8812 S.res
  have aux_sym_7635 := integrable_le_lem hanti hfr low high (fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 T) (S.aux_sym_27 x))
    (by simp only [aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
  have aux_sym_4725 := integrable_le_lem hanti hfr low high (fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 T) (S.aux_sym_27 z))
    (by simp only [aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
  rw [aux_sym_876 (S.aux_sym_27 x), aux_sym_876 (S.aux_sym_27 z), aux_sym_6440.aux_eq_lem_15238 (S.aux_sym_27 v) (S.aux_sym_27 x),
    aux_sym_6440.aux_eq_lem_15238 (S.aux_sym_27 v) (S.aux_sym_27 z), aux_sym_6440.integral_le_of_integrable_lem_4 aux_sym_7635, aux_sym_6440.integral_le_of_integrable_lem_4 aux_sym_4725,
    ← integral_sub aux_sym_7635 aux_sym_4725]
  congr 1
  funext a
  simp only [aux_sym_5890.aux_sym_4084, aux_sym_6440.aux_eq_lem_4633, h_step_54988, h_step_51707, hxz]
  split_ifs <;> ring

theorem aux_sym_8705 {cp : FinsetStruct h.toExt} (S : AuxNs2966 h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : aux_sym_6440.AuxNs381 w R) (hxz : x.aux_sym_181 = z.aux_sym_181) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.aux_sym_344 (aux_sym_6440.aux_sym_294 (w.step a))) ≤ S.b z (S.aux_sym_344 (aux_sym_6440.aux_sym_294 (w.step a))) + c) :
    aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 w) ≤ aux_sym_6129 (S.aux_sym_27 z) (S.aux_sym_27 w) + 2 * R * c := by
  have h_step_53201 : aux_sym_127 (S.R.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact S.res.fld_2877
  have hmM : aux_sym_127 (h.W.M.Sub Unit) = 1 := S.aux_sym_195.aux_sym_1852
  have h_step_54988 : (S.aux_sym_27 x).aux_sym_181 = x.aux_sym_181 := (S.res.aux_eq_lem_3563 x).1
  have h_step_51707 : (S.aux_sym_27 z).aux_sym_181 = z.aux_sym_181 := (S.res.aux_eq_lem_3563 z).1
  have hχ : ∀ a, aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red (w.step a))) (S.aux_sym_27 x) -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red (w.step a))) (S.aux_sym_27 z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.aux_sym_8649, aux_sym_6440.aux_eq_lem_4633, aux_sym_6440.aux_eq_lem_4633, h_step_54988, h_step_51707, hxz, sub_self]; exact hc
    · rw [hb, aux_sym_5890.aux_eq_lem_8812, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, aux_eq_zero_lem_1076, sub_self]; exact hc
    have e1 := AuxNs2966.aux_eq_lem_8942 S.res x (w.step a)
    have e2 := AuxNs2966.aux_eq_lem_8942 S.res z (w.step a)
    change S.aux_sym_7739.aux_sym_195.b x (S.aux_sym_7739.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 (w.step a))) ≤
      S.aux_sym_7739.aux_sym_195.b z (S.aux_sym_7739.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 (w.step a))) + c at s
    rw [e1, e2, aux_sym_6440.aux_eq_lem_6867 h_step_53201, aux_sym_6440.aux_eq_lem_6867 h_step_53201] at s
    change aux_sym_6129 (S.aux_sym_27 x) _ - (S.aux_sym_27 x).aux_sym_181 * _ ≤ aux_sym_6129 (S.aux_sym_27 z) _ - (S.aux_sym_27 z).aux_sym_181 * _ + c at s
    rw [h_step_54988, h_step_51707, hxz, aux_sym_876 (S.aux_sym_27 x), aux_sym_876 (S.aux_sym_27 z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := aux_sym_2804 x + aux_sym_2804 z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := aux_sym_6881 x; have := aux_sym_6881 z; positivity
  set δ : ℝ := ε / K with h_step_52427
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.aux_decl_82 δ 0 hδ with h_step_46596
  have aux_sym_6589 : aux_sym_6440.AuxNs381 v (R + δ) := hw.aux_decl_82 hδ
  have hfin : (range v.step).Finite := hw.aux_lem_13000 hδ
  have aux_sym_5024 : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := integral_lem_21 S hxz aux_sym_6589 hfin
  have J := aux_sym_6440.AuxNs381.integral_le_lem_10 aux_sym_6589 (by positivity) hfin
    (fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red T)) (S.aux_sym_27 x) - aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red T)) (S.aux_sym_27 z))
    (by simp only [aux_sym_5890.aux_eq_lem_8812, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, sub_self])
    (by simp only [S.res.aux_sym_8649, aux_sym_6440.aux_eq_lem_4633, h_step_54988, h_step_51707, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := aux_sym_5024 a; rw [hb]; exact hχ b)
  have hd : dist (S.aux_sym_27 w) (S.aux_sym_27 v) ≤ δ := by
    refine (S.res.dist_le_lem_162 w v).trans ?_
    have := aux_sym_6440.AuxNs6457.dist_le_lem_299 hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := aux_sym_9833.dist_le_lem_5 (S.aux_sym_27 w) (S.aux_sym_27 v) (S.aux_sym_27 x)
  have aux_sym_1247 := aux_sym_9833.dist_le_lem_5 (S.aux_sym_27 v) (S.aux_sym_27 w) (S.aux_sym_27 z)
  rw [dist_comm] at aux_sym_1247
  rw [(S.res.aux_eq_lem_3563 x).2] at l1
  rw [(S.res.aux_eq_lem_3563 z).2] at aux_sym_1247
  rw [aux_sym_876 (S.aux_sym_27 x) (S.aux_sym_27 w), aux_sym_876 (S.aux_sym_27 z) (S.aux_sym_27 w)]
  rw [aux_sym_876 (S.aux_sym_27 x) (S.aux_sym_27 v), aux_sym_876 (S.aux_sym_27 z) (S.aux_sym_27 v)] at I
  have hx0 := aux_sym_6881 x
  have h_step_18726 := aux_sym_6881 z
  have m1 : dist (S.aux_sym_27 w) (S.aux_sym_27 v) * aux_sym_2804 x ≤ δ * aux_sym_2804 x := mul_le_mul_of_nonneg_right hd hx0
  have aux_sym_1112 : dist (S.aux_sym_27 w) (S.aux_sym_27 v) * aux_sym_2804 z ≤ δ * aux_sym_2804 z := mul_le_mul_of_nonneg_right hd h_step_18726
  have h_step_44582 : δ * K = ε := by rw [h_step_52427]; field_simp
  have : δ * aux_sym_2804 x + δ * aux_sym_2804 z + 2 * δ * c ≤ ε := by
    rw [← h_step_44582, hK]; nlinarith
  nlinarith [I, J]

end aux_sym_10207.AuxNs1824.AuxNs5048
