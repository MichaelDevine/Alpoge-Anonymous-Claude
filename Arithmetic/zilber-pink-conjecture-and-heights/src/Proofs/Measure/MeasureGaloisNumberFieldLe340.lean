module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs130
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7918 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 x R) : x ≤ aux_sym_6440.const R := by
  intro a
  rw [aux_sym_6440.aux_sym_7735]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem aux_le_lem_9698 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 x R) : aux_sym_6440.const (-R) ≤ x := by
  intro a
  rw [aux_sym_6440.aux_sym_7735]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem log_le_lem_779 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (h_step_12408 : 0 ≤ R) (h_step_50001 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_step_17282 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans h_step_12408 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem aux_eq_lem_10165 (w : AuxNs1686 L) : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans w.W.mass

theorem aux_eq_lem_14301 (w : AuxNs1686 L) (q : aux_sym_360 L) : aux_sym_4249.aux_sym_127 ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  aux_sym_3844.aux_sym_10508.trans (w.A.res q.1.P).mass

theorem dist_lem_5 (w : AuxNs1686 L) (q : aux_sym_360 L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.auxDef_6224 q y) (w.auxDef_6224 q z) ^ 2 +
      2 * (aux_sym_6129 (w.auxDef_6224 q y).aux_sym_2728 (w.auxDef_6224 q z).aux_sym_2728 - aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728) := by
  obtain ⟨m1, n1⟩ := AuxStruct6.aux_eq_lem_3563 (h := w.toAuxStruct6) q y
  obtain ⟨aux_sym_1112, aux_sym_6544⟩ := AuxStruct6.aux_eq_lem_3563 (h := w.toAuxStruct6) q z
  rw [aux_sym_6440.aux_eq_lem_6867 (aux_eq_lem_14301 w q), aux_sym_6440.aux_eq_lem_6867 (aux_eq_lem_10165 w), m1, aux_sym_1112]
  unfold aux_sym_6129
  rw [n1, aux_sym_6544]
  ring

theorem dist_le_lem_271 (w : AuxNs1686 L) (p : aux_sym_360 L) {y z : w.W.M.F} (hy : w.AuxNs1526 y) (hz : w.AuxNs1526 z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.auxDef_958 p y z R ∧
      dist (w.auxDef_6224 p (y ⊞₂ z)) (w.auxDef_6224 p y ⊞₂ w.auxDef_6224 p z) ^ 2 ≤ 8 * R * w.auxDef_958 p y z R ∧
        dist y z ^ 2 ≤ dist (w.auxDef_6224 p y) (w.auxDef_6224 p z) ^ 2 + 8 * R * w.auxDef_958 p y z R := by
  have e := AuxStruct6.aux_eq_lem_10998 (h := w.toAuxStruct6) (p := p) hy hz hR
  have i := AuxStruct6.aux_le_lem_10045 (h := w.toAuxStruct6) p y z
  have d := dist_lem_5 w p y z
  have s := sq_nonneg (dist (w.auxDef_6224 p (y ⊞₂ z)) (w.auxDef_6224 p y ⊞₂ w.auxDef_6224 p z))
  have h_step_21241 : 0 ≤ 8 * R * w.auxDef_958 p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h_step_21241, by linarith, by linarith⟩

def aux_sym_1249 (w : AuxNs1686 L) : w.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun q => (w.aux_sym_195 q).aux_eq_zero_lem_1065⟩

theorem aux_eq_lem_942 (w : AuxNs1686 L) (x : w.W.M.F) : w.aux_sym_7532 (aux_sym_1249 w) x = w.aux_decl_136 x := by
  simp [AuxStruct6.aux_sym_7532, aux_sym_1249]

theorem aux_lem_8872 (w : AuxNs1686 L) {y : w.W.M.F} (hy : w.AuxNs1526 y) (c : ℝ) : w.AuxNs1526 (y.aux_sym_366 c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [aux_sym_6440.aux_sym_3903]⟩
  · simp only [aux_sym_6440.aux_sym_3903]
    exact hy.2 (a - c)

theorem aux_sym_4429 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) :
    w.aux_sym_27 P y = w.auxDef_6224 (w.auxDef_7721 P hP) y := by
  unfold AuxNs1686.aux_sym_27 AuxNs1686.auxDef_7721
  rw [dif_pos hP]

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs130
