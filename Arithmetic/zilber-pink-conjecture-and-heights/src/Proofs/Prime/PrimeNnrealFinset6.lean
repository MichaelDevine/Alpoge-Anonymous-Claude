module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasurePolyPrimeLt
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureIntegralFilterLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

theorem of_prime_nnreal_lem_5 {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : AuxStruct53 K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : aux_sym_1797 → Γ₁} {R : aux_sym_1797 → Γ} {Z₀ : aux_sym_1797 → Θ} (hT : Loc T) (hR : AuxNs2909 R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, aux_sym_34 Z₀ (z v)) (h_step_37116 : auxDef_10189 T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p (insert w N) (Function.update z w (t • aux_sym_9505 W T ⊞₂ t • aux_sym_9505 W R)) s) ^ 2 =
      aux_sym_2804 (aux_sym_10283 p (insert w N) (Function.update z w (t • aux_sym_9505 W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, h_step_49886, h_step_43842⟩ := AuxNs2909.aux_lem_17258 hR hi.symm
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top W) (B.aux_sym_191 W) := by
    show B.top W ⊞₂ B.aux_sym_191 W = 0
    rw [aux_sym_7494]
    exact AuxNs2796.aux_eq_zero_lem_9 B
  have hnN : AuxNs3846 (B.top W) ∧ B.aux_sym_7508 (B.top W) := ⟨(aux_sym_788.aux_sym_3123 (W := W) B).1, (aux_sym_788.aux_lem_7423 (W := W) B).1⟩
  have h_step_49969 : AuxNs3846 (B.aux_sym_191 W) ∧ B.aux_sym_7508 (B.aux_sym_191 W) := ⟨(aux_sym_788.aux_sym_3123 (W := W) B).2, (aux_sym_788.aux_lem_7423 (W := W) B).2⟩
  have hnR : B.top W = aux_sym_9505 W R := h_step_49886.top
  have hoff : ∀ y : W.M.F, aux_sym_34 Z₀ y →
      aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y ∧ aux_sym_6129 (B.top W) y = 0 ∧ aux_sym_6129 (B.aux_sym_191 W) y = 0 :=
    fun y hy => aux_eq_zero_lem_1848 h_step_19063 hnN h_step_49969 (aux_sym_34.aux_sym_90 hy h_step_43842)
  have h_step_2437 : aux_sym_34 Z₀ (t • aux_sym_9505 W T) := (aux_lem_5172 Z₀).1.smul t _ ((aux_sym_9660 (W := W) hT).mono h_step_37116)
  have h_step_33083 : ∀ v ∈ insert w N, aux_sym_34 Z₀ (Function.update z w (t • aux_sym_9505 W T) v) := by
    intro v aux_sym_6589
    rcases eq_or_ne v w with rfl | h
    · simpa using h_step_2437
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 aux_sym_6589).resolve_left h)
  have hk : ∀ v ∈ insert w N, aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) (Function.update z w (t • aux_sym_9505 W T) v) :=
    fun v aux_sym_6589 => (hoff _ (h_step_33083 v aux_sym_6589)).1
  have h_step_1592 := sum_eq_of_nnreal_lem_13 (p := p) (N := insert w N) (z := Function.update z w (t • aux_sym_9505 W T)) (s := s) h_step_19063 hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v aux_sym_6589 => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ aux_sym_6589) hw))]
    simp
  have h_step_54194 : aux_sym_10283 p (insert w N) (Function.update z w (t • aux_sym_9505 W T ⊞₂ t • aux_sym_9505 W R)) s =
      aux_sym_10283 p (insert w N) (fun v => Function.update z w (t • aux_sym_9505 W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply aux_eq_lem_12947
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : aux_sym_6129 (aux_sym_10283 p (insert w N) (Function.update z w (t • aux_sym_9505 W T)) s) (B.top W) = 0 := by
    have hK := aux_lem_9654 (p := p) (N := insert w N) (z := Function.update z w (t • aux_sym_9505 W T)) (s := s) h_step_19063 hk
    have h1 := (h_step_19063.aux_sym_6701 _).1 hK
    have hpos := sum_le_lem_121 (p := p) (N := insert w N) (z := Function.update z w (t • aux_sym_9505 W T)) (s := s) (B.top W)
    have h_step_47541 := sum_le_lem_121 (p := p) (N := insert w N) (z := Function.update z w (t • aux_sym_9505 W T)) (s := s) (B.aux_sym_191 W)
    have e1 : ∑ v ∈ insert w N, aux_sym_6129 (Function.update z w (t • aux_sym_9505 W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v aux_sym_6589 => by rw [aux_sym_876]; exact (hoff _ (h_step_33083 v aux_sym_6589)).2.1
    have e2 : ∑ v ∈ insert w N, aux_sym_6129 (Function.update z w (t • aux_sym_9505 W T) v) (B.aux_sym_191 W) = 0 :=
      Finset.sum_eq_zero fun v aux_sym_6589 => by rw [aux_sym_876]; exact (hoff _ (h_step_33083 v aux_sym_6589)).2.2
    linarith
  rw [h_step_54194, h_step_1592, hsum, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, hip, mul_pow, hnR, aux_eq_lem_12804 hR.1]
  ring

end aux_sym_9833
