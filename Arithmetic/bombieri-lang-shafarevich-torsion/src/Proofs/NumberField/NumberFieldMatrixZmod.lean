import Proofs.NumberField.NumberFieldRingHomZmod

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5047

theorem aux_lem_16317 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem zmod_injective_lem_13 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine aux_lem_16317 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end AuxNs5047

open AuxNs5047 in
theorem aux_lem_31022 : AuxNs5047 := by
  intro A k R H N z C π hP
  have aux_sym_8036 : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    aux_lem_16317 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => aux_sym_9362 _ (C.E.aux_sym_9587 v), fun v => ?_, fun v w hvw e => aux_sym_8036 hvw ?_,
    fun v => A.auxDef_6224 π (C.E.z v), C.E.R, fun v => A.aux_lem_9393 π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    zmod_injective_lem_13 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (aux_sym_7243 π.1) (π.1 : ℕ)]
    simp only [aux_sym_9362, Matrix.map_apply, C.aux_sym_9587, AuxNs2799.aux_sym_118] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
