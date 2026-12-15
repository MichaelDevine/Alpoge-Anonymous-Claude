import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.CoreArithmetic.SchemesCurvesNs936CoreArithmeticEq

namespace SchemesCurvesNs936

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem ideal_le_of_surj_lem_4 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (IsIdealAbsIdealExistsPred k (RingHom.ker f.toRingHom) J)
      ≤ idealIdealDef_28 k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, matrix_linear_iff_of_ideal_lem_22]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact schemes_curves_le_of_ideal_lem_54 k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (matrix_linear_iff_of_ideal_lem_12 k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := schemes_curves_mem_of_ideal_lem_52 k (Ideal.map f.toRingHom J)
      (surjDef_20 f hf D hD') hmem
    rw [core_arithmetic_eq_of_surj_lem] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem ideal_le_of_surj_lem (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (idealAbsDef_10 k (RingHom.ker f.toRingHom) r J)
      ≤ idealAbsDef_12 k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [matrix_linear_eq_of_ideal_lem_18, schemes_curves_eq_of_ideal_lem_148]
      exact (ideal_le_of_surj_lem_4 k f hf _).trans (ideal_mono_prop_lem k ih)

theorem ideal_le_of_surj_lem_2 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (IsIdealAbsIdealExistsPred k P J) ≤ idealIdealDef_28 k (Ideal.map f.toRingHom J) := by
  subst hP
  exact ideal_le_of_surj_lem_4 k f hf J

theorem ideal_le_of_surj_lem_6 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (idealAbsDef_10 k P r J)
      ≤ idealAbsDef_12 k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact ideal_le_of_surj_lem k f hf r J

end SchemesCurvesNs936
