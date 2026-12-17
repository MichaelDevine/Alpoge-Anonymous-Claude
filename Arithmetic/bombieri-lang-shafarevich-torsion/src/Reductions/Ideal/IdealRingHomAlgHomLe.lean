import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Derivation.DerivationLinearMapIdealEq

namespace AuxNs6572

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem ideal_ring_hom_le_of_alg_hom_lem_3 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (idealDef_18 k (RingHom.ker f.toRingHom) J)
      ≤ idealDef_67 k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, iff_of_ideal_lem_33]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact le_of_ideal_lem_43 k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (iff_of_derivation_ideal_lem k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := mem_of_derivation_ideal_lem_9 k (Ideal.map f.toRingHom J)
      (derivationRingHomAlgHomDef_13 f hf D hD') hmem
    rw [eq_of_derivation_ring_hom_lem_7] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem ideal_ring_hom_le_of_alg_hom_lem_2 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (idealDef_24 k (RingHom.ker f.toRingHom) r J)
      ≤ idealDef_43 k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_29]
      exact (ideal_ring_hom_le_of_alg_hom_lem_3 k f hf _).trans (aux_mono_lem_67 k ih)

theorem ideal_le_of_ring_hom_alg_hom_lem (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (idealDef_18 k P J) ≤ idealDef_67 k (Ideal.map f.toRingHom J) := by
  subst hP
  exact ideal_ring_hom_le_of_alg_hom_lem_3 k f hf J

theorem ideal_le_of_ring_hom_alg_hom_lem_2 (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (idealDef_24 k P r J)
      ≤ idealDef_43 k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact ideal_ring_hom_le_of_alg_hom_lem_2 k f hf r J

end AuxNs6572
