import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlaceEq22
import Proofs.NumberField.NumberFieldPlaceComplexEq2

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def auxDef_113 (χ : aux_sym_5508 K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (idealDef_102 h) : ℂ) else 0

noncomputable def placeComplexFinsetDef (χ : aux_sym_5508 K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (place_complex_ne_zero_lem χ).choose

theorem eq_of_complex_lem_465 (χ : aux_sym_5508 K M m →* ℂˣ) : auxDef_113 χ ⊤ = 1 := by
  unfold auxDef_113
  rw [dite_eq_left (ideal_ne_lem_2 m), aux_eq_lem_9076, map_one, Units.val_one]

theorem eq_of_ideal_complex_lem_5 (χ : aux_sym_5508 K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    auxDef_113 χ (I * J) = auxDef_113 χ I * auxDef_113 χ J := by
  unfold auxDef_113
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (ne_of_ideal_lem_3 hI aux_sym_5952), dite_eq_left hI, dite_eq_left aux_sym_5952, eq_of_ideal_lem_38 hI aux_sym_5952, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right aux_sym_5952, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply aux_sym_5952
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem norm_le_of_ideal_complex_lem [Finite (aux_sym_5508 K M m)] (χ : aux_sym_5508 K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖auxDef_113 χ I‖ ≤ 1 := by
  have := aux_lem_20153 K M m
  unfold auxDef_113
  split_ifs with h
  · exact (complex_norm_eq_lem_12 _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem iff_of_ideal_complex_lem (χ : aux_sym_5508 K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    auxDef_113 χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold auxDef_113
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem ideal_prod_eq_of_complex_lem (χ : aux_sym_5508 K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    auxDef_113 χ (Ideal.span {a}) = ∏ v ∈ placeComplexFinsetDef χ, complexDef_348 (embedding_of_isReal v.2 (a : K)) := by
  unfold auxDef_113 placeComplexFinsetDef
  rw [dite_eq_left (ideal_ne_lem_14 ha h1)]
  exact (place_complex_ne_zero_lem χ).choose_spec a ha h1

end aux_sym_28

end AuxNs3766

end AuxNs288
