import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionArtinGaloisIdeal
import Proofs.WittSubspace.DeductionCombinatoricsGraphExists

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def zmodDef_4 (χ : IdealCoprimeStruct K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (cardIdealCoprimeDef h) : ℂ) else 0

noncomputable def infPlaceDef_2 (χ : IdealCoprimeStruct K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (inf_place_ne_zero_lem χ).choose

theorem ideal_eq_lem_216 (χ : IdealCoprimeStruct K M m →* ℂˣ) : zmodDef_4 χ ⊤ = 1 := by
  unfold zmodDef_4
  rw [dite_eq_left (ideal_coprime_ne_zero_lem m), ideal_coprime_exists_lem, map_one, Units.val_one]

theorem artin_galois_eq_of_ideal_lem_66 (χ : IdealCoprimeStruct K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    zmodDef_4 χ (I * J) = zmodDef_4 χ I * zmodDef_4 χ J := by
  unfold zmodDef_4
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (coprime_ne_of_ideal_lem hI matrix_eq_zero_lem_168), dite_eq_left hI, dite_eq_left matrix_eq_zero_lem_168, artin_galois_prop_of_ideal_coprime_lem hI matrix_eq_zero_lem_168, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right matrix_eq_zero_lem_168, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply matrix_eq_zero_lem_168
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem norm_le_of_ideal_lem_2 [Finite (IdealCoprimeStruct K M m)] (χ : IdealCoprimeStruct K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖zmodDef_4 χ I‖ ≤ 1 := by
  have := artin_galois_eq_lem_6314 K M m
  unfold zmodDef_4
  split_ifs with h
  · exact (norm_eq_lem_88 _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem coprime_iff_of_ideal_lem (χ : IdealCoprimeStruct K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    zmodDef_4 χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold zmodDef_4
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem ideal_prod_mem_lem_16 (χ : IdealCoprimeStruct K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    zmodDef_4 χ (Ideal.span {a}) = ∏ v ∈ infPlaceDef_2 χ, IsZetaLseriesLtPred (embedding_of_isReal v.2 (a : K)) := by
  unfold zmodDef_4 infPlaceDef_2
  rw [dite_eq_left (ideal_coprime_ne_lem_10 ha h1)]
  exact (inf_place_ne_zero_lem χ).choose_spec a ha h1

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
