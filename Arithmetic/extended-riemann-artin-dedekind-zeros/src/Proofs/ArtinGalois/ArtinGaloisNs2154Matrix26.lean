module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2154

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixDef_26 (v : Fin 3) : Matrix (Fin 2) (Fin 2) (𝓞 L) :=
  !![((1 : ℤ) : 𝓞 L), ((-((v.val + 1 : ℕ) : ℤ) : ℤ) : 𝓞 L); ((0 : ℤ) : 𝓞 L), ((1 : ℤ) : 𝓞 L)]

theorem det_inj_ne_zero_lem_2 (v : Fin 3) : (matrixDef_26 (L := L) v).det = 1 := by
  simp [matrixDef_26, Matrix.det_fin_two_of]

theorem artin_galois_eq_lem_124 {m m' : ℤ} (hmm : ((m : 𝓞 L)) = ((m' : 𝓞 L))) : m = m' := by
  have h2 := congrArg (fun x : 𝓞 L => (x : L)) hmm
  simp only [map_intCast] at h2
  exact_mod_cast h2

theorem artin_galois_eq_lem_7338 : Pairwise fun v v' : Fin 3 =>
    matrixDef_26 (L := L) v 0 0 * matrixDef_26 v' 0 1 - matrixDef_26 v 0 1 * matrixDef_26 v' 0 0 ≠ 0 := by
  intro v v' hvv' heq
  apply hvv'
  have h1 : (((v.val : ℤ) - v'.val : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by
    simp only [matrixDef_26] at heq
    simp at heq
    push_cast
    linear_combination heq
  have h2 := artin_galois_eq_lem_124 h1
  exact Fin.ext (by omega)

theorem abs_le_lem_1290 (v : Fin 3) (i j : Fin 2) : ∃ m : ℤ, |m| ≤ 3 ∧ matrixDef_26 (L := L) v i j = (m : 𝓞 L) := by
  have core_arithmetic_eq_lem_15176 := v.isLt
  fin_cases i <;> fin_cases j
  · exact ⟨1, by norm_num, by simp [matrixDef_26]⟩
  · exact ⟨-((v.val + 1 : ℕ) : ℤ), abs_le.2 ⟨by omega, by omega⟩, by simp [matrixDef_26]⟩
  · exact ⟨0, by norm_num, by simp [matrixDef_26]⟩
  · exact ⟨1, by norm_num, by simp [matrixDef_26]⟩

theorem artin_galois_prop_lem_2200 (v : Fin 3) (i j : Fin 2) :
    NumberField.house (((matrixDef_26 (L := L) v i j : 𝓞 L)) : L) ≤ ((3 : ℕ) : ℝ) := by
  obtain ⟨m, hm, he⟩ := abs_le_lem_1290 (L := L) v i j
  have e1 : (((m : 𝓞 L)) : L) = (m : L) := by simp
  rw [he, e1, NumberField.house_intCast]
  have h3 : ((|m| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hm
  push_cast at h3 ⊢
  linarith

theorem artin_galois_ne_zero_lem_286 {x : 𝓞 L} (hx : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → x ≠ (v : 𝓞 L)) (v : Fin 3) :
    matrixDef_26 v 0 0 * x + matrixDef_26 v 0 1 ≠ 0 := by
  intro heq
  have core_arithmetic_eq_lem_15176 := v.isLt
  apply hx ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega)
  simp only [matrixDef_26] at heq
  simp at heq
  push_cast at heq ⊢
  linear_combination heq

theorem artin_galois_le_lem_1824 (ϖ : 𝓞 L) :
    ∃ CoreArithmeticNs1650 : ℕ, ∀ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L) ≤ CoreArithmeticNs1650 := by
  refine ⟨⌈∑ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L)⌉₊, fun τ => ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  exact Finset.single_le_sum (f := fun τ : L ≃ₐ[ℚ] L => NumberField.house (((τ • ϖ : 𝓞 L)) : L))
    (fun τ _ => NumberField.house_nonneg _) (Finset.mem_univ τ)

theorem inj_eq_lem_146 {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 3 < p) :
    Function.Injective fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : K) : OnePoint K) := by
  intro v v' h_eq_hyp_9068
  have h1 : (((v.val + 1 : ℕ) : ℤ) : K) = (((v'.val + 1 : ℕ) : ℤ) : K) :=
    OnePoint.coe_injective h_eq_hyp_9068
  simp only [Int.cast_natCast] at h1
  have h2 := (CharP.natCast_eq_natCast K p).1 h1
  have core_arithmetic_eq_lem_15176 := v.isLt
  have hv' := v'.isLt
  have h3 : v.val + 1 = v'.val + 1 := by
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext (by omega)

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2154
