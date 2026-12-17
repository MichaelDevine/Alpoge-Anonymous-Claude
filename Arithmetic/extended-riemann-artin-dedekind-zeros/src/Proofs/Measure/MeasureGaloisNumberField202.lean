module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Integration.IntegralZmodPrime2
import Proofs.Measure.MeasureZmodNnreal21
import Proofs.ZMod.ZmodPrimeNnreal30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs9
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L)

def algHomZmodDef_4 {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem finset_of_alg_hom_zmod_lem_3 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, AuxNs5949 n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → aux_sym_1797 → 𝓞 L}
    (hE : w.algHomZmodDef_5 P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (A i) (algHomZmodDef_4 σ E i)) =
      aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : AuxNs2909 fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [AuxNs1686.aux_decl_194, dif_neg h7]
  change w.aux_sym_345.aux_decl_413 P n A (algHomZmodDef_4 σ E) = w.aux_sym_345.aux_decl_413 P n A E
  rw [AuxNs1686.eq_of_zmod_nnreal_lem_18 _ P h7, AuxNs1686.eq_of_zmod_nnreal_lem_18 _ P h7]
  congr 1
  have aux_sym_8036 : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = zmodDef_11 (H T) (0, a) (1, a) σ := by
    intro T a h_step_22780
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, zmodDef_11, h_step_22780]
      · simp [H, zmodDef_11, Function.update_apply, h]
    · simp [H, zmodDef_11, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (AuxNs2909 fun o i => H T i o) ∧
      Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A (fun o i => H T i o) = Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T h_step_22780 ih =>
      rw [step T a h_step_22780]
      refine ⟨aux_sym_9833.AuxNs4172.aux_lem_15142 ih.1 (aux_sym_8036 a) σ, ?_⟩
      rw [← ih.2]
      have h_step_28198 : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have h_step_45126 := Cone.zmod_lem_109 (w.aux_sym_345.sys P h7) hA (aux_sym_8036 a) (0 : Fin 2) h_step_28198 1 σ ih.1
      rw [← h_step_45126]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [zmodDef_11]
      · simp [zmodDef_11, Function.update_apply, hi]
  have aux_sym_3246 : algHomZmodDef_4 σ E = H Finset.univ := by funext i o; simp [H, algHomZmodDef_4]
  rw [aux_sym_3246]
  exact (key Finset.univ).2

end aux_sym_10207.AuxNs205.MeasureGaloisNs9
