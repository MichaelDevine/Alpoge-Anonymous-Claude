module
public import Proofs.CombinatoricsGraph.PlaquetteModelsAbsLe718

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CoreArithmeticNs628

def sumDef_28 {T : ℕ} {Q : Type} [Fintype Q] (S : BitHypercube T × Q → F) (g : BitHypercube T) : ℕ := wt fun q => S (g, q)

lemma sum_exists_lem_166 {T : ℕ} {Q : Type} [Fintype Q] (S : BitHypercube T × Q → F) : ∑ g, sumDef_28 S g = wt S := by
  simp only [sumDef_28, wt, Finset.card_filter]
  exact (Fintype.sum_prod_type (f := fun p : BitHypercube T × Q => if S p = 1 then (1 : ℕ) else 0)).symm

lemma sum_exists_lem_32 (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : BitHypercube T₁ → BitHypercube T) (ι₂ : BitHypercube T₂ → BitHypercube T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : BitHypercube T → ℕ) (g : BitHypercube T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  have hT : T / 2 + (T - T / 2) = T := by omega
  let σ : Fin (T / 2) ⊕ Fin (T - T / 2) ≃ Fin T := finSumFinEquiv.trans (finCongr hT)
  let Φ : BitHypercube (T - T / 2) × BitHypercube (T / 2) ≃ BitHypercube T := (Equiv.prodComm _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (σ.arrowCongr (Equiv.refl _)))
  refine ⟨T / 2, T - T / 2, fun d i => Sum.elim d (0 : Fin (T - T / 2) → ZMod 2) (σ.symm i),
    fun e i => Sum.elim (0 : Fin (T / 2) → ZMod 2) e (σ.symm i),
    by omega, by omega, hT, fun n g => ?_⟩
  calc _ 
      = ∑ p, n (g - Φ p) := by
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_congr _ _ fun e => Fintype.sum_congr _ _ fun d => congrArg n ?_
        ext i
        rcases h : σ.symm i with j | j <;> simp [Φ, h]
    _ = ∑ x, n (g - x) := Φ.sum_comp fun x => n (g - x)
    _ = ∑ g, n g := (Equiv.subLeft g).sum_comp n

variable [Val]

theorem log_exp_le_of_norm_lem_12 : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : BitHypercube t → BitHypercube T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (BitHypercube T × Q → F) → Prop) (ν : (BitHypercube T × Q → F) → BitHypercube T × Q → BitHypercube T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      CoreArithmeticNs1294 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * sumDef_28 (IsSumEqZeroPred6 S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, sumDef_28 S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, hc, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs2798
  refine ⟨c, hc, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have hD : card (BitHypercube t) = 2 ^ t := by simp [TensorSpectrum.BitHypercube]
  obtain ⟨P, _, ν, col, hP, h_exists_hyp_124, hcol⟩ := mvpoly_poly_submodule_exists_lem_6 Q Kv (BitHypercube t) j a k hQ hk (by rw [hD]; exact ht)
  have hC := h_exists_hyp_124.shift (T := T) fun p => ι (col p)
  refine ⟨P, inferInstance, fun _ => ∀ _ : BitHypercube T, True, shift ν fun p => ι (col p), hP, fun S g => trivial, hC,
    fun S g => ?_⟩
  have hw := abs_sum_le_lem_122 col ι (hC.1 S fun _ => trivial) g
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [Finset.mul_sum]
  calc _ ≤ ∑ d : BitHypercube t, c * (j + 1) * (2 * sumDef_28 S (g - ι d) + a) :=
        Finset.sum_le_sum fun d _ => by rw [← hD]; exact hcol _ d
    _ = c * (j + 1) * (2 * ∑ d, sumDef_28 S (g - ι d) + 2 ^ t * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hD,
          smul_eq_mul]

omit [Val] in
lemma core_arithmetic_le_of_sum_lem_56 {T T₁ T₂ b a a' w : ℕ} {ι₁ : BitHypercube T₁ → BitHypercube T} {ι₂ : BitHypercube T₂ → BitHypercube T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : BitHypercube T → ℕ} (g : BitHypercube T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have hcard : Fintype.card (BitHypercube T₂) = 2 ^ T₂ := by simp [TensorSpectrum.BitHypercube]
  have hP : (2 : ℕ) ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have hsum : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (2 * w + 2 ^ T * a) := by
    rw [Finset.mul_sum]
    calc ∑ e, 2 ^ T₁ * n₁ (g - ι₂ e) ≤ ∑ e, b * (2 * ∑ d, n₀ (g - ι₂ e - ι₁ d) + 2 ^ T₁ * a) :=
          Finset.sum_le_sum fun e _ => h₁ _
      _ = b * (2 * w + 2 ^ T * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
          hcard, smul_eq_mul, hP]
        ring
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ T)
  calc 2 ^ T * n₂ g ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := by
        rw [hP, mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ = 2 * b * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + b * b * a * 2 ^ T := by rw [hP]; ring
    _ ≤ 2 * b * (b * (2 * w + 2 ^ T * a)) + b * b * a * 2 ^ T := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
    _ ≤ 2 * b * (b * (2 * (2 * a' * 2 ^ T) + 2 ^ T * a')) + b * b * a' * 2 ^ T := by gcongr
    _ = 2 ^ T * (11 * b ^ 2 * a') := by ring

end CoreArithmeticNs628
end
end PlacedTensorLiouville.PlaquetteModels
