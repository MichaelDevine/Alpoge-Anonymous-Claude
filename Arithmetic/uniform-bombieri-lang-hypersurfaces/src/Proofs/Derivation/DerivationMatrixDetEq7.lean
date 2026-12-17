module
public import Proofs.LocalRing.LocalRingRingHomAlgHomMem
public import Proofs.Derivation.DerivationFinsetSumEq
public import Proofs.Matrix.MatrixDetFinset13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351
open aux_sym_4157

private theorem matrix_det_eq_lem_41 (P : Pair) (u : Fin P.n → P.K) :
    P.aux_sym_10671 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.aux_sym_1508 j (u i)).det := by
  rw [Pair.aux_sym_10671, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem matrix_det_eq_lem_111 (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.aux_sym_1508 j (u i) = P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)) :
    P.aux_sym_10671 u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)).det := by
  rw [matrix_det_eq_lem_41]
  simp only [hdu]

theorem ne_zero_of_matrix_det_lem_13 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.aux_sym_1508 j (u i) = P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)) : P.aux_sym_10671 u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [matrix_det_eq_lem_111 P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem mem_of_matrix_det_lem_15 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (h_step_36334 : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.aux_sym_1508 j (u i) = P.aux_sym_1508 j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.aux_sym_7565 b, O.valuation s = 1 ∧ s * w i ∈ P.aux_sym_7565 b) :
    P.aux_sym_10671 w / P.aux_sym_10671 u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => aux_mem_lem_2145 P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, h_step_12413⟩ := hws i
    exact derivation_sum_eq_lem_9 O (fun l => P.x l / P.x b) hA hs hs₁ h_step_12413 (hw i)
  choose C aux_sym_8237 hC using hc
  have h_step_54908 : P.aux_sym_10671 w = (Matrix.of fun i j => ∑ l, C i l * P.aux_sym_1508 j (P.x l / P.x b)).det := by
    rw [Pair.aux_sym_10671]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.aux_sym_1508 j)
  have hmem :=
    matrix_det_mem_lem_4 O (fun l j => P.aux_sym_1508 j (P.x l / P.x b)) σ₀ h_step_36334 h₀ C aux_sym_8237
  have aux_sym_8200 : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_step_54908, matrix_det_eq_lem_111 P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem aux_sym_8200 hmem

end aux_sym_5167.AuxNs890.AuxNs5351
