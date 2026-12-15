import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_23156 : IsMatrixLinearEqPred2016 := by
  intro hK k F _ _ _ b m ξ ρ δ i hρ hδ con subsetLogPrice s hs core_arithmetic_eq_lem_15176
  have m1 : m ξ = 1 := by simpa using subsetLogPrice {1} fun _ => 1
  have h_step_hyp_62758 : ξ ≠ 0 := fun h => by simp [h] at m1
  let D : ℕ → F →ₗ[k] F := fun j => (δ : F →ₗ[k] F) ^ j
  have CoreArithmeticNs3580 : ∀ j f, D (j + 1) f = δ (D j f) := fun j f => by simp only [D, pow_succ']; rfl
  have Dc : ∀ j f, m (D j f) ≤ m f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact CoreArithmeticNs3580 j f ▸ (con _).trans ih
  have CombinatoricsGraphNs140 : ∀ j (l : ℤ), D j (ξ ^ l) = (l : k) ^ j • ξ ^ l := fun j l => by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [CoreArithmeticNs3580, ih, δ.map_smul, δ.leibniz_zpow, hδ, smul_eq_mul, zpow_sub_one₀ h_step_hyp_62758, inv_mul_cancel_right₀ h_step_hyp_62758,
        ← Int.cast_smul_eq_zsmul k, smul_smul, pow_succ]
  let lc := fun j : ℕ => Finsupp.linearCombination k fun x : ℤ × ℤ => (x.2 : k) ^ j • ξ ^ x.1
  have p1 : ∀ n : ℕ, ρ ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  obtain ⟨γ, g1, g2⟩ := matrix_linear_prop_lem_1414 (p := fun s => ∃ γ : ℤ × ℤ →₀ k,
      (∀ x, b (γ x) ≤ ρ ^ ((x.1 - x.2).natAbs + x.2.natAbs)) ∧ ∀ j, m (artinGaloisDef_1108 δ j s - lc j γ) ≤ ρ ^ i)
    (by
      rintro u ⟨α, a1, a2⟩ q ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
      have le : ∀ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) → m (α.sum fun j e => e • ξ ^ j) ≤ 1 := fun α h =>
        (subsetLogPrice _ _).trans_le (Finset.sup_le fun l _ => (h l).trans (p1 _))
      refine ⟨∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l), fun x => ?_, fun j => ?_⟩
      · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        refine b.map_sum_le fun a _ => b.map_sum_le fun l _ => ?_
        split_ifs with h
        · rw [← h, map_mul, pow_add, add_sub_cancel_right]
          exact mul_le_mul' (a1 a) (mvpoly_poly_eq_lem_1986 l)
        · simp
      · have e : lc j (∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l)) =
            (α.sum fun j e => e • ξ ^ j) * D j (β.sum fun j e => e • ξ ^ j) := by
          simp only [lc, map_sum, Finsupp.linearCombination_single, Finsupp.sum, map_smul, CombinatoricsGraphNs140, Finset.sum_mul_sum,
            zpow_add₀ h_step_hyp_62758, smul_smul, smul_mul_smul_comm, mul_assoc]
        have witt_subspace_eq_lem_336 : m q ≤ 1 := by simpa using m.map_add_le (polynomial_rings_eq_lem_4406.trans (p1 i)) (le β mvpoly_poly_eq_lem_1986)
        have h1 := mul_le_mul' a2 ((Dc j q).trans witt_subspace_eq_lem_336)
        have h2 := mul_le_mul' (le α a1) ((Dc j _).trans polynomial_rings_eq_lem_4406)
        rw [← map_mul] at h1 h2
        convert m.map_add_le (h1.trans (mul_one _).le) (h2.trans (one_mul _).le) using 2
        rw [e, map_sub, show artinGaloisDef_1108 δ j (u ⊗ₜ[k] q) = u * D j q from by simp [artinGaloisDef_1108, D]]
        ring)
    ⟨0, by simp, by simp⟩
    (by
      rintro s t ⟨γ, g1, g2⟩ ⟨γ', matrix_linear_exists_lem_712, h_eq_hyp_9582⟩
      refine ⟨γ + γ', fun x => b.map_add_le (g1 x) (matrix_linear_exists_lem_712 x), fun j => ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact m.map_add_le (g2 j) (h_eq_hyp_9582 j))
    (by
      rintro s ⟨γ, g1, g2⟩
      exact ⟨-γ, fun x => by simpa using g1 x, fun j => by
        rw [map_neg, map_neg, neg_sub_neg, m.map_sub_swap]; exact g2 j⟩)
    hs
  have e : ∀ j, m (lc j γ) = (γ.support.image Prod.fst).sup fun N =>
      b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l)) := fun j => by
    rw [← subsetLogPrice, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ Finset.subset_product _ (by simp),
      Finset.sum_product]
    simp only [Finset.sum_smul, smul_smul, mul_comm]
  have h1 : m (lc i γ) ≤ ρ ^ i := (e i).trans_le (Finset.sup_le fun N hN => hK k b ρ N i _ _ hρ (fun l => g1 (N, l))
    fun j hj => (Finset.le_sup (f := fun N => b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l))) hN).trans
      ((e j).ge.trans (by simpa [mvpoly_poly_submodule_eq_zero_lem.1 core_arithmetic_eq_lem_15176 j hj] using g2 j)))
  simpa using m.map_add_le (g2 i) h1

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
