import Proofs.WittSubspace.WittSubspaceNs46WittLt2
import Proofs.WittSubspace.WittSubspaceNs626Mono

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial ExplicitBounds.WittSubspaceNs46

def polynomial_rings_eq_lem_3634 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * polynomial_rings_eq_lem_3634 G c j

theorem mono_le_lem_98 (G c : ℕ) : Monotone (polynomial_rings_eq_lem_3634 G c) :=
  monotone_nat_of_le_succ fun j => by simp only [polynomial_rings_eq_lem_3634]; nlinarith

def IsWittTeichmullerDerivEqZeroPred2 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, WittSubspaceCharPNs p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    WittSubspaceCharPNs p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    WittSubspaceCharPNs p K n x c (WittVector.teichmuller p u) → WittSubspaceCharPNs p K n x c' θ

theorem submodule_coeff_abs_eq_lem_2 (G c n : ℕ) : IsWittTeichmullerDerivEqZeroPred2 G c n (polynomial_rings_eq_lem_3634 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg witt_subspace_prop_of_mvpoly_poly_lem_138 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ polynomial_rings_eq_lem_3634 G c j := by
    exact_mod_cast mono_le_lem_98 G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (polynomialRingsDef_204 θ j).coeff i = θ.coeff i := by simp [polynomialRingsDef_204, h]
  have IsSumExistsPred28 {i j : ℕ} (h : j ≤ i) : (polynomialRingsDef_204 θ j).coeff i = 0 := by
    simp [polynomialRingsDef_204, Nat.not_lt.2 h]
  have key (j : ℕ) : WittSubspaceCharPNs p K n x (polynomial_rings_eq_lem_3634 G c j) (polynomialRingsDef_204 θ (j + 1)) := by
    induction j with
    | zero =>
      have h : polynomialRingsDef_204 θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [polynomialRingsDef_204, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact submodule_le_lem_70 p K n x
          (by gcongr; exact_mod_cast mono_le_lem_98 G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have coreArithmeticDef_2274 := deriv_coeff_eq_of_witt_lem (j := j + 1) g θ (by omega)
        rw [witt_subspace_prop_of_mvpoly_poly_lem_138, WittVector.zero_coeff] at coreArithmeticDef_2274
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have h_coeff_hyp_60 : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (polynomialRingsDef_204 θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * coreArithmeticDef_2274.symm - θ.coeff (j + 1) * hD
        have h_nat_deg_hyp_74 := witt_subspace_eq_of_witt_abs_lem (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at h_nat_deg_hyp_74
        have matrix_linear_eq_of_mvpoly_poly_lem_12 := WittSubspaceCharPNs.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [h_coeff_hyp_60]
        refine Submodule.neg_mem _ (submodule_le_lem_70 p K n x ?_ (witt_subspace_mem_lem_228 h_nat_deg_hyp_74 matrix_linear_eq_of_mvpoly_poly_lem_12))
        calc _ = ((c + (G + 1) * polynomial_rings_eq_lem_3634 G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [polynomial_rings_eq_lem_3634]; omega
      · rw [IsSumExistsPred28 (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem witt_subspace_eq_lem_2044 : IsWittTeichmullerDerivExistsPred6 :=
  fun G c n => ⟨polynomial_rings_eq_lem_3634 G c n, submodule_coeff_abs_eq_lem_2 G c n⟩

end ExplicitBounds.WittSubspaceNs626
