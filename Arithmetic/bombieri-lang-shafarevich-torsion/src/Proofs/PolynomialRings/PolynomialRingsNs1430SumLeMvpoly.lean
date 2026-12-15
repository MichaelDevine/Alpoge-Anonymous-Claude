module
public import Proofs.PolynomialRings.PolynomialRingsNs1430ProdEq458

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1430

open MvPolynomial

theorem sum_le_of_mvpoly_poly_lem_2 {g n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
    (hsep : ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n → ∃ c, h c P ≠ 0)
    (ν : Fin g →₀ ℕ) :
    ∃ β : κ → ℂ, ∀ ν' : Fin g →₀ ℕ, (ν'.sum fun _ e => e) ≤ n →
      ∑ c, β c * h c (monomial ν' 1) = if ν' = ν then 1 else 0 := by
  classical
  let V := restrictTotalDegree (Fin g) ℂ n
  let Φ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun c => (h c).comp V.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨c, hc⟩ := hsep P.val (fun h0 => coeff_ne_zero_of_val_lem (Subtype.ext h0)) ((mem_restrictTotalDegree _ _ _).mp P.prop)
    exact hc (congrFun hP c)
  obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective hΦ ((lcoeff ℂ ν).comp V.subtype)
  refine ⟨fun c => f fun j => if c = j then 1 else 0, fun ν' hν' => ?_⟩
  have hm : monomial ν' (1 : ℂ) ∈ V := by
    rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
    exact hν'
  have h1 := LinearMap.congr_fun hf ⟨_, hm⟩
  rw [LinearMap.dualMap_apply] at h1
  have h2 : (∑ c, (f fun j => if c = j then 1 else 0) * h c (monomial ν' 1)) = f (Φ ⟨_, hm⟩) := by
    rw [LinearMap.pi_apply_eq_sum_univ f (Φ ⟨_, hm⟩)]
    exact Finset.sum_congr rfl fun c _ => by simp [Φ, mul_comm]
  rw [h2, h1]
  simp [coeff_monomial]

theorem polynomial_rings_eq_lem_7246 : IsMvpolyPolyTotDegExistsPred48 := by
  intro g s n κ _ _ h hsep Q hQ h_step_hyp_19510
  classical
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  choose β hβ using sum_le_of_mvpoly_poly_lem_2 h hsep
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp hQ
  have h_eq_hyp_4536 : ∀ μ' ∈ Q.support, ∀ b, ((mvpolyPolyDef_208 μ' b).sum fun _ e => e) ≤ n := by
    intro μ' hμ' b
    refine le_trans ?_ ((le_totalDegree hμ').trans h_step_hyp_19510)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [mvpolyPolyDef_208, Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.single_le_sum (f := fun b' => ∑ j, μ' (b', j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have hT : ∀ c, mvpolyPolyMvpolyDef_256 h c Q =
      ∑ μ' ∈ Q.support, Q.coeff μ' * ∏ b, h (c b) (monomial (mvpolyPolyDef_208 μ' b) 1) := by
    intro c
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ' _ => prod_eq_lem_458 h c μ' _
  have h_abs_hyp_36 : ∀ μ' ∈ Q.support, ∑ c : Fin s → κ, (∏ b, β (mvpolyPolyDef_208 μ b) (c b)) *
      (Q.coeff μ' * ∏ b, h (c b) (monomial (mvpolyPolyDef_208 μ' b) 1)) =
        Q.coeff μ' * ∏ b, (if mvpolyPolyDef_208 μ' b = mvpolyPolyDef_208 μ b then 1 else 0) := by
    intro μ' hμ'
    have e : ∀ c : Fin s → κ, (∏ b, β (mvpolyPolyDef_208 μ b) (c b)) *
        (Q.coeff μ' * ∏ b, h (c b) (monomial (mvpolyPolyDef_208 μ' b) 1)) =
          Q.coeff μ' * ∏ b, (β (mvpolyPolyDef_208 μ b) (c b) * h (c b) (monomial (mvpolyPolyDef_208 μ' b) 1)) :=
      fun c => by rw [Finset.prod_mul_distrib]; ring
    simp_rw [e]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun b c' => β (mvpolyPolyDef_208 μ b) c' *
      h c' (monomial (mvpolyPolyDef_208 μ' b) 1))]
    congr 1
    exact Finset.prod_congr rfl fun b _ => hβ _ _ (h_eq_hyp_4536 μ' hμ' b)
  have hb : ∀ μ', (∏ b, if mvpolyPolyDef_208 μ' b = mvpolyPolyDef_208 μ b then (1 : ℂ) else 0) =
      if μ' = μ then 1 else 0 := by
    intro μ'
    by_cases hμ' : μ' = μ
    · subst hμ'
      simp
    · rw [ite_eq_right hμ']
      have : ∃ b, mvpolyPolyDef_208 μ' b ≠ mvpolyPolyDef_208 μ b := by
        by_contra coeff_ne_zero_of_val_lem
        push Not at coeff_ne_zero_of_val_lem
        apply hμ'
        ext ⟨b, j⟩
        have := DFunLike.congr_fun (coeff_ne_zero_of_val_lem b) j
        simpa [mvpolyPolyDef_208] using this
      obtain ⟨b, hb'⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb')
  have hS : ∑ c : Fin s → κ, (∏ b, β (mvpolyPolyDef_208 μ b) (c b)) * mvpolyPolyMvpolyDef_256 h c Q = Q.coeff μ := by
    simp_rw [hT, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl h_abs_hyp_36]
    simp_rw [hb, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mem_support_iff.mpr hμ]
  apply hμ
  rw [← hS]
  exact Finset.sum_eq_zero fun c _ => by rw [core_arithmetic_eq_lem_7230 c, mul_zero]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1430
