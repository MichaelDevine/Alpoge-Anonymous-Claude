import Proofs.MatrixLinear.UIdealIdeal
import Proofs.MatrixLinear.XSuppSumMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.PolynomialRingsNs1500
open MatrixLinearNs2372 MvPolynomial

theorem polynomial_rings_prop_lem_1732 (linear_recurrence_eq_lem_486 : F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : F.CoreArithmeticNs234) (tensorKronecker : F.ArtinGaloisStruct496) (finrankDef_12 : ArtinGaloisStruct8) {g M ω R : ℕ} {𝒯} {W : Set (ArtinGaloisNs1088 g)} (lv : ConvexMeasureCellNs8 g M 𝒯)
    (hR : ContainsSpecialLinear R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M W) ω W) :
    IsMvpolyPolyAbsExistsPred30 Set.univ M (absDef_436 11 R) W := by
  classical
  have mvpolyPolyDef_182 := finrankDef_12 g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ absDef_314 g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((linear_recurrence_eq_lem_500 _ _ _ _ _ mvpolyPolyDef_182).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_step_hyp_23984 : matrixLinearDef_510 M W = _ := (tensorKronecker _ _ _ _ _ mvpolyPolyDef_182).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := linear_recurrence_eq_lem_486 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_step_hyp_23984.le
  rw [← h_step_hyp_23984] at a2
  have N : Fintype.card (MatrixLinearNs1568 g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → aeval (F.linear_recurrence_le_lem (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ τ) P = 0) → P ∈ F.mvpolyPolyIdealDef_66 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.mvpolyPolyIdealDef_66 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ W = 𝔭 at pr hz hj mem
  generalize matrixLinearDef_510 M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | PolynomialRingsNs232 Set.univ (absDef_436 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f linear_recurrence_eq_lem_96 d hf => by_contra fun polynomial_rings_eq_lem_7266 => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := X.matrix_linear_exists_of_mvpoly_poly_lem_24 (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.linear_recurrence_le_lem, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, log_sum_prod_exists_lem⟩, -⟩, matrix_linear_le_lem_512⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, log_sum_prod_exists_lem.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.artin_galois_le_of_mvpoly_poly_lem_74 log_sum_prod_exists_lem (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ _) P = 0 from matrix_linear_le_lem_512 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (mvpolyPolyDef_182.ne τ h.1) hf ((ev f).2 linear_recurrence_eq_lem_96) polynomial_rings_eq_lem_7266
  refine polynomial_rings_eq_lem_3516 (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), mvpoly_poly_eq_lem_1986⟩, fun _ => trivial⟩, (ev f').1 polynomial_rings_eq_lem_4406⟩)
  have convexMeasureDef_642 : ∀ i, Le i R R := fun _ => .coreArithmeticDef_56 le_rfl
  have idealNormIdealDiscrDef_2 : ∀ i, Le i R (Fintype.card (MatrixLinearNs1568 g M)) := fun _ => .coreArithmeticDef_56 N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.coreArithmeticDef_56 (a2.trans N)) .abelian_heights_le_lem_14
  have sqrtNormIntegralDef : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .abelian_heights_le_lem_14
  exact ((sqrtNormIntegralDef 8).mul (((convexMeasureDef_642 7).pow (idealNormIdealDiscrDef_2 7)).mul ((Le.add (((sqrtNormIntegralDef 2).mul ((sqrtNormIntegralDef 1).mul .abelian_heights_le_lem_14)).mul ((idealNormIdealDiscrDef_2 4).mul (convexMeasureDef_642 4))) .abelian_heights_le_lem_14).pow
    (l1 6))))

theorem polynomial_rings_eq_lem_3250 (linear_recurrence_eq_lem_486 : F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : F.CoreArithmeticNs234) (tensorKronecker : F.ArtinGaloisStruct496) (finrankDef_12 : ArtinGaloisStruct8) : PolynomialRingsNs1500 := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := polynomial_rings_prop_lem_1732 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker finrankDef_12 lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, matrix_linear_prop_of_surj_lem_4 hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end CoreArithmeticNs1418.U.PolynomialRingsNs1500
