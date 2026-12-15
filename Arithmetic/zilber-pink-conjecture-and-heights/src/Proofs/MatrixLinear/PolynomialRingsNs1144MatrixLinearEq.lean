import Proofs.PolynomialRings.PolynomialRingsNs1144CombinatoricsGraphEq
set_option autoImplicit false
namespace CoreArithmeticNs192.PolynomialRingsNs1144
open Matrix Set CoreArithmeticNs192.ConvexMeasureNs1588 CoreArithmeticNs192.CoreArithmeticNs2082 CoreArithmeticNs192.CoreArithmeticNs1006
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 Lie IsAbsExistsPred6 absDef_314 artin_galois_exists_of_submodule_lem finrankDef_12 submoduleDef_14 abelian_heights_le_lem_94 artinGaloisDef_872)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_eq_lem_7774 (g : ℕ) : Countable (Lie g) := by
  have : Countable (AbelianHeightsNs14 g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (AbelianHeightsNs14 g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (AbelianHeightsNs14 g ℚ) => Submodule.span ℚ (s : Set (AbelianHeightsNs14 g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem artin_galois_mem_lem_526 (o : Top.SchemesCurvesNs450) (hF : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (H : MatrixLinearNs698.PolynomialRingsNs2228) (mod : MatrixLinearNs2372.ArtinGaloisStruct8) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (del : MatrixLinearNs1080) (cl : CoreArithmeticNs2082) (dom : MatrixLinearNs1186)
    (main : Quantitative) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) (j : G → ArtinGaloisNs1088 g → ℂ) (w : ℕ)
    (d : SchemesCurvesNs262 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : MatrixLinearNs2372.F.ArtinGaloisStruct628 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) ∧
    ∀ τ ∈ IsAbsExistsPred6 𝔥, ZilberPinkHolds (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ) (WittSubspaceNs904 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (finrankDef_12 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).core_arithmetic_eq_lem_264 (Top.prime_val_lt_lem_2 o.l1 o.sqrtNormIntegralDef del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := IsCoreArithmeticExistsPred22 st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨supp_coeff_eq_lem_16, mvpolyPolySuppDef_90⟩ := ideal_prime_eq_zero_lem (D := IsAbsExistsPred6 𝔥) (S := abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥)) (𝓕' := forms 𝔥 a j w ⊤) o.n1 hN
    (polynomial_rings_prop_lem_1614 p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, core_arithmetic_eq_lem_248.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, CoreArithmeticNs1006.core_arithmetic_eq_lem_17706 _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    polynomial_rings_iff_lem_366 core_arithmetic_prop_lem_1228 fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := SchemesCurvesNs32 d P.matrix_linear_prop_lem_2132 P.fin
  have n := c.polynomial_rings_prop_lem_686 supp_coeff_eq_lem_16 (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := matrix_linear_eq_lem_7774 g
  have witt_subspace_eq_lem_2272 : MatrixLinearNs2372.F.IsAbsExistsPred300 (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ₀) (WittSubspaceNs904 𝔥 a Λ₀) := submodule_lt_lem (c.gen o.n1 n mvpolyPolySuppDef_90)
    ((countable_range fun 𝔨 : Lie g => IsAbsExistsPred10 a Λ₀ (IsAbsExistsPred6 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, linear_recurrence_eq_lem_486, ⟨x, linear_recurrence_eq_lem_500⟩, rfl⟩
      obtain ⟨h_step_hyp_25170, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (o.val_fld_5530 g x).1 𝔨 linear_recurrence_eq_lem_500
      obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (o.val_fld_5530 g x).2.1 h_step_hyp_25170 mvpoly_poly_eq_lem_1986
      have core_arithmetic_le_lem_4402 := Top.artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486
      rw [← polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690] at core_arithmetic_le_lem_4402 ⊢
      exact polynomial_rings_eq_lem_4332 hF H st P polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402) fun p u => by
      obtain ⟨m1, log_sum_prod_exists_lem⟩ := (o.core_arithmetic_le_lem_2090 g).2.2.2.2 p u.1
      have abelian_heights_eq_lem_2914 : ∀ 𝔨 : Lie g, p ∈ IsAbsExistsPred6 𝔨 → submoduleDef_14 p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        log_sum_prod_exists_lem 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have val_fld_1812 := (((o.val_fld_5530 g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨IsAbsExistsPred10 a Λ₀ (IsAbsExistsPred6 (submoduleDef_14 p)), ⟨⟨_, abelian_heights_eq_lem_2914 𝔥 u, ⟨p, val_fld_1812⟩, rfl⟩, 1, one_mem _, p, val_fld_1812, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, linear_recurrence_eq_lem_486, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨h_step_hyp_25170, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 linear_recurrence_eq_lem_486
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.artin_galois_eq_lem_3634 (abelian_heights_eq_lem_2914 h_step_hyp_25170 (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (core_arithmetic_eq_lem_12912 d _ _ (Top.artin_galois_eq_lem_3634 linear_recurrence_eq_lem_486 t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => core_arithmetic_eq_lem_23084 d dom P.matrix_linear_prop_lem_2132 h γ) (complex_analytic_prop_lem_118 d le_top) witt_subspace_eq_lem_2272 (zp τ₀ t₀).2.1
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := o.q _ G a Λ (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w Λ₀) (forms 𝔥 a j w Λ) _ (WittSubspaceNs904 𝔥 a Λ) n
    (core_arithmetic_eq_lem_18654 d Λ) (fun W h => ⟨(c.polynomial_rings_eq_lem_4466 W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (combinatorics_graph_le_lem_2430 d P.matrix_linear_prop_lem_2132 P.fin le) (fun S h γ _ => core_arithmetic_eq_lem_23084 d dom P.matrix_linear_prop_lem_2132 h γ) (complex_analytic_prop_lem_118 d le) witt_subspace_eq_lem_2272
  have hu : ∀ W, IsAbsExistsPred14 (fun p q => ∃ γ ∈ Λ, q = a γ p) W = IsAbsExistsPred10 a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨witt_subspace_eq_lem_336, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((combinatorics_graph_le_lem_2430 d P.matrix_linear_prop_lem_2132 P.fin le W).1 h).2, core_arithmetic_exists_lem_1208.1, ?_, core_arithmetic_exists_lem_1208.2⟩,
    polynomial_rings_eq_lem_2634 op, o.polynomial_rings_not_lem_24 _ _ _ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208 (polynomial_rings_eq_lem_2634 op)⟩⟩
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (o.val_fld_5530 g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← convex_measure_le_lem_1360 d le s, ← polynomial_rings_eq_lem_4406]
    exact core_arithmetic_exists_lem_182 _ (polynomial_rings_eq_lem_4332 hF H st P mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406.le.trans s))
  · rw [show chains_2 _ _ _ = _ from matrix_linear_ne_zero_lem_334.trans
      (core_arithmetic_eq_lem_6090 c.cl o.n1 n c.act c.polynomial_rings_eq_lem_4466 (core_arithmetic_subset_lem_18 c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end CoreArithmeticNs192.PolynomialRingsNs1144
