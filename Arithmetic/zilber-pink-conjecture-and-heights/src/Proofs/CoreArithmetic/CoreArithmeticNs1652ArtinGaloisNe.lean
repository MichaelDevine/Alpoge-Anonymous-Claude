import Proofs.MatrixLinear.QMatrixLinearNs1998
import Proofs.CoreArithmetic.IsSaturatedAbsExistsPred10
import Proofs.MatrixLinear.MatrixLinearNs1112MatrixLinear1224

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.CoreArithmeticNs1652
open Set Pointwise PureShimuraBounds.B.MatrixLinearNs1568
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem artin_galois_ne_zero_lem_658 (q : MatrixLinearNs972 Λ T j C C' S S' K K') (v : C' V) (a : MatrixLinearNs1520 C y) : CoreArithmeticNs112 C' S' V (IsNormAbsLtPred Λ y) ↔ CoreArithmeticNs112 C S V y :=
  ⟨fun o => ⟨a, complex_analytic_subset_lem_8.trans o.2.1, fun _ b c d => q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 a ▸ q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 b ▸ o.2.2 _ (q.sbo b) (q.core_arithmetic_le_lem_36 b a.1 c) ((combinatorics_graph_mem_lem_284 d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (combinatorics_graph_mem_lem_284 o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.val_mem_lem c
      obtain ⟨t, m, l⟩ := q.IsCoreArithmeticExistsPred526 a u1.1 (complex_analytic_subset_lem_8.trans d.1)
      have s := q.combinatorics_graph_eq_lem_582 (q.t t m) u1
      rw [← matrix_linear_mem_lem_608 (W := u) (q.t t m)] at d e ⊢
      rw [q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 a, q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (combinatorics_graph_mem_lem_284 z)⟩ (complex_analytic_subset_lem_8.trans e)⟩⟩
theorem IsCoreArithmeticEqPred2 (q : MatrixLinearNs972 Γ T j C C' S S' K K') (q' : MatrixLinearNs972 Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, CoreArithmeticNs112 C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, CoreArithmeticNs112 C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, IsNormAbsLtPred Λ Y ⊆ IsNormAbsLtPred Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm complex_analytic_subset_lem_8 ▸ q'.co (q.mvpoly_poly_eq_lem_10 v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.val_mem_lem o.1
  refine ⟨(fun γ => IsNormAbsLtPred Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (artin_galois_ne_zero_lem_658 q' v' (q.combinatorics_graph_eq_lem_582 g a)).2 ((artin_galois_ne_zero_lem_658 q v (q.combinatorics_graph_eq_lem_582 g a)).1 ((matrix_linear_mem_lem_608 (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, complex_analytic_subset_lem_8 (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (matrix_linear_mem_lem_608 g)
end
open PureShimura MixedShimura MixedShimura.MatrixLinearNs1112 MixedShimuraBounds.IsSaturated
open CoreArithmeticNs192.PolynomialRingsNs1144 (core_arithmetic_subset_lem_24 core_arithmetic_eq_lem_4272 core_arithmetic_eq_lem_6090 core_arithmetic_le_lem_1262 core_arithmetic_exists_lem_490)

theorem core_arithmetic_exists_lem_894 (aut : MixedShimura.IsArtinGaloisExistsPred448) (sp : IsComplexAnalyticEqPred336) (supp_coeff_eq_lem_16 : IsMatrixLinearEqPred2036) {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀} (p : μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : MixedShimura.SchemesCurvesGaloisNs D μ₀ Λ) (b : MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ) (v : OptimalSubvarieties.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) V) :
    OptimalSubvarieties.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Λ) V ∧ ∀ W, OptimalWithin D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, OptimalWithin D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : PolynomialRingsNs8.CoreArithmeticNs2664 D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => MatrixLinearNs2150.submodule_eq_lem_74 aut p, fun _ _ _ => MatrixLinearNs2150.det_ne_zero_lem_44 aut p⟩
  have i : ∀ {Γ}, MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ → ∃ i, WittSubspaceNs16 D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i polynomial_rings_not_lem_24
  obtain ⟨_, core_arithmetic_le_lem_4728⟩ := i b
  obtain ⟨_, core_arithmetic_le_lem_2850⟩ := i a
  obtain ⟨P, -, u⟩ := core_arithmetic_eq_lem_856 c convexMeasureDef_106 aut sp supp_coeff_eq_lem_16 p i0 core_arithmetic_le_lem_4728 (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := core_arithmetic_eq_lem_856 c convexMeasureDef_106 aut sp supp_coeff_eq_lem_16 p i0 core_arithmetic_le_lem_2850 (n1.trans inf_le_right)
  let := matrix_eq_lem_2602 n
  exact IsCoreArithmeticEqPred2 u q l v

theorem opt (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (l1 : IsFinrankIffPred4) (emb : IsComplexAnalyticExistsPred32) (h_step_hyp_23984 : MatrixLinearNs1186) (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (aut : MixedShimura.IsArtinGaloisExistsPred448) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (grp : IsMatrixLinearExistsPred648)
    (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246) (polynomial_rings_eq_lem_4332 : IsComplexAnalyticEqPred336) (mod : IsArtinGaloisIffPred40) (alg : IsMatrixLinearEqPred1630) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) : IsMvpolyPolyIdealLePred22 := fun n D μ₀ p Λ' Γ V le a'' a' v => by
  have c := PolynomialRingsNs8.artinGaloisDef_132 matrix_linear_mem_lem_714 aut p
  have n1 := a.G.f.val_fld_2810
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := core_arithmetic_exists_lem_414 a convex_measure_eq_lem_2560 poly_prop_of_coeff_lem_4 l1 emb h_step_hyp_23984 mvpolyPolyIdealDef_138 grp core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 mod alg core_arithmetic_eq_lem_23704 p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := AbelianHeightsNs16.SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a₀ b (l.trans inf_le_right) nm
  have c₁' := AbelianHeightsNs16.SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a' b (l.trans inf_le_left) nm
  have c₀ := AbelianHeightsNs16.SchemesCurvesNs32 (D := D.IsWittSubspaceLePred2) aut mvpolyPolyIdealDef_138 p a₀ b (l.trans inf_le_right) nm
  have h_step_hyp_55408 := AbelianHeightsNs16.SchemesCurvesNs32 (D := D.IsWittSubspaceLePred2) aut mvpolyPolyIdealDef_138 p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.polynomial_rings_prop_lem_686 n₁.wf n₁.bdd
  have h_eq_hyp_7248 := c₀.polynomial_rings_prop_lem_686 n₀.wf n₀.bdd
  have st := c.artin_galois_prop_of_prime_lem_46 a'
  have op : ∀ W, OptimalWithin D μ₀ Γ V W → OptimalWithin D.IsWittSubspaceLePred2 μ₀ Γ V W := fun W o => complex_analytic_prop_lem_18 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (𝓕 := MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ)
    (𝓖 := MixedShimura.forms D μ₀ Γ) (IsMultiplicativeSpectrumPoint := MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ) (MatrixLinearNs1734 := MixedShimura.WittSubspaceNs904 D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => matrix_linear_eq_lem_9180 c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := core_arithmetic_exists_lem_490 c₁'.cl n1 o₁ c₁'.act c₁'.polynomial_rings_eq_lem_4466 w
      have sumDef_200 := matrix_linear_eq_lem_9180 c b y
      exact ⟨(core_arithmetic_eq_lem_4272 h_step_hyp_55408.cl n1 h_eq_hyp_7248 h_step_hyp_55408.act h_step_hyp_55408.polynomial_rings_eq_lem_4466 sumDef_200).trans ((core_arithmetic_eq_lem_4272 c₀.cl n1 h_eq_hyp_7248 c₀.act c₀.polynomial_rings_eq_lem_4466 sumDef_200).symm.trans
        ((du _ (c₁.core_arithmetic_prop_lem_12 y).1 (c₀.core_arithmetic_prop_lem_12 sumDef_200)).trans (congrArg (· + k) ((core_arithmetic_eq_lem_4272 c₁.cl n1 o₁ c₁.act c₁.polynomial_rings_eq_lem_4466 y).trans
          (core_arithmetic_eq_lem_4272 c₁'.cl n1 o₁ c₁'.act c₁'.polynomial_rings_eq_lem_4466 y).symm)))), h_eq_hyp_7248.bdd.mono ((core_arithmetic_eq_lem_6090 h_step_hyp_55408.cl n1 h_eq_hyp_7248 h_step_hyp_55408.act h_step_hyp_55408.polynomial_rings_eq_lem_4466
            (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_5028 h_step_hyp_55408.act (core_arithmetic_subset_lem_24 y.1)).subset).subset.trans (core_arithmetic_le_lem_1262 (core_arithmetic_subset_lem_24 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, submoduleDef_184.ge (mem_connectedComponentIn p)⟩, by
      rw [submoduleDef_184, ((st (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨polynomial_rings_eq_of_mvpoly_poly_lem_1058 aut p s, polynomial_rings_eq_lem_4332 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => complex_analytic_prop_lem_54 aut p a' s (AbelianHeightsNs16.matrix_eq_lem_84 ((st W).1 w.1).2) m (core_arithmetic_subset_lem_24 w.1 m) l) v o
  have h := core_arithmetic_exists_lem_894 aut polynomial_rings_eq_lem_4332 (matrix_linear_eq_lem_12066 a.b.val_fld_5882 poly_prop_of_coeff_lem_4 emb grp polynomial_rings_eq_lem_776 aut mvpolyPolyIdealDef_138) (D := D.IsWittSubspaceLePred2) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end MixedShimuraBounds.Q.CoreArithmeticNs1652
