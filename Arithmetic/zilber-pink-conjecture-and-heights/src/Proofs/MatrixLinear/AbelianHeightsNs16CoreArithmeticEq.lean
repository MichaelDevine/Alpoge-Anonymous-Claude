import Proofs.MatrixLinear.AbelianHeightsNs16MatrixSumEq
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs58ConvexMeasureEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.AbelianHeightsNs16
open Matrix PureShimura Set OptimalSubvarieties.PolynomialRingsNs58
open CoreArithmeticNs3622 hiding up
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem core_arithmetic_eq_of_matrix_lem_476 {P Q : ℕ → Prop} (h : MatrixLinearNs2372.ConvexMeasureNs412 P) (k : MatrixLinearNs2372.ConvexMeasureNs412 Q) : MatrixLinearNs2372.ConvexMeasureNs412 fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, matrix_linear_eq_lem_4104, k⟩ := k
  ⟨a * b, mul_pos a0 matrix_linear_eq_lem_4104, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem matrix_linear_le_lem_32 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : MatrixLinearNs2372.F.ArtinGaloisNs32) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (tr : OptimalSubvarieties.AbsStruct106) (mu : OptimalSubvarieties.IsTensorLiouvilleMemPred10) : IsComplexAnalyticEqPred10 := by
  rintro - - l1 polynomial_rings_lt_lem_158 emb h_step_hyp_23984 aut mvpolyPolyIdealDef_138 grp core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 polynomial_rings_eq_lem_4332 artin_galois_eq_lem_374 mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (polynomial_rings_lt_lem_158 g) (grp n D μ₀ p g r B 𝔲 e)) (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_lem_3772 g) (polynomial_rings_eq_lem_776 g)))
    (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (artin_galois_eq_lem_374 S g) (mod g)) (core_arithmetic_eq_of_matrix_lem_476 (alg g) (zp g))) (mu g))
  have abelian_heights_eq_lem_2914 := dvd_mul_right 3 M
  obtain ⟨⟨⟨polynomial_rings_lt_lem_158, Γ₀, gp⟩, core_arithmetic_eq_lem_3772, polynomial_rings_eq_lem_776⟩, ⟨⟨artin_galois_eq_lem_374, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.IsMatrixSumEqPred2.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) abelian_heights_eq_lem_2914).1
  have gen := (polynomial_rings_lt_lem_158 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs).2
  replace core_arithmetic_eq_lem_3772 := core_arithmetic_eq_lem_3772 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace polynomial_rings_eq_lem_776 := polynomial_rings_eq_lem_776 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, artin_galois_eq_lem_374⟩ := artin_galois_eq_lem_374 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B
  obtain ⟨⟨𝒯, finrankDef_12⟩, par⟩ := mod r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 abelian_heights_eq_lem_2914 B
  beta_reduce at core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 alg zp
  generalize artin_galois_exists_lem_240 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 artin_galois_eq_lem_374 finrankDef_12 par alg zp
  clear polynomial_rings_lt_lem_158 mod mu bs h
  obtain ⟨l1, sqrtNormIntegralDef⟩ := l1 g r B
  replace l1 := l1 𝔲 e.IsMatrixSumEqPred2.1
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474⟩ := h_step_hyp_23984 n D μ₀ p g r B 𝔲 e
  have no := (tensorKronecker _ _ _ _ _ finrankDef_12).1
  have m : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have combinatorics_graph_eq_lem_5482 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, MatrixLinearNs2372.ConvexMeasureNs1122 (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have mvpoly_poly_coeff_le_lem_128 : ∀ 𝓕, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) 𝓕 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((mvpolyPolyIdealDef_138 _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (polynomial_rings_iff_lem_218 fun μ => θ (e.σ μ)) W → MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) W := fun W c =>
    ((mvpolyPolyIdealDef_138 _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨core_arithmetic_eq_lem_3772 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (mvpoly_poly_coeff_le_lem_128 _)).le ⟨x, computable_eq_lem_108 c u, q⟩
      (witt_subspace_mem_lem_272 c (computable_eq_lem_108 c u) v ((combinatorics_graph_eq_lem_5482 _ (computable_eq_lem_108 c u) _ v).2 q)).2 u) fun x u => ⟨x, u, matrix_linear_subset_lem_6 x⟩⟩
  have ul : ∀ {W Z}, W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ → MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (witt_subspace_mem_lem_272 c (m x (s u)) t q).2 (h x u)
  have matrix_linear_le_lem_562 : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  have artinGaloisDef_738 : ∀ U, CoreArithmeticNs1540 D U → ∀ μ ∈ IsAbsExistsPred6 D μ₀ U, up (B.X r) θ e.σ (IsAbsExistsPred6 D μ₀ U) = abelian_heights_le_lem_94 (3 * M) (submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := d3 U u.1 μ v
    have c := (artin_galois_eq_lem_374.sub _ ⟨_, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => artin_galois_mem_lem_1248 (linear_recurrence_eq_lem_320.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := linear_recurrence_eq_lem_320.le z
    exact ⟨computable_eq_lem_108 c t, x, y, (par _ (m x y.1) _ (computable_eq_lem_108 c t)).2 ⟨γ, b, δ, b', _, ((sqrtNormIntegralDef _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, CoreArithmeticNs1540 D U → (IsAbsExistsPred6 D μ₀ U).Nonempty → PolynomialRingsNs272 (3 * M) 𝔲 (up (B.X r) θ e.σ (IsAbsExistsPred6 D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, artinGaloisDef_738 U u μ v⟩
  have submoduleDef_184 : IsAbsExistsPred6 D μ₀ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial
  have h_step_hyp_38604 : CoreArithmeticNs1540 D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ IsAbsExistsPred6 D μ₀ ⊤ := submoduleDef_184.ge (mem_connectedComponentIn p)
  have sY := submoduleDef_184 ▸ sU ⊤ h_step_hyp_38604 ⟨_, m0⟩
  have IsSubmoduleAbsExistsPred82 := fun {W} c => polynomial_rings_prop_lem_1244 (artin_galois_eq_lem_374.sub _ sY).1.1 (polynomial_rings_eq_lem_776 W c)
  have mu := fun {W} c {x} => matrix_linear_iff_of_matrix_lem_58 m (polynomial_rings_eq_lem_776 W c) (p := x)
  have core_arithmetic_le_lem_1128 : ∀ W, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) W → {x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨computable_eq_lem_108 c h, (mu c (computable_eq_lem_108 c h)).2 h⟩⟩
  have := @card_le_of_mvpoly_poly_lem_20
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (MatrixLinearNs2372.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := tr _ _ _ (forms D μ₀ Γ₀) (WittSubspaceNs904 D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (CoreArithmeticNs192.PolynomialRingsNs1144.submodule_lt_lem (PolynomialRingsNs272 := PolynomialRingsNs272 (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => abelian_heights_le_lem_94 (3 * M) {z | ConvexMeasureNs1540 l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((sqrtNormIntegralDef l x).1 h).2).symm⟩)) (fun S h => (artin_galois_eq_lem_374.sub S h).1) fun x u => ⟨_, artin_galois_eq_lem_374.least x u⟩)
    ⟨⊤, h_step_hyp_38604.1, le_top, ⟨_, m0⟩, by rw [submoduleDef_184, hl _ (mvpoly_poly_coeff_le_lem_128 _)]⟩
    (fun W W₁ => by ext T; simp only [OptimalSubvarieties.PolynomialRingsNs58.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [OptimalSubvarieties.PolynomialRingsNs58.up]) ⟨fun W c => ⟨IsSubmoduleAbsExistsPred82 c, matrix_linear_le_lem_562 (computable_eq_lem_108 c)⟩, fun W c W₁ c₁ e => by rw [← core_arithmetic_le_lem_1128 W c, e, core_arithmetic_le_lem_1128 W₁ c₁],
      fun W' c => ⟨_, cl _ (ideal_prime_eq_zero_lem m c.1), abs_mem_lem_6 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (ideal_prime_eq_zero_lem m (no.union _ _ (IsSubmoduleAbsExistsPred82 c) (IsSubmoduleAbsExistsPred82 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [core_arithmetic_le_lem_1128 W c, core_arithmetic_le_lem_1128 W₁ c₁] at this)
    (by simpa using cl _ (ideal_prime_eq_zero_lem m no.empty)) fun Z => ⟨fun h => ⟨(polynomial_rings_eq_lem_4332 _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := computable_eq_lem_108 (polynomial_rings_eq_lem_4332 _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (artin_galois_eq_lem_374.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (combinatorics_graph_eq_lem_5482 _ q.1.1 _ (c v)).2 q.2⟩)
        (matrix_linear_le_lem_562 fun x v => ⟨x, v, matrix_linear_subset_lem_6 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (IsAbsExistsPred6 D μ₀ U)) ''
        {U | CoreArithmeticNs1540 D U ∧ (IsAbsExistsPred6 D μ₀ U).Nonempty ∧ IsAbsExistsPred6 D μ₀ U ⊆ Z}) (artin_galois_eq_lem_374.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (artin_galois_eq_lem_374.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (computable_eq_lem_108 c v))
          obtain ⟨U, u, u', k⟩ := core_arithmetic_le_lem_3474 _ x (computable_eq_lem_108 c v) w.1 le_sup_right
          have i := k.ge ⟨computable_eq_lem_108 c v, (((sqrtNormIntegralDef _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((artin_galois_eq_lem_374.least _ (m x (computable_eq_lem_108 c v))).2 ⟨s, (mu c (computable_eq_lem_108 c v)).2 v⟩
            (artin_galois_mem_lem_1248 (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (computable_eq_lem_108 c v)).2 v)).2.imp fun y z => ⟨z.1, (combinatorics_graph_eq_lem_5482 _ z.1.1 _ (computable_eq_lem_108 c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut mvpolyPolyIdealDef_138 p n1 polynomial_rings_not_lem_24 artin_galois_le_lem_2710 polynomial_rings_eq_lem_4332 gp.1 a witt_subspace_eq_lem_336 (fun V v 𝒵 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 u => ?_) (core_arithmetic_exists_lem_1208 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨IsSubmoduleAbsExistsPred82 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (computable_eq_lem_108 v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (ideal_prime_eq_zero_lem m y)) (cl _ (ideal_prime_eq_zero_lem m y')) fun x t => (s ((mu v.1 (computable_eq_lem_108 v.1 t)).2 t)).imp
        (And.intro (computable_eq_lem_108 v.1 t)) (And.intro (computable_eq_lem_108 v.1 t))).imp (fun h => ul (computable_eq_lem_108 v.1) y fun x t => (h t).2)
        fun h => ul (computable_eq_lem_108 v.1) y' fun x t => (h t).2⟩ (matrix_linear_mem_lem_1776.image _) (forall_mem_image.2 fun Z z => IsSubmoduleAbsExistsPred82 (matrix_linear_ne_zero_lem_38 Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (matrix_linear_ne_zero_lem_38 Z z) (computable_eq_lem_108 v.1 t)).1 (q ((mu v.1 (computable_eq_lem_108 v.1 t)).2 t))⟩
  · have := (alg _ _ ((sqrtNormIntegralDef _ _).1 (d3 ⊤ h_step_hyp_38604.1 _ m0).1).1 ((d3 ⊤ h_step_hyp_38604.1 _ m0).2.1 le_top)).2
    rw [← artinGaloisDef_738 ⊤ h_step_hyp_38604 _ m0, submoduleDef_184, d1, d2] at this
    rw [matrix_linear_ne_zero_lem_334, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (artin_galois_eq_lem_374.sub _ sY).1).1
theorem polynomial_rings_exists_of_prime_lem_12 (a : CoreArithmeticStruct268) : IsComplexAnalyticEqPred10 := matrix_linear_le_lem_32 a.G.f.val_fld_2810 a.G.f.val_fld_1030 a.G.f.val_fld_5568 a.G.f.val_fld_4112 a.k.val_fld_4834 a.b.val_fld_5882

end MixedShimura.AbelianHeightsNs16
