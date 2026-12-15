import Proofs.MatrixLinear.BSubmoduleSurjEq
import Proofs.PolynomialRings.PolynomialRingsNs1468TensorPower

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open PureShimura hiding abelian_heights_le_lem_94
open MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimuraBounds.PolynomialRingsNs1468 Function
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (fx : CoreArithmeticNs1418.SchemesCurvesNs450)
include a y fx

theorem core_arithmetic_eq_lem_4404 : IsPolynomialRingsEqPred1370 := fun t l1 matrixLinearDef_962 absDef_436 g r j B B' e combinatorics_graph_eq_lem_5482 M M' κ κ' _ _ θ θ' val_iff_lem_160 L L' => by
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ⟨k, polynomial_rings_eq_lem_3516⟩, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := matrixLinearDef_962 g r j B B' e combinatorics_graph_eq_lem_5482
  obtain ⟨T1, MatrixLinearNs352⟩ := absDef_436 g r j B B' e combinatorics_graph_eq_lem_5482 M M' κ κ' θ θ' val_iff_lem_160 L L'
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := L.mod
  obtain ⟨h_step_hyp_59978, prop_fld_1252⟩ := L'.mod
  obtain ⟨h_step_hyp_55604, matrix_linear_mem_of_norm_lem_8⟩ := artin_galois_le_lem_3398 mvpolyPolyDef_182 j
  have h_exists_hyp_242 := (a.G.f.val_fld_4112 _ _ _ _ _ prop_fld_1252).1
  have IsAbsExistsPred342 := (a.G.f.val_fld_4112 _ _ _ _ _ matrix_linear_mem_of_norm_lem_8).1
  have N := a.G.f.val_fld_2810 _ _ _ (a.G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1
  have N' := a.G.f.val_fld_2810 _ _ _ h_exists_hyp_242
  have h_mvpoly_poly_hyp_70 := a.G.f.val_fld_2810 _ _ _ IsAbsExistsPred342
  have d0 : ∀ {W p}, matrixLinearDef_486 e p ∈ B'.X _ → matrixLinearDef_486 e p ∈ W → p ∈ deriv_norm_integral_le_lem_2 (r := r) e M W := fun m h => ⟨_, fun i => ⟨(polynomial_rings_eq_lem_4406 _).1 m i, artin_galois_mem_lem_1248 rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → deriv_norm_integral_le_lem_2 (r := r) e M W ⊆ deriv_norm_integral_le_lem_2 e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have mvpoly_poly_eq_lem_126 : matrixLinearDef_486 e '' mvpolyPolyIdealDef_20 j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (polynomial_rings_eq_lem_4406 p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ matrixLinearDef_486 e '' mvpolyPolyIdealDef_20 j (B.X r) → deriv_norm_integral_le_lem_2 e M (abelian_heights_le_lem_94 M' W) = deriv_norm_integral_le_lem_2 e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := artin_galois_exists_lem_600 a (s.trans mvpoly_poly_eq_lem_126) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := matrix_linear_eq_zero_lem_1174 a l1 L' (mvpoly_poly_eq_lem_126 ⟨_, m, rfl⟩)
    obtain ⟨matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := MatrixLinearNs352 _ (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : deriv_norm_integral_le_lem_2 e M (abelian_heights_le_lem_94 M' {matrixLinearDef_486 e p₀}) ⊆ Set.univ.pi fun i => abelian_heights_le_lem_94 M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((h_mvpoly_poly_hyp_70.2.2.2.2 _ (polynomial_rings_eq_lem_4068 mvpolyPolyDef_182 fun i => (matrix_linear_eq_zero_lem_1174 a l1 L (m i trivial)).1)).2 _ matrix_linear_eq_lem_12938
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, artin_galois_mem_lem_1248 rfl⟩, h⟩).trans_eq (combinatoricsGraphDef_634.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => artin_galois_mem_lem_1248)
  have IsFinrankHasSumSumExistsPred : ∀ {l p}, ConvexMeasureNs1540 l (matrixLinearDef_486 e p) → submoduleAbsDef l (matrixLinearDef_486 e p) ⊆ Set.range (matrixLinearDef_486 e) → submoduleAbsDef l (matrixLinearDef_486 e p) ⊆ matrixLinearDef_486 e '' mvpolyPolyIdealDef_20 j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (polynomial_rings_eq_lem_4406 q).1 ((abs_mem_lem_114 l1 o).2.2.1 u) i, rfl⟩
  have schemesCurvesDef_666 : ∀ {l p}, ConvexMeasureNs1540 l (matrixLinearDef_486 e p) → submoduleAbsDef l (matrixLinearDef_486 e p) ⊆ Set.range (matrixLinearDef_486 e) →
      MatrixLinearNs2372.F.Subvariety (mvpolyPolyIdealDef_20 j (B.X r)) (polynomial_rings_iff_lem_218 (tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ))) (deriv_norm_integral_le_lem_2 e M (submoduleAbsDef l (matrixLinearDef_486 e p))) ∧
      MatrixLinearNs2372.F.dim (mvpolyPolyIdealDef_20 j (B.X r)) (polynomial_rings_iff_lem_218 (tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ))) (deriv_norm_integral_le_lem_2 e M (submoduleAbsDef l (matrixLinearDef_486 e p))) = finrankDef_12 l (matrixLinearDef_486 e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (abs_mem_lem_114 l1 o).1
    rw [← c2, ← d2 (IsFinrankHasSumSumExistsPred o s)]
    exact MatrixLinearNs352 _ (matrix_linear_subset_lem_24 (IsFinrankHasSumSumExistsPred o s)) c1
  have wr : ∀ {p}, matrixLinearDef_486 e p ∈ B'.X _ → submoduleAbsDef (tensorLiouvilleDef_70 ⊥ (matrixLinearDef_486 e p)) (matrixLinearDef_486 e p) ⊆ Set.range (matrixLinearDef_486 (r := r) e) := fun m z u =>
    have o := (polynomial_rings_eq_lem_3516 _).2 ⟨m, _, rfl⟩
    ((polynomial_rings_eq_lem_3516 z).1 ((abs_mem_lem_114 l1 o).2.2.2.le (matrix_linear_subset_lem_26 a l1 o u))).2
  have artin_galois_le_lem_820 : ∀ {p}, matrixLinearDef_486 e p ∈ B'.X _ → IsLeast {Z | IsPolynomialRingsExistsPred414 (r := r) e M Z ∧ p ∈ Z} (IsPolynomialRingsEqPred284 e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, abs_mem_lem_86 l1 m, wr m, rfl⟩, d0 m (abs_mem_lem_114 l1 (abs_mem_lem_86 l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ coreArithmeticDef_2204 artin_galois_eq_lem_10278 using fun i => (u i).2
    obtain rfl : _ = p₁ := funext coreArithmeticDef_2204
    obtain rfl := funext artin_galois_eq_lem_10278
    obtain ⟨γ', c1, c2⟩ := abs_mem_lem_188 a j γ fun i => OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l (g1 i)
    obtain ⟨δ', matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := abs_exists_lem_540 y.lv _ j _ e combinatorics_graph_eq_lem_5482 δ fun i => core_arithmetic_le_lem_6248 y.lv _ L.core_arithmetic_eq_of_matrix_lem_476.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → matrix_linear_eq_lem_120 γ' δ' (matrixLinearDef_486 e x) = matrixLinearDef_486 e fun i => matrix_linear_eq_lem_120 (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (combinatoricsGraphDef_634 fun i => (x i).2)
    obtain ⟨-, -, core_arithmetic_eq_lem_17984, eA⟩ := abs_mem_lem_114 l1 o
    have combinatoricsGraphDef_290 := (artin_galois_mem_lem_78 t l1 IsMatrixSumEqPred2 c1 matrix_linear_eq_lem_12938 (core_arithmetic_eq_lem_17984 v)).2.1
    rw [c _ fun i => (u i).1] at combinatoricsGraphDef_290
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := combinatoricsGraphDef_290.ge v'
    have complexAnalyticDef_128 := eA.ge ((abs_mem_lem_114 l1 (eA.le v)).2.2.2.le (matrix_linear_subset_lem_26 a l1 (eA.le v) abelianHeightsDef_260))
    obtain ⟨x, hx, rfl⟩ := IsFinrankHasSumSumExistsPred o s complexAnalyticDef_128
    obtain rfl := mvpoly_poly_eq_lem_1986 ((c x fun i => hx i trivial).symm.trans complexAnalyticDef_38)
    exact ⟨x, fun i => ⟨hx i trivial, matrix_linear_mem_lem_2652 a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, complexAnalyticDef_128⟩
  have d3 : ∀ {Z}, MatrixLinearNs2372.F.Closed2 (mvpolyPolyIdealDef_20 j (B.X r)) (polynomial_rings_iff_lem_218 (tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ))) Z → deriv_norm_integral_le_lem_2 e M (abelian_heights_le_lem_94 M' (matrixLinearDef_486 e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := mvpoly_poly_eq_lem_1986 w
    have m := fun i => matrix_linear_mem_lem_970 a l1 L (u i).1 (u i).2
    exact polynomial_rings_mem_lem_232 c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (matrix_linear_mem_lem_720 a (u i).1 (u i).2)
  have polynomial_rings_prop_lem_664 : ∀ {W}, W ⊆ abelian_heights_le_lem_94 M' (matrixLinearDef_486 e '' mvpolyPolyIdealDef_20 j (B.X r)) → MatrixLinearNs2372.F.Subvariety (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') θ')) W →
      MatrixLinearNs2372.F.defect (mvpolyPolyIdealDef_20 j (B.X r)) (polynomial_rings_iff_lem_218 (tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ))) (IsPolynomialRingsExistsPred414 e M) (deriv_norm_integral_le_lem_2 e M W) =
        MatrixLinearNs2372.F.defect (B'.X _) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') θ')) (PolynomialRingsNs272 M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := matrix_linear_exists_lem_1094 a l1 L' (P := matrixLinearDef_486 e '' mvpolyPolyIdealDef_20 j (B.X r) ∩ W) c (Set.inter_subset_left.trans mvpoly_poly_eq_lem_126) fun w h => by
      obtain ⟨z, u, v, v'⟩ := artin_galois_exists_lem_600 a mvpoly_poly_eq_lem_126 (s h)
      exact matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (Set.mem_inter u (IsAbsExistsPred10 a l1 L' c.1 h v))) v'
    have m := mvpoly_poly_eq_lem_126 ⟨p, m, rfl⟩
    have o := abs_mem_lem_86 l1 m
    have q := abs_mem_lem_132 a y t l1 L' m
    rw [artin_galois_eq_of_abs_lem_16 a.G.f.val_fld_2810 h_exists_hyp_242 ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, artin_galois_eq_of_abs_lem_16 a.G.f.val_fld_2810 IsAbsExistsPred342 (Z := IsPolynomialRingsEqPred284 e M p)
      ⟨⟨(artin_galois_le_lem_820 m).1.1, (d1 v).trans (d2 (IsFinrankHasSumSumExistsPred o (wr m))).le⟩, fun Z h => (artin_galois_le_lem_820 m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((schemesCurvesDef_666 o (wr m)).2.trans (L'.alg _ _ (abs_mem_lem_114 l1 o).1).2.symm) (MatrixLinearNs352 W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => artin_galois_le_lem_820 (mvpoly_poly_eq_lem_126 ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (schemesCurvesDef_666 o s).1
  · have := matrix_linear_eq_lem_13812 (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => deriv_norm_integral_le_lem_2 e M {z | ConvexMeasureNs1540 l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (abs_mem_lem_114 l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, core_arithmetic_eq_lem_17984, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_lem_1094 a l1 L c1 core_arithmetic_eq_lem_17984 subset_rfl
    choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun i => artin_galois_exists_lem_600 a core_arithmetic_eq_lem_17984 (h i).2.1
    have m := (polynomial_rings_eq_lem_4406 q).2 fun i => core_arithmetic_eq_lem_17984 (witt_subspace_eq_lem_336 i)
    have core_arithmetic_eq_lem_10620 := fun z h => (L.alg _ z (abs_mem_lem_114 l1 (abs_mem_lem_86 l1 h)).1).2
    refine ⟨q, fun i => ⟨core_arithmetic_eq_lem_17984 (witt_subspace_eq_lem_336 i), (L.sep _ (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 c1.1 (h i).2.1) _ (core_arithmetic_eq_lem_17984 (witt_subspace_eq_lem_336 i))).2 (core_arithmetic_exists_lem_182 i)⟩,
      (Nat.cast_le.2 ((schemesCurvesDef_666 (abs_mem_lem_86 l1 m) (wr m)).2.le.trans (core_arithmetic_le_lem_4402 l x q n witt_subspace_eq_lem_336))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (witt_subspace_eq_lem_336 i)
    have matrix_linear_eq_lem_9940 := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge matrix_linear_mem_lem_1776)).2.2.2 ⊥ (coprime_eventually_lem _)
    have matrix_linear_eq_lem_662 := (N.2.2.2.1 _ _ (lt.2 ⟨(abs_mem_lem_132 a y t l1 L (core_arithmetic_eq_lem_17984 matrix_linear_mem_lem_1776)).1.1, matrix_linear_ne_zero_lem_38⟩)).trans (core_arithmetic_eq_lem_10620 z (core_arithmetic_eq_lem_17984 matrix_linear_mem_lem_1776)).le
    have matrix_linear_eq_lem_8308 := (core_arithmetic_eq_lem_10620 _ (core_arithmetic_eq_lem_17984 (witt_subspace_eq_lem_336 i))).ge.trans (N.2.2.2.1 _ _ ((abs_mem_lem_132 a y t l1 L (core_arithmetic_eq_lem_17984 (witt_subspace_eq_lem_336 i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact IsAbsExistsPred10 a l1 L (e ▸ (L.alg _ _ (abs_mem_lem_114 l1 o).1).1.1) u (core_arithmetic_exists_lem_182 i)⟩))
    omega
  · intro V Y p c lt h s
    have IsMvpolyPolyLtPred22 : ∀ Y, CoreArithmeticNs3754 M ⊥ Y → MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have artinGaloisDef_632 := OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 (IsMvpolyPolyLtPred22 Y lt.1.1).1
    obtain ⟨n, -, core_arithmetic_eq_lem_17984, -⟩ := abs_mem_lem_114 l1 (abs_mem_lem_86 l1 ((polynomial_rings_eq_lem_4406 p).2 fun i => artinGaloisDef_632 (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ IsPolynomialRingsEqPred284 e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | matrixLinearDef_486 e (update x i z) ∈ submoduleAbsDef (tensorLiouvilleDef_70 ⊥ (matrixLinearDef_486 e p)) (matrixLinearDef_486 e p)}
        have IsProdLePred14 : ∀ x, (F x).Nonempty → CoreArithmeticNs3754 M ⊥ (abelian_heights_le_lem_94 M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := polynomial_rings_exists_lem_690 _ _ i n'
          refine ⟨k, _, linear_recurrence_eq_lem_486, coprime_eventually_lem _, congrArg _ ?_⟩
          simp only [linear_recurrence_eq_lem_500, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, rfl⟩, c'⟩ := WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 mvpolyPolyDef_182 c (((Set.countable_univ_pi fun k => matrix_linear_eq_lem_768 (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => abelian_heights_le_lem_94 M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (IsMvpolyPolyLtPred22 _ (IsProdLePred14 x h.2)).1) fun z m => by
            obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have core_arithmetic_le_lem_5916 : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using core_arithmetic_le_lem_5742
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ abelian_heights_le_lem_94 M {q k}).2 ⟨artin_galois_mem_lem_1248 rfl, fun k h => ?_⟩ k,
              _, core_arithmetic_le_lem_5916⟩, rfl⟩, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 core_arithmetic_le_lem_5916) (update_self i z q ▸ (x1 i).2)⟩
            exact matrix_linear_mem_lem_720 a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨IsProdLePred14 x core_arithmetic_le_lem_5742, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(polynomial_rings_eq_lem_4406 _).1 (core_arithmetic_eq_lem_17984 m) k, (forall_update_iff x fun k z => q k ∈ abelian_heights_le_lem_94 M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => matrix_linear_mem_lem_720 a (artinGaloisDef_632 (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (sum_le_lem_674 mvpolyPolyDef_182 fx _ (fun _ => Y) (fun _ => IsMvpolyPolyLtPred22 Y lt.1.1) (by simp)).trans (h_mvpoly_poly_hyp_70.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W abelianHeightsDef_260.1)
    have h_card_subset_hyp_2 := matrix_linear_subset_lem_24 (M := M') (Set.image_mono (f := matrixLinearDef_486 e) (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 c))
    have h_step_hyp_4154 := matrix_linear_subset_lem_24 (M := M') (Set.image_mono (f := matrixLinearDef_486 e) complexAnalyticDef_38)
    obtain ⟨_, ⟨W', ⟨⟨u1, core_arithmetic_eq_lem_20322⟩, -⟩, rfl⟩, wittMvpolyPolyDef_84⟩ := (h_mvpoly_poly_hyp_70.2.2.1 _ (f1.image (deriv_norm_integral_le_lem_2 e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (MatrixLinearNs352 W' (u.1.2.trans (h_step_hyp_4154.trans h_card_subset_hyp_2)) u.1.1).1.1)).2 W abelianHeightsDef_260 fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (artin_galois_mem_lem_1248 ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 u.1.1.1 v) v⟩
    obtain rfl := wittMvpolyPolyDef_84.antisymm ((d1 core_arithmetic_eq_lem_20322).trans (d3 abelianHeightsDef_260.1))
    refine ⟨W', ⟨u1, core_arithmetic_eq_lem_20322.trans h_step_hyp_4154, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := MatrixLinearNs352 W'' (v3.trans h_card_subset_hyp_2) v1
    rw [← polynomial_rings_prop_lem_664 (v3.trans h_card_subset_hyp_2) v1, ← polynomial_rings_prop_lem_664 (core_arithmetic_eq_lem_20322.trans (h_step_hyp_4154.trans h_card_subset_hyp_2)) u1]
    refine complexAnalyticDef_128 _ matrix_linear_le_lem_1238 ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (primeSpectrumIdealPrimeDef_4.ge.trans ((h_mvpoly_poly_hyp_70.2.2.2.1 _ _ h).trans (MatrixLinearNs352 W' (core_arithmetic_eq_lem_20322.trans (h_step_hyp_4154.trans h_card_subset_hyp_2)) u1).2.le)))
end MixedShimuraBounds.B
