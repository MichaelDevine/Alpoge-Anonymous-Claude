import Proofs.MatrixLinear.TMatrixLinearLe
import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.MatrixLinear.TMatrixLinearEqPart3
import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622 MixedShimuraBounds MixedShimuraBounds.PolynomialRingsNs882
open PureShimuraBounds (ContainsSpecialLinear A IsArtinGaloisEqPred1512 IsPolynomialRingsExistsPred280)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open OptimalSubvarieties (zmodDef_96 co prod_eq_lem_2)
open OptimalSubvarieties.C (matrix_linear_eq_lem_3008 matrix_linear_eq_lem_12252)
variable {g r M : ℕ}

theorem deg_prod_exists_lem {𝔲 : OptimalSubvarieties.Sub r} (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {c c'} (h : ConvexMeasureNs1122 c c') : ConvexMeasureNs1122 (prod_eq_lem_2 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : prod_eq_lem_2 𝒟.α c' = _) ▸ OptimalSubvarieties.C.matrix_linear_prop_of_deg_lem n h
theorem polynomial_rings_eq_lem_5364 {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : ConvexMeasureNs1122 a a') (p : ConvexMeasureNs1122 (submoduleDef_184 a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := matrix_linear_eq_lem_12252 (polynomial_rings_mem_lem_270 (matrix_linear_eq_lem_3008 h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} {E₂ : PolynomialRingsNs280} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem prod_mem_of_submodule_lem_12 (combinatorics_graph_eq_lem_5482 : MatrixLinearStruct24 e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := core_arithmetic_iff_lem_196 e u
  rwa [core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, ← core_arithmetic_iff_lem_788 combinatorics_graph_eq_lem_5482]
theorem artin_galois_iff_lem_188 (x : CoreArithmeticStruct38) (combinatorics_graph_eq_lem_5482 : MatrixLinearStruct24 e) (abelian_heights_eq_lem_2914 : 3 ∣ M) {𝔲 h_step_hyp_2372 : OptimalSubvarieties.Sub r} (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (h_step_hyp_48896 : OptimalSubvarieties.TensorLiouvilleNs16 g r M h_step_hyp_2372) {𝒮 h_step_hyp_3864}
    (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒮) (h_eq_hyp_3520 : OptimalSubvarieties.DetStruct (g + g) (r + r) M h_step_hyp_3864) {π₁ π₂ : OptimalSubvarieties.tensorLiouvilleDef_74 (g + g) (r + r) M → OptimalSubvarieties.tensorLiouvilleDef_74 g r M}
    (hπ : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, ∀ T' ∈ OptimalSubvarieties.absDef_574 g r, ∀ k, co M (zmodDef_96 T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (mvpoly_poly_ideal_mem_lem_34 : ∀ k k' : OptimalSubvarieties.tensorLiouvilleDef_74 g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 h_step_hyp_59978 h_step_hyp_7054} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' h_step_hyp_59978) (b₂ : B₂.D.Base M Θ h_step_hyp_7054) {𝔥 U} {G : MatrixLinearNs1520 E₂.n} {W}
    (absDef_436 : ∀ (z : B.P r) (z' : B'.P r), ConvexMeasureNs1540 (B := B₂) (𝔥, U) (zmodDef_96 z.1 z'.1, card_abs_prod_le_lem e z.2 z'.2) ↔ CoreArithmeticNs6 B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ ConvexMeasureNs1540 (B := B₂) (𝔥, U) z) (h_iff_hyp_74 : ∀ X, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 X → ∃ T T', X = zmodDef_96 T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin h_step_hyp_48896.n × Fin n' → ℂ)) :
    (∃ z z', CoreArithmeticNs6 B B' e₂ 𝔥 G z z' ∧ ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ z) v.1 ∧ ConvexMeasureNs1122 (artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ abelian_heights_le_lem_94 M W, ConvexMeasureNs1122 (artin_galois_exists_lem_240 (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      IsPolynomialRingsExistsPred280 B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ IsPolynomialRingsExistsPred280 B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ h_step_hyp_48896.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), CoreArithmeticNs6 B B' e₂ 𝔥 G z z' → (z.1 ∈ OptimalSubvarieties.absDef_574 g r ∧ z'.1 ∈ OptimalSubvarieties.absDef_574 g r) ∧ tendstoDef_18 e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(OptimalSubvarieties.LT.CoreArithmeticNs2556.matrix_linear_iff_lem_672 _ _).1 t.1.1, ((B₂.card_prod_le_lem_40.2.1 _ _).1 ((absDef_436 _ _).2 t).2.1).2⟩
  have norm_le_lem_972 : ∀ {κ : Type} (c : κ → ℂ), ConvexMeasureNs1122 c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := polynomial_rings_eq_lem_5364 (deg_prod_exists_lem 𝒟 (norm_le_lem_972 _)) q
    obtain ⟨s', h_step_hyp_57694, q'⟩ := polynomial_rings_eq_lem_5364 (deg_prod_exists_lem h_step_hyp_48896 (norm_le_lem_972 _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (tendstoDef_18 e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(zmodDef_96 z.1 z'.1, card_abs_prod_le_lem e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((absDef_436 _ _).2 t), Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_248 _).symm (WittSubspaceNs26.core_arithmetic_eq_lem_248 _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, h_step_hyp_57694, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨tensorLiouvilleDef_56, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := h_iff_hyp_74 T o.1
  obtain ⟨u, u', rfl⟩ := core_arithmetic_iff_lem_196 e u
  have MatrixLinearSizeNs := (absDef_436 (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ MatrixLinearSizeNs
  replace pa := matrix_linear_eq_lem_12252 (polynomial_rings_mem_lem_270 (((h_eq_hyp_3520.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := OptimalSubvarieties.C.supp_abs_ne_lem h_eq_hyp_3520 o.1.1
  have polynomial_rings_not_lem_24 := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 polynomial_rings_not_lem_24
  have p1 := mvpoly_poly_coeff_ne_zero_lem (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := mvpoly_poly_coeff_ne_zero_lem (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) polynomial_rings_not_lem_24
  rw [show co M (zmodDef_96 T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (coreArithmeticDef_2492.off _ m).2 none
  obtain ⟨i', hi'⟩ := (coreArithmeticDef_2492.off _ m').2 none
  have core_arithmetic_ne_zero_lem_70 := mvpoly_poly_coeff_ne_zero_lem (fun k => mvpoly_poly_ideal_mem_lem_34 k (none, i') (.inr rfl)) hi' p1 (OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 m)
  have matrix_linear_le_lem_512 := mvpoly_poly_coeff_ne_zero_lem (b' := c) (a' := c') (fun k => (mvpoly_poly_ideal_mem_lem_34 (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 m')
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → ConvexMeasureNs1122 (θ u) (θ fun i => v (e (.inl i))) ∧
      ConvexMeasureNs1122 (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (matrix_linear_eq_lem_12252 p2 (matrix_linear_eq_lem_3008 ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (core_arithmetic_iff_lem_34 combinatorics_graph_eq_lem_5482 x.lv abelian_heights_eq_lem_2914 _).1 d
    have := (core_arithmetic_iff_lem_788 combinatorics_graph_eq_lem_5482 _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (prod_mem_of_submodule_lem_12 combinatorics_graph_eq_lem_5482 n).1).2 ⟨ε, d1, by rw [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_6668]⟩, (b'.sep _ this.2 _ (prod_mem_of_submodule_lem_12 combinatorics_graph_eq_lem_5482 n).2).2 ⟨ε', d2, by rw [core_arithmetic_iff_lem_100, core_arithmetic_exists_lem_1236]⟩⟩
  exact ⟨_, _, MatrixLinearSizeNs, (funext q).symm.subst (polynomial_rings_mem_lem_270 (deg_prod_exists_lem 𝒟 core_arithmetic_ne_zero_lem_70) (matrix_linear_eq_lem_12252 (matrix_linear_eventually_of_submodule_lem_4 _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (polynomial_rings_mem_lem_270 (deg_prod_exists_lem h_step_hyp_48896 matrix_linear_le_lem_512) (matrix_linear_eq_lem_12252 (matrix_linear_eventually_of_submodule_lem_4 _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem matrix_linear_eq_zero_of_matrix_lem_102 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (l1 : IsFinrankIffPred4) (go : OptimalSubvarieties.IsMatrixExistsPred246 8) (mu : ArtinGaloisNs298.IsDegExistsPred4) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210)
    (fa : ∀ S, IsPolynomialRingsEqPred S → ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ i : MatrixLinearNs1568 g M, Nonempty (CoreArithmeticNs1898 S i)) : IsCoreArithmeticEqPred1866 := by
  rintro F S polynomialRingsDef_452 ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨scheme_eq_lem_284, polynomialRingsDef_692⟩ h_step_hyp_2372 h_step_hyp_48896 B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ h_step_hyp_30564 ⟨N, matrixLinearDef_216, deriv_norm_integral_le_lem_2⟩ h_iff_hyp_74
  dsimp only at *
  have matrixLinearDef_1292 := polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712
  obtain ⟨abs_lt_lem_418, matrixDef_32, rR, IsMatrixLinearExistsPred124⟩ := ArtinGaloisNs298.CombinatoricsGraphNs938.matrix_linear_mem_of_mvpoly_poly_lem_134 lv scheme_eq_lem_284.1
  replace abs_lt_lem_418 : ContainsSpecialLinear R := abs_lt_lem_418
  have abelian_heights_eq_lem_2914 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, h_step_hyp_24070, t₀⟩ := (em (∃ z z' : _ × _, CoreArithmeticNs6 (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have ArtinGaloisNs2232 : R + R ≤ F R := (PureShimuraBounds.K.polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _).trans ((MixedShimuraBounds.core_arithmetic_le_lem_4240 (by omega) R).trans (matrixLinearDef_1292.le R))
  have a2 := core_arithmetic_le_lem_4074 matrixLinearDef_1292 (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := core_arithmetic_le_lem_5572 matrixLinearDef_1292 (Nat.zero_le 5) _
  have h_eq_hyp_9588 := scheme_eq_lem_284.1.2
  obtain ⟨D₂, e, combinatorics_graph_eq_lem_5482, sd⟩ := pd B.D B'.D R polynomialRingsDef_692.1 sa'.1
  obtain ⟨B₂, rfl, artin_galois_le_lem_2234⟩ := polynomialRingsDef_452.matrix_linear_exists_of_lin_indep_matrix_lem (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, matrix_linear_eq_lem_1834, absDef_436⟩ := matrix_linear_exists_lem_1298 (r := r) a x matrix_linear_le_lem_2338 matrixLinearDef_1292 polynomialRingsDef_452.red combinatorics_graph_eq_lem_5482 p₂ (matrix_linear_le_lem_362 polynomialRingsDef_692 (by omega)) (matrix_linear_le_lem_362 sa' (by omega)) artin_galois_le_lem_2234 (matrix_linear_le_lem_2262 s₂ (by omega)) G
  replace matrix_linear_eq_lem_1834 := matrix_linear_eq_lem_1834 N (by omega) _ (L.abelian_heights_eq_lem_404 t₀.2) deriv_norm_integral_le_lem_2
  replace absDef_436 := absDef_436 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ PureShimuraBounds.IsCombinatoricsGraphLePred60 F R := ((MixedShimuraBounds.core_arithmetic_le_lem_4240 (by omega) _).trans (matrixLinearDef_1292.le _)).trans
    ((core_arithmetic_le_lem_6324 matrixLinearDef_1292 (core_arithmetic_le_lem_6324 matrixLinearDef_1292 (m := 7) le_rfl)).trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (by omega) R))
  generalize F^[5] _ = Y at a7 matrix_linear_eq_lem_1834 fin
  have IsAbsLePred194 := core_arithmetic_le_lem_4074 matrixLinearDef_1292 Y
  have y : ContainsSpecialLinear Y := le_trans abs_lt_lem_418 (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, h_step_hyp_3864, hg₂⟩ := (go (g + g)).convex_measure_eventually_lem_2 M lv
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c 𝒮 hg
  have h_eq_hyp_3520 := a.b.val_fld_5832 _ (r + r) M c₂ h_step_hyp_3864 hg₂
  obtain ⟨π₁, π₂, hπ, mvpoly_poly_ideal_mem_lem_34⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨h_step_hyp_214, d1, d2⟩ := mu _ M c₂ h_step_hyp_3864 hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have matrix_linear_eq_lem_662 := (core_arithmetic_le_lem_354 matrixLinearDef_1292 (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S polynomialRingsDef_452.norm_le_lem_740 _ M lv.convex_measure_eventually_lem_2 ⟨r + r, ⊥, h_step_hyp_214, B₂⟩
  have H := ht _ M lv.convex_measure_eventually_lem_2 _ f₂ Y ⟨⟨⟨scheme_eq_lem_284.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans matrix_linear_eq_lem_662, fun i => (d2 i).trans matrix_linear_eq_lem_662, bot_le⟩,
    matrix_linear_le_lem_362 artin_galois_le_lem_2234 a7⟩ (𝔥, U) _ ((absDef_436 _ _).2 t₀) ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 h_step_hyp_30564 (by omega), matrix_linear_eq_lem_1834⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((absDef_436 _ _).2 t₀)).2
  have MvpolyPolyCardStruct14 : PureShimuraBounds.ConvexMeasureSitesNs M Y := ⟨lv.1, abelian_heights_eq_lem_2914, by omega⟩
  have h_step_hyp_36044 := matrix_linear_le_lem_2262 polynomialRingsDef_692.1 (show R ≤ Y by omega)
  have h_le_hyp_9628 := matrix_linear_le_lem_2262 sa'.1 (show R ≤ Y by omega)
  have artinGaloisDef_678 := matrix_linear_le_lem_2262 artin_galois_le_lem_2234.1 a7
  obtain ⟨α, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_iff_of_submodule_lem_24 (fun i => e (.inl i)) y (fun u h => (prod_mem_of_submodule_lem_12 combinatorics_graph_eq_lem_5482 h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := core_arithmetic_iff_lem_196 e u
    obtain ⟨_, _, rfl⟩ := core_arithmetic_iff_lem_196 e v
    rw [core_arithmetic_eq_lem_24304 combinatorics_graph_eq_lem_5482, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668]
  obtain ⟨α', k1', matrix_linear_eq_lem_1882, h_step_hyp_49152⟩ := matrix_linear_iff_of_submodule_lem_24 (fun i => e (.inr i)) y (fun u h => (prod_mem_of_submodule_lem_12 combinatorics_graph_eq_lem_5482 h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := core_arithmetic_iff_lem_196 e u
    obtain ⟨_, _, rfl⟩ := core_arithmetic_iff_lem_196 e v
    rw [core_arithmetic_eq_lem_24304 combinatorics_graph_eq_lem_5482, core_arithmetic_exists_lem_1236, core_arithmetic_exists_lem_1236, core_arithmetic_exists_lem_1236]
  have CoreArithmeticNs3954 := polynomialRingsDef_452.nm.matrixLinearDef_1292 _ _ α 0 M M Y artinGaloisDef_678 h_step_hyp_36044 MvpolyPolyCardStruct14 MvpolyPolyCardStruct14 linear_recurrence_eq_lem_486 (fun _ => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by decide) y)) linear_recurrence_eq_lem_500
  have G2 := polynomialRingsDef_452.nm.matrixLinearDef_1292 _ _ α' 0 M M Y artinGaloisDef_678 h_le_hyp_9628 MvpolyPolyCardStruct14 MvpolyPolyCardStruct14 k1' (fun _ => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 (le_trans (by decide) y)) matrix_linear_eq_lem_1882
  simp only [linear_recurrence_eq_lem_320, h_step_hyp_49152] at CoreArithmeticNs3954 G2
  have u1 := (MixedShimuraBounds.core_arithmetic_le_lem_4240 (m := 1) (by omega) Y).trans (matrixLinearDef_1292.le Y)
  have := core_arithmetic_exists_of_card_lem_4 (le_trans y IsAbsLePred194.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => h_step_hyp_48896.α i k) ⟨(card_le_lem_444 y (by omega) (by omega) MvpolyPolyCardStruct14.2.2).trans u1,
    (card_le_lem_444 y (by omega) (by omega) MvpolyPolyCardStruct14.2.2).trans u1, scheme_eq_lem_284.2.1.trans (by omega), ft'.2.1.trans (by omega), (polynomialRingsDef_452.nm.nm _ M Y h_step_hyp_36044 MvpolyPolyCardStruct14).r,
    (polynomialRingsDef_452.nm.nm _ M Y h_le_hyp_9628 MvpolyPolyCardStruct14).r, (polynomialRingsDef_452.nm.nm _ M Y artinGaloisDef_678 MvpolyPolyCardStruct14).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((scheme_eq_lem_284.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H CoreArithmeticNs3954 G2
  exact sum_le_lem_438 this fin (artin_galois_iff_lem_188 x combinatorics_graph_eq_lem_5482 abelian_heights_eq_lem_2914 𝒟 h_step_hyp_48896 coreArithmeticDef_2492 h_eq_hyp_3520 hπ mvpoly_poly_ideal_mem_lem_34 ((S.C _).base M lv.1 abelian_heights_eq_lem_2914).1 ((S.C _).base M lv.1 abelian_heights_eq_lem_2914).1
    ((S.C _).base M lv.1 abelian_heights_eq_lem_2914).1 absDef_436 w h_iff_hyp_74)

end MixedShimura.T
