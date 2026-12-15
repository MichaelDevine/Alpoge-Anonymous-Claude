import Proofs.MatrixLinear.JMatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Matrix Metric MvPolynomial
open PureShimura.MatrixLinearNs806.MatrixLinearNs1610 (core_arithmetic_eq_lem_6668 core_arithmetic_exists_lem_1236 core_arithmetic_iff_lem_788 core_arithmetic_mem_lem_536 core_arithmetic_eq_lem_24196)
open MatrixLinearNs2372 (ConvexMeasureNs1122 ComplexAnalyticNs154 IsMvpolyPolyMatrixExistsPred142)
open OptimalSubvarieties (zmodDef_96 subsetEqualIndicator MatrixLinearNs1276 convex_measure_eq_lem_4402 ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264 artin_galois_eq_zero_of_mvpoly_poly_lem_26)
open OptimalSubvarieties.N (artin_galois_subset_lem_16 witt_subspace_mem_lem_272 matrix_linear_eq_lem_3008)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {κ S : Type}

theorem tendsto_exists_of_mono_lem_8 {f : ℂ → κ → ℂ} {m n : ℕ} (h : IsMvpolyPolyMatrixExistsPred142 m f) (u : m ≤ n) : IsMvpolyPolyMatrixExistsPred142 n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem mvpoly_poly_card_le_lem_4 : Countable (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n) :=
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (CoreArithmeticNs1920 B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (matrixLinearDef_768 B.D.n) := Units.val_injective.countable
  inferInstance
def CoreArithmeticNs816 (Θ : B.P r → κ → ℂ) (𝔲 : OptimalSubvarieties.Sub r) (PP : Finset (matrixLinearDef_768 B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, ConvexMeasureNs1340 PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, ArtinGaloisNs1668 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 𝔲 (x 0)) (x 0)) fun t => diff_deriv_eq_lem (x t)
theorem ConvexMeasureNs1340.convex_measure_mem_lem_12 {PP c} {p : B.P r} (h : ConvexMeasureNs1340 PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {PP : Finset (matrixLinearDef_768 B.D.n)} {c : ℝ}
include a l1 IsMatrixSumEqPred2
theorem polynomial_rings_exists_of_abs_lem_2 {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → CoreArithmeticNs3552 Θ β δ ε {p | ConvexMeasureNs1340 PP c p}) :
    CoreArithmeticNs816 Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, ConvexMeasureNs1540 l p ∧ MatrixLinearNs466 l N ∧ submoduleAbsDef l p ⊆ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, mvpoly_poly_eq_lem_1986 p m, polynomial_rings_eq_lem_4406 p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := ((L _ _).2 ((L _ _).1 (mvpoly_poly_eq_lem_1986 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => core_arithmetic_eq_lem_20322 t w ⟨P, v⟩, fun k v w => tendsto_exists_of_mono_lem_8 (wittMvpolyPolyDef_84 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, matrix_linear_le_lem_1238⟩ := And.intro (matrix_linear_eq_lem_10312 a v polynomial_rings_not_lem_24) (matrix_linear_eq_lem_10312 a v ((L _ _).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 _ (hF _ m).1.convex_measure_mem_lem_12).1).1)
  refine polynomial_rings_le_lem_1016 l1 v1 v3 ?_
  rw [v2, matrix_linear_le_lem_1238, convexMeasureDef_106, ← statement_type_bridge a l1 IsMatrixSumEqPred2 (hF _ m').1.convex_measure_mem_lem_12 (polynomial_rings_eq_lem_3516 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (polynomial_rings_eq_lem_3516 p' m')
omit l1 IsMatrixSumEqPred2
variable {B₂ : CoreArithmeticNs3622 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e) [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝒯 h_step_hyp_59978}
omit a in
theorem polynomial_rings_eq_lem_5250 {s p s' p' : B.P r} (h : combinatoricsGraphDef_306 e s p = combinatoricsGraphDef_306 e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := matrix_linear_eq_lem_12146 (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_iff_lem_662 _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem mvpoly_poly_exists_lem_76 {α : Type} [Fintype α] {η : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r) → α → ℂ} (n1 : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, η T ≠ 0) (s1 : ∀ T ∈ OptimalSubvarieties.absDef_574 g r,
    ∀ T' ∈ OptimalSubvarieties.absDef_574 g r, ConvexMeasureNs1122 (η T) (η T') → ∃ γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, T' = MatrixLinearNs2372.arithmeticAction γ.1 T) (hb : B.D.Base M θ h_step_hyp_59978) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (artin_galois_exists_lem_240 η θ p) P = 0) → ∀ k, eval (artin_galois_exists_lem_240 (coreArithmeticDef_2648 η) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ) (combinatoricsGraphDef_306 e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (artin_galois_exists_lem_240 (coreArithmeticDef_2648 η) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = combinatoricsGraphDef_306 e s' p ∧
        (∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n, matrix_linear_eq_lem_120 γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (artin_galois_exists_lem_240 η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, artin_galois_exists_lem_240 (coreArithmeticDef_2648 η) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ) (combinatoricsGraphDef_306 e s p) (ι i j) =
      artin_galois_exists_lem_240 η θ s i * artin_galois_exists_lem_240 η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [artin_galois_exists_lem_240, combinatoricsGraphDef_306, coreArithmeticDef_2648, matrix_linear_eq_lem_5382, matrix_linear_eq_lem_12758, MatrixLinearNs806.artin_galois_exists_lem_240, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (artin_galois_exists_lem_240 (coreArithmeticDef_2648 η) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ) (combinatoricsGraphDef_306 e s p)) (rename (ι i) P.1) =
      artin_galois_exists_lem_240 η θ s i ^ d P * eval (artin_galois_exists_lem_240 η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show artin_galois_exists_lem_240 (coreArithmeticDef_2648 η) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ) (combinatoricsGraphDef_306 e s p) ∘ ι i = artin_galois_exists_lem_240 η θ s i • artin_galois_exists_lem_240 η θ p from funext (e1 s p i), artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, artin_galois_exists_lem_240 η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (artin_galois_exists_lem_240 η θ s i.1) * X (ι i.2.1 i.2.2) - C (artin_galois_exists_lem_240 η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [artin_galois_exists_lem_240, coreArithmeticDef_2648, combinatoricsGraphDef_306, matrix_linear_eq_lem_5382, matrix_linear_eq_lem_12758, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := abs_exists_lem_418 e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = zmodDef_96 s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, matrix_linear_le_lem_1238⟩, j, primeSpectrumIdealPrimeDef_4⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, artin_galois_exists_lem_240, coreArithmeticDef_2648, Option.elim, if_neg v, one_mul] at this
    simp only [MatrixLinearNs806.artin_galois_exists_lem_240, matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056] at this
    exact mul_ne_zero matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4 this⟩
  obtain ⟨h_step_hyp_39770, h_step_hyp_6034⟩ := ((a.l.val_fld_366 g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (artin_galois_exists_lem_240 _ _ (combinatoricsGraphDef_306 e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, h_eq_hyp_2184⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨h_step_hyp_39770, v2⟩) (n0 (T', y') ⟨h_step_hyp_6034, v3⟩))
  refine ⟨(T, y), ⟨h_step_hyp_39770, v2⟩, (T', y'), ⟨h_step_hyp_6034, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have matrix_linear_le_lem_1238 : artin_galois_exists_lem_240 η θ (T, y) = (artin_galois_exists_lem_240 η θ (T, y) i / artin_galois_exists_lem_240 η θ s i) • artin_galois_exists_lem_240 η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ h_eq_hyp_2184 (by linear_combination this)
    obtain ⟨v6, primeSpectrumIdealPrimeDef_4⟩ := artin_galois_prop_lem_1230 (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [matrix_linear_le_lem_1238, v, zero_smul]; rfl), matrix_linear_le_lem_1238⟩ (n1 _ h_step_hyp_39770)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, h_step_hyp_6034⟩, γ', -, h_eq_hyp_2184⟩ := And.intro (s1 _ hs.1 _ h_step_hyp_39770 v6) ((hb.sep _ hs.2 _ v2).1 primeSpectrumIdealPrimeDef_4)
    exact ⟨(γ, γ'), Prod.ext h_step_hyp_6034.symm h_eq_hyp_2184.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem polynomial_rings_mem_lem_436 {z : ℂ → B₂.P (r + r)} (u : ArtinGaloisNs2220 z) {s p : B.P r} (u0 : z 0 = combinatoricsGraphDef_306 e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = combinatoricsGraphDef_306 e s' p ∧ (∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n, matrix_linear_eq_lem_120 γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = combinatoricsGraphDef_306 e s (x t) ∧ Q (x t)) ∧ ∀ n, IsMvpolyPolyMatrixExistsPred142 n (fun t => diff_deriv_eq_lem (z t)) → IsMvpolyPolyMatrixExistsPred142 n fun t => diff_deriv_eq_lem (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, diff_deriv_eq_lem s i = diff_deriv_eq_lem (combinatoricsGraphDef_306 e s p) (φ i) ∧ diff_deriv_eq_lem p i = diff_deriv_eq_lem (combinatoricsGraphDef_306 e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (convex_measure_eq_lem_4402 g r g r ∘ .inl) (convex_measure_eq_lem_4402 g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (convex_measure_eq_lem_4402 g r g r ∘ .inr) (convex_measure_eq_lem_4402 g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (matrix_linear_eq_lem_5382 s.1 p.1).symm i.1 i.2, congrFun₂ (matrix_linear_eq_lem_12758 s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (core_arithmetic_mem_lem_536 q x₀.ch u.2 v.2) _).trans (core_arithmetic_eq_lem_24196 _ _ (.inl i))).symm,
            ((congrFun (core_arithmetic_mem_lem_536 q x₀.ch u.2 v.2) _).trans (core_arithmetic_eq_lem_24196 _ _ (.inr i))).symm⟩⟩
  choose! w abelianHeightsDef_260 x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, diff_deriv_eq_lem (w t) i = diff_deriv_eq_lem (z t) (φ i) ∧ diff_deriv_eq_lem (x t) i = diff_deriv_eq_lem (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (abelianHeightsDef_260 t m) _ (x1 t m)
  have core_arithmetic_le_lem_3474 : ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (w t) := fun i => (polynomial_rings_mem_lem_400 u _).congr fun t m => (k t m i).1
  have combinatorics_graph_eq_lem_3330 : ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (x t) := fun i => (polynomial_rings_mem_lem_400 u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨matrix_eq_zero_lem_198, h_step_hyp_39832⟩ := polynomial_rings_eq_lem_5250 (u0.symm.trans (d1 0 z0))
  have := mvpoly_poly_card_le_lem_4 (B := B) (r := r)
  have h_eq_hyp_9174 : ∀ t ∈ ball (0 : ℂ) 1, z t = combinatoricsGraphDef_306 e s (x t) := fun t m => by
    rw [d1 t m, polynomial_rings_eq_lem_1026 x₀ (abelianHeightsDef_260 t m) (abelianHeightsDef_260 0 z0) (funext fun i =>
      (Set.countable_range fun γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n => diff_deriv_eq_lem (matrix_linear_eq_lem_120 γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (diff_deriv_eq_lem · i) e)
        ((convex_ball _ _).isPreconnected.image _ (core_arithmetic_le_lem_3474 i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← matrix_eq_zero_lem_198]
  exact ⟨x, ⟨⟨fun i => combinatorics_graph_eq_lem_3330 (.inl i), fun t m => (x1 t m).1⟩, fun i => combinatorics_graph_eq_lem_3330 (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [h_eq_hyp_9174 t m.1, v, h_eq_hyp_9174 0 z0])⟩⟩, h_step_hyp_39832, fun t m => ⟨h_eq_hyp_9174 t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 IsMatrixSumEqPred2
theorem polynomial_rings_eq_of_abs_lem_16 (y₀ : CoreArithmeticStruct132) (two : MeasurableExpNormStruct) (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒯) (hb : B.D.Base M θ h_step_hyp_59978) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      CoreArithmeticNs3552 (artin_galois_exists_lem_240 (coreArithmeticDef_2648 (OptimalSubvarieties.co M)) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ)) β δ ε {z | ∃ s p : B.P r, ConvexMeasureNs1340 PP c s ∧ ConvexMeasureNs1340 PP c p ∧ z = combinatoricsGraphDef_306 e s p}) :
    CoreArithmeticNs816 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) 𝔲 PP c fun (s : {s : B.P r // ConvexMeasureNs1340 PP c s}) => IsMatrixLinearExistsPred64 e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨absDef_436, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := mvpoly_poly_exists_lem_76 a q (fun T h => let ⟨i, u⟩ := (coreArithmeticDef_2492.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) coreArithmeticDef_2492.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F WittSubspaceWeightNs10 hF hc => ?_
  obtain ⟨f₂, f1, f2, linear_recurrence_eq_lem_228⟩ := k s hs.convex_measure_mem_lem_12
  choose! l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using fun p m => (hF p m).2.2.2
  have mvpolyPolyAbsDef_78 : Function.Injective (combinatoricsGraphDef_306 e s) := fun _ _ v => (polynomial_rings_eq_lem_5250 v).2
  obtain ⟨π, e2⟩ := mvpolyPolyAbsDef_78.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h N (F.image (combinatoricsGraphDef_306 e s)) (l ∘ π) f₂ WittSubspaceWeightNs10 f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, mvpoly_poly_eq_lem_1986 p m, polynomial_rings_eq_lem_4406 p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ mvpolyPolyAbsDef_78])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u wittMvpolyPolyDef_84
  obtain ⟨x, x1, rfl, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := polynomial_rings_mem_lem_436 x₀ q u1 u0 fun t w => linear_recurrence_eq_lem_228 _ (matrix_linear_mem_lem_678 u1 t w) (core_arithmetic_eq_lem_20322 t w)
  refine ⟨x, x1, m, fun t w => (core_arithmetic_le_lem_5742 t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (mvpoly_poly_eq_lem_1986 p' m')).2 _).1 u
  obtain ⟨polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (L _ _).1 ad
  obtain ⟨v3, matrix_linear_le_lem_1238⟩ := matrix_linear_eq_lem_10312 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 _ (hF _ m).1.convex_measure_mem_lem_12).1).1
  obtain ⟨⟨k₂, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩, k₃, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := And.intro (absDef_436 s hs.convex_measure_mem_lem_12 k _ v) (absDef_436 s hs.convex_measure_mem_lem_12 _ _ v3)
  obtain ⟨v1, v2⟩ := matrix_linear_eq_lem_10312 a linear_recurrence_eq_lem_486 polynomial_rings_not_lem_24
  refine tendsto_exists_of_mono_lem_8 (core_arithmetic_le_lem_5916 _ (wittMvpolyPolyDef_84 k₂ linear_recurrence_eq_lem_486 fun t o => linear_recurrence_eq_lem_500.ge ⟨_, w t o, (core_arithmetic_le_lem_5742 t o).1.symm⟩)) (Nat.add_le_add_left ((polynomial_rings_le_lem_1016 l1 v1 linear_recurrence_eq_lem_320 ?_).trans linear_recurrence_eq_lem_372.le) 1)
  rw [v2, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844, matrix_linear_le_lem_1238, ← statement_type_bridge a l1 IsMatrixSumEqPred2 (hF _ m').1.convex_measure_mem_lem_12 (polynomial_rings_eq_lem_3516 p' m' _ (hF _ m).1.convex_measure_mem_lem_12 ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, matrix_linear_le_lem_2040, rfl⟩, polynomial_rings_le_lem_1078⟩
  exact ⟨o, ⟨matrix_linear_le_lem_2040, polynomial_rings_eq_lem_3516 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 matrix_linear_le_lem_2040) ((convexMeasureDef_106 _).1 polynomial_rings_le_lem_1078)⟩, rfl⟩
end MixedShimura.J
