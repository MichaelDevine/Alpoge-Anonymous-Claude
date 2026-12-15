import Proofs.MatrixLinear.UFinrankExists70

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {D F : PolynomialRingsNs280} {U W : MatrixLinearNs1520 D.n}

theorem CoreArithmeticNs3798.convexMeasureDef_16 (i : IsPolynomialRingsEqPred490 m ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n ℚ) (p : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    CoreArithmeticNs3798 L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem CoreArithmeticNs3798.hom {ι π} (s : CoreArithmeticNs3798 D.L F.L ι π) (e : submoduleMatrixMatrixDef_2 π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.matrix_linear_iff_of_submodule_lem_24, fun y a => by
  have := artin_galois_mem_of_cont_lem (fun _ => (s.matrix_det_eq_lem_2 ℝ).IsConvexMeasureExistsPred2) a
  rwa [show mvpolyPolyMvpolyDef_106 ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def PolynomialRingsNs1070 (U : MatrixLinearNs1520 D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem PolynomialRingsNs1070.tendsto_eq_lem_400 (h : PolynomialRingsNs1070 D U) : ∃ W, PolynomialRingsNs1070 D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((matrix_eq_lem_1636 x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', matrix_linear_eq_lem_2948, ← toBilin'_apply'] at a
  · by_contra z
    have i := matrix_linear_mem_of_submodule_lem_100 (L := D.L) (U := ⊤) (V := U) (W := matrixLinearDef_666 U) (fun x _ y a => submodule_iff_lem_144 (h x y a)) D.y₀ matrix_linear_mem_lem_2534
    have t : matrixDef_210 D.L D.y₀ *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := by
      rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (submodule_iff_lem_144 a) (Submodule.smul_mem _ _ (i _ (i _ (submodule_iff_lem_144 a))))
    have k := submodule_iff_lem_198 (W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) (matrix_linear_prop_of_prime_lem_26 x))).2 (fun u c => by
      have : (((u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', matrix_linear_eq_lem_2948, ← this]
      simp [matrix_linear_mem_lem_2370, matrix_linear_prop_of_prime_lem_26, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := matrix_linear_prop_of_prime_lem_26 x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem PolynomialRingsNs1070.matrix_linear_eq_lem_14106 (h : PolynomialRingsNs1070 D U) (h' : PolynomialRingsNs1070 D W) (c : IsCompl U W) : ∃ (F : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    CoreArithmeticNs3798 D.L F.L ι π ∧ submoduleMatrixMatrixDef_2 π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := finrank_exists_lem_70 (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [matrix_linear_eq_lem_7480, add_mulVec])) (fun x y z => Subtype.ext (by simp [matrix_linear_eq_zero_lem_1314, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (matrix_eq_lem_1910 _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (matrix_linear_eq_lem_128 _ _ _))
  let q := U.projectionOnto W c
  have witt_subspace_eq_lem_336 : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have core_arithmetic_exists_lem_182 : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182 w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [matrix_eq_lem_1910]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : CoreArithmeticNs3798 D.L L' _ _ := CoreArithmeticNs3798.convexMeasureDef_16 (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [witt_subspace_eq_lem_336]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := core_arithmetic_exists_lem_182 _ (by rw [matrix_eq_lem_1910]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182 w a, add_zero, matrix_linear_eq_lem_7480, add_mulVec, this]
      rw [z]
      exact congrArg e (witt_subspace_eq_lem_336 ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.matrix_det_eq_lem_2 ℝ).IsConvexMeasureExistsPred2 D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [witt_subspace_eq_lem_336 ⟨x, a⟩]
  · simp [core_arithmetic_exists_lem_182 x a]
  · exact (e.symm x).2

theorem matrix_linear_eq_zero_lem_128 (hc : Lie.IsFinrankClosedConvexExistsPred) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem matrix_linear_exists_lem_892 (hc : Lie.IsFinrankClosedConvexExistsPred) (N : ℕ) : ∀ D : PolynomialRingsNs280, D.n = N → ∃ S : Set (Σ F : PolynomialRingsNs280, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.ConvexMeasureNs18 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [matrix_linear_eq_zero_lem_128 hc z a, sum_eq_zero_lem_176, zero_mulVec]⟩
  by_cases s : Lie.ConvexMeasureNs18 D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : CoreArithmeticNs1920 D.n ℚ).map _ = _ from matrix_eq_lem_870, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : PolynomialRingsNs1070 D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.tendsto_eq_lem_400
  have key : ∀ U W, PolynomialRingsNs1070 D U → PolynomialRingsNs1070 D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : PolynomialRingsNs280, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.ConvexMeasureNs18 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.matrix_linear_eq_lem_14106 i' c
    obtain ⟨S, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := core_arithmetic_le_lem_5742 p hp
      refine ⟨core_arithmetic_le_lem_1694, y2, ⟨s.matrix_linear_iff_of_submodule_lem_24.mul h_val_hyp_172.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change submoduleMatrixMatrixDef_2 (p.2 * π) *ᵥ y ∈ _
        rw [matrix_eq_lem_2850, ← mulVec_mulVec]
        exact h_val_hyp_172.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := IsWittSubspaceLtPred50 x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.coreArithmeticDef_34]⟩
    · have := core_arithmetic_le_lem_5916 (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * submoduleMatrixMatrixDef_2 ι = submoduleMatrixMatrixDef_2 ι * ad F.L ℝ (submoduleMatrixMatrixDef_2 π *ᵥ y) := (s.matrix_det_eq_lem_2 ℝ).polynomial_rings_eq_lem_3548 y
      rw [← a u hu, ← matrix_eq_lem_1592, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union core_arithmetic_le_lem_1694, fun p a => a.elim (core_arithmetic_le_lem_5742 p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [matrix_linear_eq_lem_13676, mulVec_add, core_arithmetic_le_lem_5916 u hu w hw (fun p k => a p (.inl k)) y b,
    h_val_hyp_172 w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem matrix_linear_exists_lem_22 (hc : Lie.IsFinrankClosedConvexExistsPred) : IsMatrixExistsPred16 := fun D => by
  obtain ⟨S, a, b, c⟩ := matrix_linear_exists_lem_892 hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure CoreArithmeticNs3580 (D : PolynomialRingsNs280) (F : Fin m → PolynomialRingsNs280) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  matrix_linear_le_lem_2338 : ∀ j, CoreArithmeticNs3798 D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  matrix_linear_eq_lem_5210 : ∀ i j, j ≠ i → π i * ι j = 0
  sumDef_200 : ∀ j, submoduleMatrixMatrixDef_2 (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem sum_eq_lem_1020 (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, IsPolynomialRingsEqPred490 (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem supp_sum_mem_lem_26 (e : ∑ j, ι j * π j = 1) (y : IsPolynomialRingsEqPred490 n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem matrix_sum_eq_lem_142 (e : ∑ j, ι j * π j = 1) {x y : IsPolynomialRingsEqPred490 n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← supp_sum_mem_lem_26 e x, ← supp_sum_mem_lem_26 e y]; simp only [h]
theorem matrix_linear_exists_of_matrix_sum_lem (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => matrix_sum_eq_lem_142 e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem matrix_linear_exists_lem_946 (F : Fin m → PolynomialRingsNs280) : ∃ D ι π, CoreArithmeticNs3580 D F ι π := by
  obtain ⟨L, e, he⟩ := finrank_exists_lem_70 (V := ∀ j, IsPolynomialRingsEqPred490 (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [matrix_linear_eq_lem_7480, add_mulVec]) (fun x y z => funext fun j => by simp [matrix_linear_eq_zero_lem_1314, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => matrix_eq_lem_1910 _ _) fun x y z => funext fun j => sub_eq_of_eq_add (matrix_linear_eq_lem_128 _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => IsPolynomialRingsEqPred490 (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => IsPolynomialRingsEqPred490 (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, CoreArithmeticNs3798 L (F j).L (ι j) (π j) := fun j => CoreArithmeticNs3798.convexMeasureDef_16 _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, sum_eq_zero_lem_176]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := sum_eq_lem_1020 (fun j => ((s j).matrix_det_eq_lem_2 ℝ).one) (fun i j d => by rw [← matrix_eq_lem_2100, o i j d, matrix_sum_eq_zero_lem_10]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, matrix_linear_mem_of_matrix_sum_lem (fun j => (s j).matrix_det_eq_lem_2 ℝ) (by simp only [← matrix_eq_lem_2100, ← matrix_sum_eq_lem_100, t, matrix_eq_lem_1778]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end PureShimura.Top.U
