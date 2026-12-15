import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmeticLe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : CombinatoricsGraphNs340 D B T}
local notation "ι" => algebraMap K F
def mvpolyPolyDef_720 (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def measurableDef_2 (δ : F → F) (r : K) (i : Fin 4) : F := mvpolyPolyDef_720 (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def MatrixLinearSizeNs (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ IsMatrixLinearExistsPred212 (a⁻¹ • D) (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m fun i => ι (mvpolyPolyDef_720 1 (b / a) i)) (coreArithmeticDef_26 m (measurableDef_2 δ (b / a))) δ}
    {x | x ∈ IsMatrixLinearExistsPred212 (a⁻¹ • D) (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m fun i => ι (mvpolyPolyDef_720 1 (b / a) i)) (coreArithmeticDef_26 m (measurableDef_2 δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {mvpolyPolyIdealDef_138 D u (fun i => ι (mvpolyPolyDef_720 a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (mvpolyPolyDef_720 a b q.1 - mvpolyPolyDef_720 a b q.2)}
theorem core_arithmetic_eq_lem_22490 (a b : K) (δ : F → F) : (MatrixLinearSizeNs D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem core_arithmetic_eq_lem_3948 (c : K) (g : F) : artinGaloisDef_26 (c • D) g = ι c * artinGaloisDef_26 D g := by
  rw [artinGaloisDef_26, artinGaloisDef_26, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem norm_eq_lem_112 (c : K) (δ q : F → F) (g h : F) : sum_eq_lem_32 (c • D) δ q g h = ι c ^ 2 * sum_eq_lem_32 D δ q g h := by
  simp only [sum_eq_lem_32, core_arithmetic_eq_lem_3948, combinatoricsGraphDef_306, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem core_arithmetic_ne_zero_lem_680 (a b : K) : ∀ i, mvpolyPolyDef_720 (ι a) (ι b) i = ι (mvpolyPolyDef_720 a b i) :=
  card_prod_ne_zero_lem (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem core_arithmetic_exists_lem_906 (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : coreArithmeticDef_730 D u i j = artinGaloisDef_26 D (u i / u j) := (core_arithmetic_eq_zero_lem_898 (hu i) (hu j)).symm
theorem core_arithmetic_exists_lem_844 (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (IsMvpolyPolyCoeffNeZeroPred : ∀ e i j, u i / u j ∈ WittSubspaceNs282 C e) (e : MatrixLinearRingNs4 C) {i j : Fin 4} (c : K)
    (hT : artinGaloisDef_26 D (u i / u j) - ι c ∈ WittSubspaceNs282 C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e (artinGaloisDef_26 D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, -, core_arithmetic_le_lem_4402⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [core_arithmetic_eq_zero_lem_898 (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := core_arithmetic_iff_lem_882 mvpoly_poly_eq_lem_1986 (div_ne_zero (N i) (N j)) (by
      rw [← (core_arithmetic_le_lem_4402 _ (IsMvpolyPolyCoeffNeZeroPred e i j)).1, map_div₀, a, div_self (matrix_linear_iff_lem_1166 _ (N j)).ne', norm_eventually_lem_12])
    have := val_mem_lem_78 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 1 _ k.le
    rw [one_smul] at this
    rw [(core_arithmetic_le_lem_4402 _ hT).1, artinGaloisDef_26, div_eq_mul_inv (D _)]
    exact (abs_iff_lem_166 mvpoly_poly_eq_lem_1986).1 (sub_mem (mul_mem this (complex_analytic_prop_lem_94 k)) (val_mem_lem_46 mvpoly_poly_eq_lem_1986 c))

theorem core_arithmetic_prop_lem_3466 [IsAlgClosed K] [CharZero K] (s : LevelSeven.CoreArithmeticOneNs D u) (f : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ CoreArithmeticNs3660 (a⁻¹ • D) (coreArithmeticDef_26 m u) ∈ B) (hT : ∀ δ q, MatrixLinearSizeNs D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : MatrixLinearRingNs4 C, ConvexMeasureNs1152 u (C.S e.1))
    (core_arithmetic_le_lem_4224 : ∀ e m, CoreArithmeticNs3798 u m (W C e) → ConvexMeasureSitesNs2 u m (W C e)) {L : Γ} (h_eq_hyp_7516 : L ≠ 0) (h_eq_hyp_7246 : IsPolynomialRingsIffPred48 L = 0)
    (hL : ∀ x, CoreArithmeticNs1252 u (C.S x).polynomial_rings_lt_lem_158 → (∀ i j, i ≠ j → (C.S x).polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) = L) ∧
      (C.S x).polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ≤ (C.S x).polynomial_rings_lt_lem_158 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).polynomial_rings_lt_lem_158 (sum_eq_lem_32 D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : MatrixLinearRingNs4 C} {v : Valuation F Γ} (core_arithmetic_eq_lem_15176 : IsCoreArithmeticExistsPred140 (C.S e0.1) (C.q e0.1 e0.2) (WittSubspaceNs282 C e0) e0.2 v) (v0 : v (u 0) < norm_le_lem v u)
    (va : v (u 1) = v (u 3) → v (artinGaloisDef_26 D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (artinGaloisDef_26 D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, CoreArithmeticNs3124 E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = artinGaloisDef_26 D (u i / u j) - ι (mvpolyPolyDef_720 a b i - mvpolyPolyDef_720 a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = mvpolyPolyIdealDef_138 D u (fun i => ι (mvpolyPolyDef_720 a b i)) i j := fun i j => by rw [hp, mvpolyPolyIdealDef_138, core_arithmetic_exists_lem_906 s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ WittSubspaceNs282 C e ∧ u i / u j ∈ WittSubspaceNs282 C e ∧ ι 2 ∈ WittSubspaceNs282 C e ∧ ι (mvpolyPolyDef_720 a b i - mvpolyPolyDef_720 a b j) ∈ WittSubspaceNs282 C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : ArtinGaloisNs452 u C := ⟨s.ne, fun e i j => (tm e i j).2.1, core_arithmetic_le_lem_4224, mv⟩
  have two : ∀ x, (C.S x).polynomial_rings_lt_lem_158 2 = (C.S C.root).polynomial_rings_lt_lem_158 2 := fun x => by
    simpa only [map_ofNat] using val_eq_lem_290 C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (matrix_linear_iff_lem_1166 (C.S C.root).polynomial_rings_lt_lem_158 (two_ne_zero (α := F))).ne'
  have polynomial_rings_exists_lem_684 := fun j => core_arithmetic_eq_lem_512 (j := j) s.ne fun i j => (core_arithmetic_eq_lem_15176.2.2.2.2 _ (N.IsMvpolyPolyCoeffNeZeroPred e0 i j)).2
  have s0 : CoreArithmeticNs3798 u 0 (W C e0) := (combinatorics_graph_le_lem_174 _ _ _).lt_of_ne fun z => v0.ne (polynomial_rings_exists_lem_684 0 z)
  have artin_galois_eq_lem_252 : ConvexMeasureSitesNs2 u 0 v := fun i hi => polynomial_rings_exists_lem_684 i (core_arithmetic_le_lem_4224 e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', mvpolyPolyIdealDef_138, coreArithmeticDef_730]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = artinGaloisDef_1432 D u) →
      ∀ x m, ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158 → (C.S x).polynomial_rings_lt_lem_158 (p (I m) (J m)) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, ConvexMeasureSitesNs2 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact core_arithmetic_exists_lem_844 s.ne (fun i => (hB i).1) N.IsMvpolyPolyCoeffNeZeroPred e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.abs_exists_lem_108 (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 h_eq_hyp_7516)
      (by rw [artin_galois_ne_zero_lem_252 t0 h_eq_hyp_7516, h_eq_hyp_7246, (C.S _).prop_fld_810, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (core_arithmetic_le_lem_4224 e m c)) fun e c => r e 0 (c.IsAnalyticLtPred 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact statement_type_bridge (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).polynomial_rings_lt_lem_158.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176.1 (k e0 0 s0).1 ((core_arithmetic_eq_lem_15176.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show mvpolyPolyDef_720 a b 1 - mvpolyPolyDef_720 a b 3 = a from sub_zero a]; exact va ((artin_galois_eq_lem_252 1 (by decide)).trans (artin_galois_eq_lem_252 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show mvpolyPolyDef_720 a b 2 - mvpolyPolyDef_720 a b 3 = b from sub_zero b]; exact vb ((artin_galois_eq_lem_252 2 (by decide)).trans (artin_galois_eq_lem_252 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = artinGaloisDef_1432 D u := by
    simp only [hp', mvpolyPolyIdealDef_138, artinGaloisDef_1432, ← core_arithmetic_exists_lem_906 s.ne, coreArithmeticDef_730, map_sub, map_zero, mvpolyPolyDef_720,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_step_hyp_1498 : p 2 1 - p 3 0 = artinGaloisDef_1432 D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have witt_subspace_eq_lem_336 := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (card_prod_ne_zero_lem (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have core_arithmetic_exists_lem_182 := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (card_prod_ne_zero_lem (Or.inl rfl) (Or.inr h_step_hyp_1498) (Or.inr h_step_hyp_1498) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u → (C.S x).polynomial_rings_lt_lem_158 (u j) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u →
      (C.S x).polynomial_rings_lt_lem_158 (p i j) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, log_sum_prod_exists_lem⟩ : ∃ m, ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158 ∧ i ≠ m ∧ j ≠ m := by
      rcases core_arithmetic_exists_lem_1122 (C.S x).polynomial_rings_lt_lem_158 u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.IsAnalyticLtPred m, z⟩
      · exact ⟨m, (core_arithmetic_le_lem_4224 ⟨x, (N.derivDef_6 x).some⟩ m (c.deriv_norm_integral_le_lem_2 _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have abelianHeightsDef_526 : ∀ i, (C.S x).polynomial_rings_lt_lem_158 (p i i) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).polynomial_rings_lt_lem_158 (p i j) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L → (C.S x).polynomial_rings_lt_lem_158 (p i k) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L →
        (C.S x).polynomial_rings_lt_lem_158 (p j k) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).polynomial_rings_lt_lem_158.map_sub_le c' c
    have key : ∀ m, ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158 → ∀ i, i ≠ m → (C.S x).polynomial_rings_lt_lem_158 (p (coreArithmeticDef_26 m id 2) i) ≤ (C.S C.root).polynomial_rings_lt_lem_158 2 * L :=
      card_prod_ne_zero_lem (fun o => card_prod_ne_zero_lem (fun z => (z rfl).elim) (fun _ => core_arithmetic_exists_lem_182 x 0 o) (fun _ => abelianHeightsDef_526 2) fun _ => witt_subspace_eq_lem_336 x 0 o)
        (fun o => card_prod_ne_zero_lem (fun _ => core_arithmetic_exists_lem_182 x 1 o) (fun z => (z rfl).elim) (fun _ => tr (witt_subspace_eq_lem_336 x 1 o) (abelianHeightsDef_526 2)) fun _ => abelianHeightsDef_526 3)
        (fun o => card_prod_ne_zero_lem (fun _ => abelianHeightsDef_526 0) (fun _ => tr (witt_subspace_eq_lem_336 x 2 o) (abelianHeightsDef_526 1)) (fun z => (z rfl).elim)
          fun _ => tr (core_arithmetic_exists_lem_182 x 2 o) (abelianHeightsDef_526 3))
        fun o => card_prod_ne_zero_lem (fun _ => witt_subspace_eq_lem_336 x 3 o) (fun _ => abelianHeightsDef_526 1) (fun _ => tr (core_arithmetic_exists_lem_182 x 3 o) (abelianHeightsDef_526 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j log_sum_prod_exists_lem)
  have sz : ∀ x i j, i ≠ j → (C.S x).polynomial_rings_lt_lem_158 (ι (mvpolyPolyDef_720 a b i - mvpolyPolyDef_720 a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.subsetEqualIndicator m)).1 i j c
    have k' := (pp _ i j (N.subsetEqualIndicator m i) (N.subsetEqualIndicator m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 h_eq_hyp_7516) ArtinGaloisNs780.norm_ne_zero_lem_56)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [val_eq_lem_290 C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).polynomial_rings_lt_lem_158.map_eq_of_sub_lt k', k]
  have polynomialRingsDef_692 : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show mvpolyPolyDef_720 a b 1 - mvpolyPolyDef_720 a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero h_eq_hyp_7516 (by rw [← polynomialRingsDef_692 C.root, z]; simp)
  have ta : ∀ i, ι (mvpolyPolyDef_720 1 (b / a) i) = ι a⁻¹ * ι (mvpolyPolyDef_720 a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (card_prod_ne_zero_lem (P := fun i => mvpolyPolyDef_720 1 (b / a) i = a⁻¹ * mvpolyPolyDef_720 a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).polynomial_rings_lt_lem_158 (ι (mvpolyPolyDef_720 1 (b / a) i) - ι (mvpolyPolyDef_720 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, polynomialRingsDef_692, sz x i j c, inv_mul_cancel₀ h_eq_hyp_7516]
  have sum : ∀ x y : K, ι (mvpolyPolyDef_720 x y 0) + ι (mvpolyPolyDef_720 x y 2) = ι (mvpolyPolyDef_720 x y 1) + ι (mvpolyPolyDef_720 x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (mvpolyPolyDef_720 1 (b / a) i), fun i => ι (mvpolyPolyDef_720 (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 matrix_linear_eq_lem_12938 => ?_⟩
  · rw [show (fun i => ι (mvpolyPolyDef_720 (l 1) (l (b / a)) i)) = measurableDef_2 (matrixDef_2 C e) (b / a) from funext fun i => by
      rw [measurableDef_2, matrixDef_2, hl, hl, core_arithmetic_ne_zero_lem_680]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show mvpolyPolyIdealDef_138 (a⁻¹ • D) u (fun i => ι (mvpolyPolyDef_720 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', mvpolyPolyIdealDef_138, coreArithmeticDef_730, core_arithmetic_eq_lem_3948, ta]; ring, map_mul, polynomialRingsDef_692, mul_inv_le_iff₀ (zero_lt_iff.2 h_eq_hyp_7516), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (mvpolyPolyDef_720 1 (b / a) i - mvpolyPolyDef_720 1 (b / a) j)
    have e1 : ι r * ι r = ι (mvpolyPolyDef_720 1 (b / a) i) - ι (mvpolyPolyDef_720 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (mvpolyPolyDef_720 (l 1) (l (b / a)) i - mvpolyPolyDef_720 (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := core_arithmetic_prop_lem_3816 (C.S x) d
    have o : ∀ i, (C.S x).polynomial_rings_lt_lem_158 (ι (mvpolyPolyDef_720 1 (b / a) i)) ≤ (C.S x).polynomial_rings_lt_lem_158 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [mvpolyPolyDef_720]
      · have := un x i 3 c
        rw [show mvpolyPolyDef_720 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).polynomial_rings_lt_lem_158.valuationSubring,
        (C.S x).δ d (ι (mvpolyPolyDef_720 1 (b / a) i)) = ι (mvpolyPolyDef_720 (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine card_prod_ne_zero_lem ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [mvpolyPolyDef_720, mvpoly_poly_tot_deg_le_lem_236 ap]⟩
      have := tot_deg_le_of_mvpoly_poly_lem_84 ap (o 1) (o 2)
      rwa [hl x d (mvpolyPolyDef_720 1 (b / a) 1), hl x d (mvpolyPolyDef_720 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨core_arithmetic_le_lem_1694, _, linear_recurrence_eq_lem_486⟩ := k i
    obtain ⟨y2, _, linear_recurrence_eq_lem_500⟩ := k j
    obtain ⟨h_val_hyp_172, _, linear_recurrence_eq_lem_320⟩ := tot_deg_le_of_mvpoly_poly_lem_84 ap (o i) (o j)
    obtain ⟨IsWittSubspaceLtPred50, _, linear_recurrence_eq_lem_844⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_126 ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).polynomial_rings_lt_lem_158.valuationSubring :=
      (congrArg (C.S x).polynomial_rings_lt_lem_158 e1).trans_le (((C.S x).polynomial_rings_lt_lem_158.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at linear_recurrence_eq_lem_320
    rw [hl x d r] at linear_recurrence_eq_lem_844
    rw [show ι (r * l r - (mvpolyPolyDef_720 (l 1) (l (b / a)) i - mvpolyPolyDef_720 (l 1) (l (b / a)) j) / 2) = core_arithmetic_le_lem_1694 - y2 + h_val_hyp_172 - ι r * ι r * IsWittSubspaceLtPred50 by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (linear_recurrence_eq_lem_320 - linear_recurrence_eq_lem_844 + linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_500) / 2]
    vr
  · rw [norm_eq_lem_112, map_mul, map_pow, polynomialRingsDef_692, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 h_eq_hyp_7516) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 matrix_linear_eq_lem_12938

end Arithmetic2.CoreArithmeticNs862
