import Proofs.MatrixLinear.EAlgClosureLoc10
import Proofs.ArtinGalois.MatrixLinearNs1066MatrixLinear2
import Proofs.MatrixLinear.MatrixLinearNs2288MatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearExists
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLe112

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.MatrixLinearNs2288
open Module Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886

theorem mvpoly_poly_coeff_eq_lem_106 (fib : MvpolyPolyIdealStruct148) (abs_subset_lem : F.IsAbsMemPred16) (pd : ArtinGaloisNs40) (lp : IsMatrixLinearIffPred88) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (sp : IsMvpolyPolyExistsPred266) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (S : WittSubspaceNs1120) : E.IsFinrankExistsPred122 S := by
  intro D D' α h
  have l : D'.submoduleDef_14 0 ≤ ⊥ := sInf_le ⟨(WittSubspaceNs26.submodule_eq_zero_lem_40 (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := MatrixLinearNs1066.finrank_exists_lem_2 (z := 0) fib abs_subset_lem pd lp complex_analytic_eq_lem_166 sp mvpoly_poly_le_of_submodule_lem (S.C D) (S.C D') h.1 ⟨by rw [sum_eq_zero_lem_176, Matrix.zero_mul],
    submodule_exists_lem_18.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, matrix_linear_eq_lem_12938, -, s, s0, combinatoricsGraphDef_634⟩ := hc y k η a b
  rw [add_zero] at matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), matrix_linear_eq_lem_12938, by positivity, s, s0, fun i => ⟨(combinatoricsGraphDef_634 i).1, (combinatoricsGraphDef_634 i).2.1,
    fun σ => ((combinatoricsGraphDef_634 i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem artin_galois_eq_lem_4340 (t : D.CoreArithmeticNs236 U y) (k : ∀ w ∈ matrixLinearDef_666 U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (WittSubspaceNs26.submodule_eq_zero_lem_40 t.1.1).2.1 fun w hw => by
    have := matrix_linear_eq_lem_10982 t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem mvpolyPolyIdealDef_2 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : IsMvpolyPolyExistsPred266) (h : Minimal (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U) {V : MatrixLinearNs1520 D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := matrix_linear_mem_of_submodule_lem_100 (L := D.L) (W := matrixLinearDef_666 V) fun x a v b => submodule_iff_lem_144 (id x a v b)
  have n : D.ArtinGaloisNs1668 V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U y t.1).2.2.1
    have := matrix_linear_iff_lem_1038.1 a2 _ (submodule_iff_lem_144 (le b))
    rw [matrix_eq_lem_1910, neg_eq_zero, matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (submodule_iff_lem_144 b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (val_fld_3346 D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((val_fld_3436 D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : matrixLinearDef_666 V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := finrank_eq_lem_152 a2.1
    rw [show matrixLinearDef_666 (⊥ : MatrixLinearNs1520 D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => ArtinGaloisNs2422.submodule_eq_zero_lem_6 a.1, finrank_bot] at this
    rw [finrank_eq_lem_152 n]
    omega)
  have k : ∀ v ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨matrix_linear_mem_of_submodule_lem_232 n.2.2 v a, v, rfl⟩
  have c : U ≤ D.cen V := t.2 _ (core_arithmetic_le_lem_6338 D V y n).2.2.2.1.2.1 fun w a => matrix_linear_iff_lem_1038.2 fun v b => by
    have j := matrix_linear_eq_lem_128 (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [matrix_linear_eq_lem_10982 t.1.1 a.2, k v b, sum_eq_zero_lem_176, zero_mulVec, zero_add, matrix_eq_lem_1910 v, mulVec_neg, k _ (ir _ (matrix_linear_mem_of_submodule_lem_232 t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := matrix_linear_eq_zero_lem_512 sp t.1 ((val_fld_3346 D U y).2 t).2.1 (submodule_iff_lem_144 (le a)) (submodule_iff_lem_144 (matrix_linear_iff_lem_1120.2 fun x b => by
    rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem card_le_of_mvpoly_poly_lem_20 : {x | ∃ β : CombinatoricsGraphNs978 D.n D₁.n ℚ, β.rank = D₁.n ∧ PolynomialRingsNs756 D₁ D ⊤ β x y}.Countable := by
  have : Countable (CombinatoricsGraphNs978 D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (matrix_linear_eq_zero_lem_210 D₁.mem (ext_iff_mulVec.2 fun v => (matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun z _ => ?_) v matrix_linear_mem_lem_2534).trans
    (zero_mulVec v).symm))
  rw [matrix_linear_eq_lem_7996, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact inj_eq_zero_lem_12 r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem matrix_linear_mem_lem_14 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) {T₁ : MatrixLinearNs1490 D₁} {T : MatrixLinearNs1490 D} (p : Pair T₁ T)
    {φ : CombinatoricsGraphNs978 D.n D₁.n ℤ} {y₁ σ u u₁} (matrix_linear_iff_lem_120 : PolynomialRingsNs756 D₁ D ⊤ (matrixMatrixDef_106 φ) y₁ y) (m₁ : T₁.SchemesCurvesNs244 σ y₁ y₁ u₁) (m : T.SchemesCurvesNs244 σ y y u) (N : ℕ)
    (hN : 0 < N) : MatrixLinearNs774 N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, combinatorics_graph_eq_lem_5482, tensorLiouvilleDef_126, co⟩ := p
  obtain ⟨G, matrixLinearDef_1292⟩ := (complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).1 ⊤ (matrixMatrixDef_106 φ)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_prop_lem_760 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 co ((tensorLiouvilleDef_126 σ _ _ fun N => matrixLinearDef_486 e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => artin_galois_eq_lem_6518⟩) ((((complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).2.2 _ _ G matrixLinearDef_1292).2.2 _ _).2 matrix_linear_iff_lem_120) N hN (card_abs_prod_le_lem e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((matrixLinearDef_1292 _).2 ⟨submoduleDef_248 (Pi.single j 1), trivial, by
      rw [← matrix_linear_eq_of_matrix_lem_974]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [card_abs_prod_le_lem, submoduleDef_248]⟩)
  obtain ⟨x, -, hx⟩ := (matrixLinearDef_1292 _).1 mvpoly_poly_eq_lem_1986
  obtain rfl : submoduleDef_248 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [card_abs_prod_le_lem])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← matrix_linear_eq_of_matrix_lem_974]; simp [card_abs_prod_le_lem, submoduleDef_248]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using polynomial_rings_eq_lem_4406 (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using polynomial_rings_eq_lem_4406 (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem artin_galois_prop_lem_296 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : IsMvpolyPolyExistsPred266) (m0 : MatrixLinearNs14) (k : K) (abs_exists_lem_148 : IsMatrixLinearExistsPred630)
    (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (pc : TensorLiouvilleNs122) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (matrixLinearDef_1292 : IsFinrankExistsPred54) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (S : WittSubspaceNs1120) : E.IsMatrixIffPred4 S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := artin_galois_eq_lem_9060 core_arithmetic_le_lem_6338 sp t.1 ((val_fld_3346 D U y).2 t).2.1
  have iq := matrix_linear_eq_zero_of_inj_lem_4 inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have matrix_linear_le_of_matrix_lem_2 : ∀ x x', matrixMatrixDef_106 φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (matrixMatrixDef_106 φ *ᵥ x) *ᵥ matrixMatrixDef_106 φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, matrix_linear_eq_lem_1280 hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ v = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, ← matrix_linear_eq_lem_1280 hom] at z
    rw [submodule_matrix_iff_lem_26, mulVec_mulVec, z, mulVec_mulVec]
  have polynomial_rings_eq_lem := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have combinatoricsGraphDef_120 := matrix_linear_eq_lem_5110 la
  have matrix_linear_iff_lem_120 : PolynomialRingsNs756 D₁ D ⊤ (matrixMatrixDef_106 φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => matrix_linear_le_of_matrix_lem_2 x x', by
      rw [← matrix_eq_lem_1592, e]⟩⟩
    refine (polynomial_rings_eq_lem ((combinatoricsGraphDef_120.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, matrix_linear_le_of_matrix_lem_2 x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [combinatoricsGraphDef_120, submodule_mem_lem_98] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 t.1.1 d, mulVecLin_apply, e, e, submodule_mem_lem_98]
      exact ⟨_, b ⟨matrix_linear_mem_lem_2534, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (artin_galois_eq_lem_4340 t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [combinatoricsGraphDef_120, submodule_mem_lem_98] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero]
  · refine (mvpolyPolyIdealDef_2 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 sp h (V := V.map (matrixMatrixDef_106 φ).mulVecLin) ((Submodule.map_mono le_top).trans combinatoricsGraphDef_120.ge) ?_).imp
      (fun b => polynomial_rings_eq_lem (b.trans (Submodule.map_bot _).symm)) fun b => polynomial_rings_eq_lem (b.trans combinatoricsGraphDef_120)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := combinatoricsGraphDef_120.le c
    exact ⟨_, a x v d, matrix_linear_le_of_matrix_lem_2 x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have matrix_linear_le_lem_842 := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => artin_galois_iff_lem_484.1 (ideal_mem_lem_20 ((artinGaloisDef_260 _ artin_galois_eq_lem_7014).2.1 _
      (((card_le_of_mvpoly_poly_lem_20 (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (matrix_linear_lt_lem_352 D C k₀ y hk).2.1 σ fun a b => s a (artin_galois_iff_lem_484.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (artin_galois_iff_lem_484.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, ⟨d, A, B, d0, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩, -⟩ := matrixLinearDef_1292 D₁ D (matrixLinearDef_1564 C₁) (matrixLinearDef_1564 C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) matrix_linear_iff_lem_120 m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (polynomial_rings_eq_lem_4406.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (matrixLinearDef_1564 C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y u m).1
    refine ⟨x, ⟨β, ((abs_exists_lem_148 D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), mvpoly_poly_eq_lem_1986⟩,
      (core_arithmetic_eq_lem_20128 (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := core_arithmetic_le_lem_4402 N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => matrix_linear_mem_lem_14 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 (pc _ _ C₁ C) matrix_linear_iff_lem_120 m₁ m⟩

end PureShimura.Top.MatrixLinearNs2288
