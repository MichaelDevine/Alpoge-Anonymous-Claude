module
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLt
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart13

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}
namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 D)

def poly_eq_lem_2 (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : ConvexMeasureNs1340 W n := fun E =>
  core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : towerBound → ZMod (p ^ n)}

theorem complex_analytic_eq_zero_of_diff_lem (γ : ℝ → ℝ≥0) (E : towerBound → ZMod (p ^ n)) : S.poly_eq_lem_2 γ n 0 E = 0 :=
  convex_measure_eq_zero_lem_840 fun _ _ => CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _

theorem core_arithmetic_eq_of_zmod_lem_86 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : towerBound → ZMod (p ^ n)) :
    S.poly_eq_lem_2 γ n (t • a) E = t • S.poly_eq_lem_2 γ n a E := by
  rw [poly_eq_lem_2, poly_eq_lem_2, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun j _ => mul_smul _ _ _

theorem zmod_eq_lem_256 (hγ : CombinatoricsGraphNs812 p γ) {j : ℕ} (hj : j ≤ n) (E : towerBound → ZMod (p ^ n)) : Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem witt_prop_of_coeff_lem (hγ : CombinatoricsGraphNs812 p γ) (t : ℝ≥0) (j : Fin n) (E : towerBound → ZMod (p ^ n)) :
    Cone (S.complex_analytic_eq_lem_98 n E) (t • S.G γ n (j + 1) E) := .smul t (S.zmod_eq_lem_256 hγ j.2 E)

theorem core_arithmetic_eq_of_zmod_lem (E : towerBound → ZMod (p ^ n)) : Cone (S.complex_analytic_eq_lem_98 n E) (IsMvpolyPolyIdealEqZeroPred12 W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem core_arithmetic_eq_lem_3954 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a : Fin n → ℝ≥0) : Cone (S.complex_analytic_eq_lem_98 n E) (S.poly_eq_lem_2 γ n a E) :=
  (S.abs_prop_lem_10 hE).1.core_arithmetic_mem_lem_430 fun j _ => S.witt_prop_of_coeff_lem hγ (a j) j E

theorem core_arithmetic_eq_lem_24700 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a b : Fin n → ℝ≥0) :
    S.poly_eq_lem_2 γ n (a + b) E = S.poly_eq_lem_2 γ n a E ⊞₂ S.poly_eq_lem_2 γ n b E := by
  rw [poly_eq_lem_2, poly_eq_lem_2, poly_eq_lem_2, ← (S.abs_prop_lem_10 hE).1.convex_measure_eq_lem_5844 (fun j _ => S.witt_prop_of_coeff_lem hγ (a j) j E)
    fun j _ => S.witt_prop_of_coeff_lem hγ (b j) j E]
  exact convex_measure_eq_lem_5068 fun j _ => (convex_measure_mem_lem_142 _ _ _).symm

theorem core_arithmetic_eq_lem_2704 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.poly_eq_lem_2 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.abs_prop_lem_10 hE).1.convex_measure_eq_lem_1656 (Finset.mem_univ j) (S.witt_prop_of_coeff_lem hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

theorem core_arithmetic_prop_of_sum_lem_28 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hE : MatrixLinearNs1134 E) (a b : Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (S.poly_eq_lem_2 γ n a E) (S.poly_eq_lem_2 γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * primeIntegralPrimeDef p γ γ') * b j' := by
  rw [poly_eq_lem_2, poly_eq_lem_2, (S.abs_prop_lem_10 hE).1.sum_mem_lem_946 (fun j _ => S.witt_prop_of_coeff_lem hγ (a j) j E)
    fun j _ => S.witt_prop_of_coeff_lem hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem core_arithmetic_eq_lem_7536 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a : Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (S.poly_eq_lem_2 γ n a E) (IsMvpolyPolyIdealEqZeroPred12 W E) = Heights.mass_2 n (primeIntegralPrimeDef_2 p γ) a := by
  rw [convex_measure_eq_lem_500, poly_eq_lem_2, (S.abs_prop_lem_10 hE).1.abs_sum_le_lem_160 (S.core_arithmetic_eq_of_zmod_lem E) fun j _ => S.witt_prop_of_coeff_lem hγ (a j) j E, Heights.mass_2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convex_measure_eq_lem_5064, S.convex_measure_eq_lem_2468 hγ j.2 hE]
  push_cast
  ring

theorem core_arithmetic_prop_lem_2082 (hγ : CombinatoricsGraphNs812 p γ) (a : Fin n → ℝ≥0) : ConvexMeasureStruct116 (S.poly_eq_lem_2 γ n a) where
  eqv g E hE := by
    rw [poly_eq_lem_2, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun j _ => by rw [smul_comm, (S.convex_measure_le_lem_3974 hγ j.2).eqv g E hE]
  coreArithmeticDef_824 E hE := ((S.abs_prop_lem_10 hE).2 _ (S.core_arithmetic_eq_lem_3954 hγ hE a)).1

theorem core_arithmetic_eq_of_zmod_lem_52 (hγ : CombinatoricsGraphNs812 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    S.poly_eq_lem_2 γ n a (fun ω => β * E ω) = S.poly_eq_lem_2 γ n a E :=
  convex_measure_eq_lem_5068 fun j _ => by rw [S.convex_measure_eq_of_zmod_lem_152 hγ j.2 β hE]

private theorem convex_measure_eq_lem_5384 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.complex_analytic_eq_lem_98 n E) x) (hx' : Cone (S.complex_analytic_eq_lem_98 n E) x') (hy : Cone (S.complex_analytic_eq_lem_98 n E') y)
    (hy' : Cone (S.complex_analytic_eq_lem_98 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  have sub := (S.abs_prop_lem_10 h₁).2
  have sub' := (S.abs_prop_lem_10 h₂).2
  exact (convex_measure_eq_lem_7626 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem convex_measure_le_lem_3572 (hγ : CombinatoricsGraphNs812 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b)) (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n a') (S.poly_eq_lem_2 γ n b')) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n (a + a')) (S.poly_eq_lem_2 γ n (b + b')) := fun E E' hE => by
  have h_exp_le_hyp_114 := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE χ
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  have h₃ := (convex_measure_iff_lem_102.1 h_exp_le_hyp_114).1
  have m := fun {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) => S.core_arithmetic_eq_lem_3954 hγ hE
  rw [S.core_arithmetic_eq_lem_24700 hγ h₃, S.core_arithmetic_eq_lem_24700 hγ h₁, S.core_arithmetic_eq_lem_24700 hγ h₂, S.convex_measure_eq_lem_5384 h_exp_le_hyp_114 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.convex_measure_eq_lem_5384 hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem core_arithmetic_prop_of_zmod_lem_46 (hγ : CombinatoricsGraphNs812 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, Heights.core_arithmetic_eq_of_matrix_lem_476 a m ≤ Heights.core_arithmetic_eq_of_matrix_lem_476 b m) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b) := by
  have single : ∀ (j : Fin n) t E, MatrixLinearNs1134 E →
      S.poly_eq_lem_2 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.core_arithmetic_eq_lem_2704 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine CoreArithmeticNs2898.combinatorics_graph_prop_lem_924 (ι := Unit) 0
    (P := fun A B => CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n fun k => A ((), k)) (S.poly_eq_lem_2 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.convex_measure_le_lem_3572 hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.complex_analytic_eq_zero_of_diff_lem γ _).trans (S.complex_analytic_eq_zero_of_diff_lem γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem sum_eq_lem_508 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.poly_eq_lem_2 γ n a) fun E => (lam * ∑ j, a j) • IsMvpolyPolyIdealEqZeroPred12 W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [poly_eq_lem_2]
  | succ m =>
    have top : CoreArithmeticNs2898.PolynomialRingsNs1658 1 (S.poly_eq_lem_2 γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.core_arithmetic_prop_of_zmod_lem_46 hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.core_arithmetic_eq_lem_2704 hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have convex_measure_eq_lem_1910 := S.convex_measure_le_lem_3974 hγ (le_refl (m + 1))
    have mid : ConvexMeasureStruct116 fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, convex_measure_eq_lem_1910.eqv g E hE], fun E hE => (convex_measure_eq_lem_1910.coreArithmeticDef_824 E hE).smul _⟩
    have last := (S.convex_measure_eq_lem_6666 hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (CoreArithmeticNs2898.zmod_iff_lem_88.1 top).trans (S.core_arithmetic_prop_lem_2082 hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, convex_measure_eq_zero_lem_496 g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem core_arithmetic_le_lem_6158 (hγ : CombinatoricsGraphNs812 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, CoreArithmeticNs2898.integrable_eq_zero_lem]

include S in
private theorem core_arithmetic_eq_lem_9036 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) {j j' : ℕ} (hj : j ≤ n) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (convexMeasureDef_818 D n (low γ j') E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ := by
  rw [(sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) (core_arithmetic_le_lem_6158 hγ j') 1 hE).2.2, D.convex_measure_eq_lem_2316 (le_trans (by norm_num) S.val_fld_5902),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => primeIntegralPrimeDef p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', primeIntegralPrimeDef]]
  simp

theorem core_arithmetic_prop_lem_466 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (δ i)) ∧ MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (S.poly_eq_lem_2 γ n a E) (convexMeasureDef_818 D n δ E) := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  have G : CoreArithmeticNs3794 (matrixDerivDef_4 W n E) (convexMeasureDef_666 W n B E) (CoreArithmeticNs2898.IsAbsZmodExistsPred D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = convexMeasureDef_818 D n (low γ j) E := by
    refine ⟨matrix_linear_eq_lem_3368, CoreArithmeticNs2898.convex_measure_eq_lem_5932 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact polynomial_rings_prop_lem_2038 δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, core_arithmetic_le_lem_6158 hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.convex_measure_lt_lem_296 hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.core_arithmetic_eq_lem_9036 hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.poly_eq_lem_2 γ n a E) _ :=
    Span.core_arithmetic_prop_lem_1546 fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = convexMeasureDef_818 D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.abs_le_lem_318 span
  exact ⟨δ, hδ, e ▸ G.abs_eq_lem_1380 span⟩

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
