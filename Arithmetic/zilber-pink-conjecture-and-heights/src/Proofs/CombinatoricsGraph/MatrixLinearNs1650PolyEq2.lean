module
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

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
  convex_measure_eq_zero_lem_840 fun _ _ => CoreArithmeticNs3666.zero_smul' _

theorem core_arithmetic_eq_of_zmod_lem_86 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : towerBound → ZMod (p ^ n)) :
    S.poly_eq_lem_2 γ n (t • a) E = t • S.poly_eq_lem_2 γ n a E := by
  rw [poly_eq_lem_2, poly_eq_lem_2, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem zmod_eq_lem_256 (hγ : CombinatoricsGraphNs812 p γ) {j : ℕ} (hj : j ≤ n) (E : towerBound → ZMod (p ^ n)) :
    Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem witt_prop_of_coeff_lem (hγ : CombinatoricsGraphNs812 p γ) (t : ℝ≥0) (j : Fin n) (E : towerBound → ZMod (p ^ n)) :
    Cone (S.complex_analytic_eq_lem_98 n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.zmod_eq_lem_256 hγ j.2 E)

theorem core_arithmetic_eq_of_zmod_lem (E : towerBound → ZMod (p ^ n)) : Cone (S.complex_analytic_eq_lem_98 n E) (IsMvpolyPolyIdealEqZeroPred12 W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem core_arithmetic_eq_lem_3954 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a : Fin n → ℝ≥0) :
    Cone (S.complex_analytic_eq_lem_98 n E) (S.poly_eq_lem_2 γ n a E) :=
  (S.abs_prop_lem_10 hE).1.core_arithmetic_mem_lem_430 fun j _ => S.witt_prop_of_coeff_lem hγ (a j) j E

theorem core_arithmetic_eq_lem_24700 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a b : Fin n → ℝ≥0) :
    S.poly_eq_lem_2 γ n (a + b) E = S.poly_eq_lem_2 γ n a E ⊞₂ S.poly_eq_lem_2 γ n b E := by
  have flat := (S.abs_prop_lem_10 (n := n) hE).1
  have m := fun c j => S.witt_prop_of_coeff_lem hγ c j E
  rw [poly_eq_lem_2, poly_eq_lem_2, poly_eq_lem_2, ← flat.convex_measure_eq_lem_5844 (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine convex_measure_eq_lem_5068 fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem core_arithmetic_eq_lem_2704 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.poly_eq_lem_2 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.abs_prop_lem_10 hE).1.convex_measure_eq_lem_1656 (Finset.mem_univ j) (S.witt_prop_of_coeff_lem hγ _ j E) fun j' _ e => by
    rw [ha j' e, CoreArithmeticNs3666.zero_smul']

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
  rw [convex_measure_eq_lem_500, poly_eq_lem_2, (S.abs_prop_lem_10 hE).1.abs_sum_le_lem_160 (S.core_arithmetic_eq_of_zmod_lem E) fun j _ => S.witt_prop_of_coeff_lem hγ (a j) j E,
    Heights.mass_2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convex_measure_eq_lem_5064, S.convex_measure_eq_lem_2468 hγ j.2 hE]
  push_cast
  ring

theorem core_arithmetic_prop_lem_2082 (hγ : CombinatoricsGraphNs812 p γ) (a : Fin n → ℝ≥0) : ConvexMeasureStruct116 (S.poly_eq_lem_2 γ n a) where
  eqv g E hE := by
    rw [poly_eq_lem_2, poly_eq_lem_2, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun j _ => ((S.convex_measure_le_lem_3974 hγ j.2).eqv.smul (a j)) g E hE
  coreArithmeticDef_824 E hE := ((S.abs_prop_lem_10 hE).2 _ (S.core_arithmetic_eq_lem_3954 hγ hE a)).1

theorem core_arithmetic_eq_of_zmod_lem_52 (hγ : CombinatoricsGraphNs812 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    S.poly_eq_lem_2 γ n a (fun ω => β * E ω) = S.poly_eq_lem_2 γ n a E := by
  simp only [poly_eq_lem_2]
  exact convex_measure_eq_lem_5068 fun j _ => by rw [S.convex_measure_eq_of_zmod_lem_152 hγ j.2 β hE]

private theorem convex_measure_eq_lem_5384 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.complex_analytic_eq_lem_98 n E) x) (hx' : Cone (S.complex_analytic_eq_lem_98 n E) x') (hy : Cone (S.complex_analytic_eq_lem_98 n E') y)
    (hy' : Cone (S.complex_analytic_eq_lem_98 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  have c := (S.abs_prop_lem_10 h₁).2
  have c' := (S.abs_prop_lem_10 h₂).2
  exact (convex_measure_eq_lem_7626 ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem convex_measure_le_lem_3572 (hγ : CombinatoricsGraphNs812 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b))
    (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n a') (S.poly_eq_lem_2 γ n b')) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n (a + a')) (S.poly_eq_lem_2 γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  have hs := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE χ
  have h₃ := (convex_measure_iff_lem_102.1 hs).1
  have m := fun {E : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 E) => S.core_arithmetic_eq_lem_3954 hγ h
  rw [S.core_arithmetic_eq_lem_24700 hγ h₃ a a', S.core_arithmetic_eq_lem_24700 hγ h₂ b b', S.core_arithmetic_eq_lem_24700 hγ h₁ a a',
    S.convex_measure_eq_lem_5384 hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.convex_measure_eq_lem_5384 hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem core_arithmetic_prop_of_zmod_lem_46 (hγ : CombinatoricsGraphNs812 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, Heights.core_arithmetic_eq_of_matrix_lem_476 a m ≤ Heights.core_arithmetic_eq_of_matrix_lem_476 b m) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    CoreArithmeticNs2898.PolynomialRingsNs1658 χ (S.poly_eq_lem_2 γ n fun j => A ((), j)) (S.poly_eq_lem_2 γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, MatrixLinearNs1134 E →
      S.poly_eq_lem_2 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.core_arithmetic_eq_lem_2704 hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact CoreArithmeticNs2898.combinatorics_graph_prop_lem_924 (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.convex_measure_le_lem_3572 hγ s s')
    (fun B E E' _ => by
      change S.poly_eq_lem_2 γ n 0 _ ⊞₂ _ = S.poly_eq_lem_2 γ n 0 _ ⊞₂ _
      rw [S.complex_analytic_eq_zero_of_diff_lem, S.complex_analytic_eq_zero_of_diff_lem])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem sum_eq_lem_508 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.poly_eq_lem_2 γ n a) fun E => (lam * ∑ j, a j) • IsMvpolyPolyIdealEqZeroPred12 W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.complex_analytic_eq_zero_of_diff_lem, S.complex_analytic_eq_zero_of_diff_lem]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, Heights.core_arithmetic_eq_of_matrix_lem_476 a m ≤ Heights.core_arithmetic_eq_of_matrix_lem_476 b m := fun m => by
    unfold Heights.core_arithmetic_eq_of_matrix_lem_476
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.poly_eq_lem_2 γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    CoreArithmeticNs2898.zmod_iff_lem_88.1 ((S.core_arithmetic_prop_of_zmod_lem_46 hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.core_arithmetic_eq_lem_2704 hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have convex_measure_eq_lem_1910 : ConvexMeasureStruct116 fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.convex_measure_le_lem_3974 hγ le_rfl).eqv.smul c,
      fun E hE => ((S.abs_prop_lem_10 hE).2 _ (.smul c (S.zmod_eq_lem_256 hγ le_rfl E))).1⟩
  have hz : (fun E : towerBound → ZMod (p ^ (n + 1)) => (lam * c) • IsMvpolyPolyIdealEqZeroPred12 W E) = fun E => c • lam • IsMvpolyPolyIdealEqZeroPred12 W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact MatrixLinearNs370.Le.trans (S.core_arithmetic_prop_lem_2082 hγ a).eqv convex_measure_eq_lem_1910 ((convex_measure_eq_zero_lem_496.smul lam).smul c) le₁
    (CoreArithmeticNs2898.zmod_iff_lem_88.1 ((CoreArithmeticNs2898.zmod_iff_lem_88.2 (S.convex_measure_eq_lem_6666 hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem core_arithmetic_le_lem_6158 (hγ : CombinatoricsGraphNs812 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20.1]

theorem core_arithmetic_prop_lem_466 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (δ i)) ∧
      MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (S.poly_eq_lem_2 γ n a E) (convexMeasureDef_818 D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = convexMeasureDef_818 D n (low γ j) E
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  have G : CoreArithmeticNs3794 (matrixDerivDef_4 W n E) (convexMeasureDef_666 W n B E) (CoreArithmeticNs2898.IsAbsZmodExistsPred D E) R := by
    refine ⟨matrix_linear_eq_lem_3368, CoreArithmeticNs2898.convex_measure_eq_lem_5932 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact polynomial_rings_prop_lem_2038 δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, core_arithmetic_le_lem_6158 hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.convex_measure_lt_lem_296 hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂zmodDef_38 p =
          if i < min j j' then primeIntegralPrimeDef p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', primeIntegralPrimeDef, lt_min_iff]
      rw [(sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) (core_arithmetic_le_lem_6158 hγ j') 1 hE).2.2,
        D.convex_measure_eq_lem_2316 (by have := S.val_fld_5902; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.poly_eq_lem_2 γ n a E)
      (core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin n => a j • convexMeasureDef_818 D n (low γ (j + 1)) E) :=
    Span.core_arithmetic_prop_lem_1546 fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.abs_le_lem_318 span
  exact ⟨δ, hδ, e ▸ G.abs_eq_lem_1380 span⟩

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
