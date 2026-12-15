import Proofs.ConvexMeasure.CoreArithmeticNs3740ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586
import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.ConvexMeasureNs1412
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric

theorem combinatorics_graph_eq_lem_5482 {a T : ℝ} {j : ℕ} (a0 : 0 ≤ a) (h : a ≤ T.exp) (l : j ≤ T) : a ^ j ≤ (T ^ 2).exp := by
  refine (pow_le_pow_left₀ a0 h j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  exact mul_le_mul_of_nonneg_right l ((Nat.cast_nonneg j).trans l)

theorem val_iff_lem_8 {R n c P : ℕ} {A A₁ : ℝ} (r : 8192 ≤ R) (l : n ≤ R) (l' : c ≤ R) (coreArithmeticDef_660 : P = (c + 1) * n)
    (eA : A = 2 ^ n * (4 * c * 4 ^ c + 1) ^ n) (h_step_hyp_34252 : A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial) :
    (1 + 2 * (A * A₁)) * Real.exp c ≤ PureShimuraBounds.MatrixLinearNs310.X 2 R ∧ ((4 * (P + 1) + 2 : ℕ) : ℝ) ≤ PureShimuraBounds.MatrixLinearNs310.X 2 R := by
  have r' : (8192 : ℝ) ≤ R := by exact_mod_cast r
  have n1 : (n : ℝ) ≤ R := Nat.cast_le.2 l
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 l'
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * R ^ 2 := ⟨_, rfl⟩
  have t1 : 16 * (R : ℝ) ≤ T := by nlinarith
  have m1 : ((P + 1 : ℕ) : ℝ) ≤ T := by
    rw [coreArithmeticDef_660]; push_cast; nlinarith [mul_le_mul c1 n1 n0 (c0.trans c1)]
  have ex : ∀ {a T : ℝ}, a ≤ T → a ≤ T.exp := fun {a T} h => by linarith [Real.add_one_le_exp T]
  have t2 : T ≤ T ^ 2 := by nlinarith
  have matrix_linear_le_lem_2088 : 7 * T ^ 2 ≤ Real.exp R := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp R (by linarith) 5)
    rw [hT, le_div_iff₀ (by positivity), show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
    nlinarith [mul_le_mul_of_nonneg_right r' (show 0 ≤ (R : ℝ) ^ 4 by positivity), show 0 ≤ (R : ℝ) ^ 4 by positivity]
  refine ⟨?_, ex (le_trans (by push_cast at m1 ⊢; linarith) matrix_linear_le_lem_2088)⟩
  have u1 := combinatorics_graph_eq_lem_5482 (a := 2) (j := n) (T := T) (by norm_num) (ex (by linarith)) (by linarith)
  have core_arithmetic_eq_lem_20322 := combinatorics_graph_eq_lem_5482 (a := 4 * c * 4 ^ c + 1) (j := n) (T := T) (by positivity) (by
    have a : (4 : ℝ) ^ c ≤ Real.exp (c * 4) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (ex le_rfl) c
    have d : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 * (c : ℝ) + 1) * 4 ^ c := by rw [add_mul, one_mul]; linarith
      _ ≤ Real.exp (4 * c) * Real.exp (c * 4) :=
        mul_le_mul (Real.add_one_le_exp _) a (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith) (by linarith)
  have wittMvpolyPolyDef_84 := combinatorics_graph_eq_lem_5482 (a := 3) (j := P) (T := T) (by norm_num) (ex (by linarith)) (by push_cast at m1; linarith)
  have u4 := combinatorics_graph_eq_lem_5482 (a := 8 * c) (j := P + 1) (T := T) (by positivity) (ex (by linarith)) m1
  have h_lt_hyp_1872 : ((P + 1).factorial : ℝ) ≤ (T ^ 2).exp := le_trans (by exact_mod_cast Nat.factorial_le_pow (P + 1))
    (combinatorics_graph_eq_lem_5482 (a := (P + 1 : ℕ)) (j := P + 1) (by positivity) (ex m1) m1)
  have h_eq_hyp_2792 : Real.exp c ≤ (T ^ 2).exp := Real.exp_le_exp.2 (by linarith)
  have h_le_hyp_13770 : 3 ≤ (T ^ 2).exp := ex (by linarith)
  have h_step_hyp_22606 : (T ^ 2).exp ^ 7 ≤ PureShimuraBounds.MatrixLinearNs310.X 2 R := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by exact_mod_cast matrix_linear_le_lem_2088)
  generalize (T ^ 2).exp = U at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 h_lt_hyp_1872 h_eq_hyp_2792 h_le_hyp_13770 h_step_hyp_22606
  have u0 : 0 ≤ U := by linarith
  have h_le_hyp_15110 : 1 ≤ U ^ 5 := one_le_pow₀ (by linarith)
  calc _ ≤ (U ^ 5 + 2 * (U * U * (U * U * U))) * U := by rw [eA, h_step_hyp_34252]; gcongr
    _ = 3 * U ^ 6 := by ring
    _ ≤ U * U ^ 6 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact h_step_hyp_22606

theorem convex_measure_le_lem_2726 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial ∧
    ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, rfl, fun k hk X hX => ?_⟩
  set N := k / 2
  have h_eq_hyp_1912 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_le_hyp_14672 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := convex_measure_le_lem_1132 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have matrix_linear_eq_zero_lem_508 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_le_hyp_9864 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have matrix_linear_eq_zero_lem_508 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have h_eq_hyp_322 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_eq_hyp_9468 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_step_hyp_61424 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

section
variable (D : PolynomialRingsNs280)
def ConvexMeasureStruct58 : Type := {c : ℕ // 0 < c ∧ PureShimuraBounds.MatrixLinearNs310.ArtinGaloisStruct252 c D}
def IsConvexMeasureLtPred48 (val_fld_2508 : ConvexMeasureStruct58 D) : ℕ := val_fld_2508.1

theorem convex_measure_lt_lem_382 (val_fld_2508 : ConvexMeasureStruct58 D) : 0 < IsConvexMeasureLtPred48 D val_fld_2508 := val_fld_2508.2.1

theorem convex_measure_le_lem_2426 (val_fld_2508 : ConvexMeasureStruct58 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < rho D x y :=
  (val_fld_2508.2.2 x hx y hy).1

theorem convex_measure_le_lem_2620 (val_fld_2508 : ConvexMeasureStruct58 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    rho D x y * (1 + derivDef_10 D y x / IsConvexMeasureLtPred48 D val_fld_2508) ≤ 1 :=
  (val_fld_2508.2.2 x hx y hy).2.1

theorem convex_measure_le_lem_278 (val_fld_2508 : ConvexMeasureStruct58 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ IsConvexMeasureLtPred48 D val_fld_2508 :=
  (val_fld_2508.2.2 x hx y hy).2.2.1

theorem convex_measure_le_lem_1524 (val_fld_2508 : ConvexMeasureStruct58 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ IsConvexMeasureLtPred48 D val_fld_2508 * euclid_norm_eq_lem_8 D y v :=
  (val_fld_2508.2.2 x hx y hy).2.2.2.1 v

theorem abs_le_lem_180 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) (h_le_hyp_3118 : ArtinGaloisStruct496) (h_eq_hyp_2758 : IsPolynomialRingsIffPred) (val_fld_2508 : ConvexMeasureStruct58 D) (h_step_hyp_44724 : IsCardNePred2)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | contDef_20 D g ≤ s} ≤ (⌊(2 * √s / √(r / (IsConvexMeasureLtPred48 D val_fld_2508 * 2 ^ IsConvexMeasureLtPred48 D val_fld_2508 *
      (1 + √s) ^ IsConvexMeasureLtPred48 D val_fld_2508)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | contDef_20 D g ≤ r} := by
  set c := IsConvexMeasureLtPred48 D val_fld_2508 with h_step_hyp_53444
  have hc : 0 < c := convex_measure_lt_lem_382 D val_fld_2508
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_step_hyp_59250
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.exp_norm_exists_lem_6 D.y₀).PosDef := D.mem.2
  have hy0 := convex_measure_mem_lem_120 D
  have hnq := convex_measure_le_lem_1064 D D.mem
  have h_step_hyp_51546 : ∀ v, euclid_norm_eq_lem_8 D D.y₀ (-v) = euclid_norm_eq_lem_8 D D.y₀ v := by intro v; simp [euclid_norm_eq_lem_8, Matrix.mulVec_neg]
  let O : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {x | (∃ h ∈ CoreArithmeticNs4008 D, x = h *ᵥ D.y₀) ∧ euclid_norm_eq_lem_8 D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (IsPolynomialRingsEqPred490 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ euclid_norm_eq_lem_8 D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := h_step_hyp_44724 D.n ((δ ^ 2)⁻¹ • D.exp_norm_exists_lem_6 D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v core_arithmetic_eq_lem_15176
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      refine ⟨?_, ?_⟩
      · have h1 : euclid_norm_eq_lem_8 D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem coeff_ne_zero_of_val_lem hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have h_step_hyp_47996 : ∀ x ∈ O, ∃ x' ∈ F, euclid_norm_eq_lem_8 D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [euclid_norm_eq_lem_8] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' coeff_ne_zero_of_val_lem
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) coeff_ne_zero_of_val_lem
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_step_hyp_51546, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' coeff_ne_zero_of_val_lem
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_eq_hyp_198 : ∀ x' ∈ F, ∃ h ∈ CoreArithmeticNs4008 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_step_hyp_47188 hhx using h_eq_hyp_198
  have hsub : {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ s} ⊆ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_le_hyp_13138 : g ∈ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_step_hyp_6264
      have h_eq_hyp_5250 : x ∈ O := ⟨⟨of g, h_le_hyp_13138, rfl⟩, hg⟩
      obtain ⟨x', h_sum_eq_hyp_46, hlt⟩ := h_step_hyp_47996 x h_eq_hyp_5250
      refine Set.mem_iUnion₂.2 ⟨x', h_sum_eq_hyp_46, ?_⟩
      set h := hh x' with h_step_hyp_46598
      have h_mem_hyp_3778 : h ∈ CoreArithmeticNs4008 D := h_step_hyp_47188 x' h_sum_eq_hyp_46
      have h_step_hyp_2490 : x' = h *ᵥ D.y₀ := hhx x' h_sum_eq_hyp_46
      have h_eq_hyp_9772 := abs_lt_lem_88 D h_mem_hyp_3778
      have h_mem_hyp_3286 : h⁻¹ ∈ CoreArithmeticNs4008 D := ((h_eq_hyp_2758 D).2.2.1 h h_mem_hyp_3778).2.1
      have h_eq_hyp_8724 := abs_lt_lem_88 D h_mem_hyp_3286
      have h_step_hyp_58126 : x ∈ D.X := (abs_lt_lem_88 D h_le_hyp_13138).2 D.y₀ hy0
      have hpX : x' ∈ D.X := h_step_hyp_2490 ▸ h_eq_hyp_9772.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_eq_hyp_8724.2 x h_step_hyp_58126
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [h_step_hyp_2490, mulVec_mulVec, nonsing_inv_mul _ h_eq_hyp_9772.1.1, one_mulVec]
      show derivDef_10 D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have h_cont_hyp_126 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [h_cont_hyp_126]
      have ha : derivDef_10 D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := convex_measure_le_lem_1524 D val_fld_2508 hpX hy0 (x - x')
        have hs' : derivDef_10 D D.y₀ x' ≤ s := (hF.1 h_sum_eq_hyp_46).2
        calc derivDef_10 D x' x = euclid_norm_eq_lem_8 D x' (x - x') := rfl
          _ ≤ (1 + √(derivDef_10 D D.y₀ x')) ^ c * euclid_norm_eq_lem_8 D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have witt_subspace_eq_lem_1574 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have matrix_linear_exists_lem_1318 : 0 ≤ derivDef_10 D x' x := convex_measure_le_lem_1064 D (convex_measure_mem_lem_256 D hpX) _
      have core_arithmetic_eq_lem_1284 : derivDef_10 D x' x ≤ r / (c * 2 ^ c) := ha.trans witt_subspace_eq_lem_1574.le
      have norm_le_lem_26 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have h_val_eq_hyp_8 : derivDef_10 D x' x ≤ 1 := core_arithmetic_eq_lem_1284.trans ((div_le_one (by linarith)).2 (hr1.trans norm_le_lem_26))
      have hb1 := convex_measure_le_lem_2620 D val_fld_2508 hix hy0
      rw [← hip, convex_measure_eq_lem_3190 D h_le_hyp_3118 (CoreArithmeticNs3368.abelian_heights_le_lem_14 h_le_hyp_3118) h_eq_hyp_8724 h_step_hyp_58126 hpX] at hb1
      rw [hip] at hb1
      have hb2 := convex_measure_le_lem_278 D val_fld_2508 h_step_hyp_58126 hpX
      have polynomial_rings_eq_lem_496 := convex_measure_le_lem_2426 D val_fld_2508 h_step_hyp_58126 hpX
      have hle : 1 + derivDef_10 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + derivDef_10 D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) polynomial_rings_eq_lem_496
      have hbe := convex_measure_le_lem_2858 c matrix_linear_exists_lem_1318 h_val_eq_hyp_8
      have h_step_hyp_60864 : (2 : ℝ) ^ c * derivDef_10 D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * derivDef_10 D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : derivDef_10 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_le_hyp_13138
  have hqm : Measurable (contDef_20 D) := (cont_eq_lem_116 D).measurable
  have hU : ∀ x' ∈ F, ν {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | contDef_20 D g ≤ r} := by
    intro x' hx'
    have hinv := ((h_eq_hyp_2758 D).2.2.1 _ (h_step_hyp_47188 x' hx')).2.1
    have hm : @Measure.map (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ (fun g : CoreArithmeticNs2252 D.n => ((hh x')⁻¹ * of g : CoreArithmeticNs1920 D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ fun g : CoreArithmeticNs2252 D.n => ((hh x')⁻¹ * of g : CoreArithmeticNs1920 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := CoreArithmeticNs2252 D.n))).measurable
    have val_fld_3706 : MeasurableSet {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ (fun g : CoreArithmeticNs2252 D.n => ((hh x')⁻¹ * of g : CoreArithmeticNs1920 D.n ℝ)) ν)
          {g | contDef_20 D g ≤ r} := (Measure.map_apply hL val_fld_3706).symm
      _ = ν {g | contDef_20 D g ≤ r} := by rw [hm]
  have h_ne_zero_hyp_1506 : ν (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ = 0 := hH.1
  calc ν {g | contDef_20 D g ≤ s}
      ≤ ν ((CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ + ν (⋃ x' ∈ F, {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq h_ne_zero_hyp_1506) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | contDef_20 D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | contDef_20 D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

theorem abs_le_lem_1152 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) (h_le_hyp_3118 : ArtinGaloisStruct496) (h_eq_hyp_2758 : IsPolynomialRingsIffPred) (val_fld_2508 : ConvexMeasureStruct58 D) (h_step_hyp_44724 : IsCardNePred2) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, (A = 2 ^ D.n * (4 * IsConvexMeasureLtPred48 D val_fld_2508 * 4 ^ IsConvexMeasureLtPred48 D val_fld_2508 + 1) ^ D.n ∧
      P = (IsConvexMeasureLtPred48 D val_fld_2508 + 1) * D.n) ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | contDef_20 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | contDef_20 D g ≤ 1 / k} := by
  set c := IsConvexMeasureLtPred48 D val_fld_2508
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast convex_measure_lt_lem_382 D val_fld_2508
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, ⟨rfl, rfl⟩, fun k hk s hs => ?_⟩
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_hyp_14672
  refine (abs_le_lem_180 D hH h_le_hyp_3118 h_eq_hyp_2758 val_fld_2508 h_step_hyp_44724 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with IsConvexMeasureExistsPred82
  have h_diff_hyp : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [IsConvexMeasureExistsPred82, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have h_le_hyp_9416 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have matrix_linear_exists_of_surj_lem : 0 ≤ k * s := by positivity
  have h_le_hyp_14700 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have val_fld_588 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem convex_measure_le_lem_3540 (val_fld_2508 : ConvexMeasureStruct58 D) {g : CoreArithmeticNs2252 D.n} (hg : g ∈ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))) :
    0 < matrixMatrixDef_4 D (of g *ᵥ D.y₀) ∧ matrixMatrixDef_4 D (of g *ᵥ D.y₀) * (1 + contDef_20 D g / IsConvexMeasureLtPred48 D val_fld_2508) ≤ 1 ∧
      1 ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) * (1 + contDef_20 D g) ^ IsConvexMeasureLtPred48 D val_fld_2508 ∧ 0 ≤ contDef_20 D g := by
  have hy0 := convex_measure_mem_lem_120 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (abs_lt_lem_88 D hg).2 D.y₀ hy0
  have hr := convex_measure_mem_lem_86 D (convex_measure_mem_lem_256 D hx)
  refine ⟨?_, ?_, ?_, convex_measure_le_lem_1064 D D.mem _⟩
  · rw [← hr]; exact convex_measure_le_lem_2426 D val_fld_2508 hx hy0
  · rw [← hr]; exact convex_measure_le_lem_2620 D val_fld_2508 hx hy0
  · rw [← hr]; exact convex_measure_le_lem_278 D val_fld_2508 hx hy0

theorem abs_integral_le_lem_12 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) (val_fld_2508 : ConvexMeasureStruct58 D) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (h_finrank_le_hyp_142 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | contDef_20 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | contDef_20 D g ≤ 1 / k})
    (h_eq_hyp_322 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (IsConvexMeasureLtPred48 D val_fld_2508 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * contDef_20 D g}, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | contDef_20 D g ≤ 1 / k} := by
  set c := IsConvexMeasureLtPred48 D val_fld_2508
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast convex_measure_lt_lem_382 D val_fld_2508
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_lt_hyp_894 : 0 < ρ := by positivity
  have hqm : Measurable (contDef_20 D) := (cont_eq_lem_116 D).measurable
  set S : ℕ → Set (CoreArithmeticNs2252 D.n) := fun j => {g | ρ * 2 ^ j ≤ contDef_20 D g ∧ contDef_20 D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | contDef_20 D g ≤ 1 / k}
  have hsub : {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_le_hyp_2926 : ρ ≤ contDef_20 D g := by
      rw [hρ, div_le_iff₀ core_arithmetic_exists_lem_758, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (contDef_20 D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, contDef_20 D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_lt_hyp_894] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_le_hyp_2926
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := abs_le_lem_2292 D hH
  have h_abs_hyp_36 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_step_hyp_61424 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have h_eq_hyp_8116 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have h_step_hyp_57186 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem h_step_hyp_57186, ae_restrict_of_ae hG] with g h_step_hyp_2866 h_le_hyp_13138
      obtain ⟨h0, h1, -, polynomial_rings_eq_lem_1442⟩ := convex_measure_le_lem_3540 D val_fld_2508 h_le_hyp_13138
      refine ENNReal.ofReal_le_ofReal ?_
      have polynomial_rings_eq_lem_774 : 1 ≤ 1 + contDef_20 D g / c := le_add_of_nonneg_right (by positivity)
      have h_val_hyp_138 : matrixMatrixDef_4 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : matrixMatrixDef_4 D (of g *ᵥ D.y₀) ≤ (1 + contDef_20 D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ (k / 2) := convex_measure_le_lem_3560 h0.le h_val_hyp_138 k
        _ ≤ ((1 + contDef_20 D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + contDef_20 D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_step_hyp_2866.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | contDef_20 D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact h_finrank_le_hyp_142 k schemes_curves_mem_lem_272 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have h_le_hyp_910 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [h_le_hyp_910]
          have hk' := h_eq_hyp_322 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, h_eq_hyp_8116]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_eq_hyp_9550 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * contDef_20 D g}, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum h_abs_hyp_36
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_eq_hyp_9550]
end

theorem card_eq_lem_12 (h_le_hyp_3118 : ArtinGaloisStruct496) (h_eq_hyp_2758 : IsPolynomialRingsIffPred) (h_step_hyp_44724 : IsCardNePred2) : PureShimuraBounds.MatrixLinearNs310.IsFinrankLePred12 := by
  intro D ν R₀ hH ⟨abelianHeightsDef_526, r1, c₀, r2, _, _, c1, c2⟩ k hk'
  obtain ⟨val_fld_2508, matrix_linear_le_lem_238⟩ : ∃ h : ConvexMeasureStruct58 D, IsConvexMeasureLtPred48 D h ≤ R₀ := ⟨⟨c₀, c1, (c2 D le_rfl).1⟩, r2⟩
  obtain ⟨A, hA, P, ⟨eA, coreArithmeticDef_660⟩, h_finrank_le_hyp_142⟩ := abs_le_lem_1152 D hH h_le_hyp_3118 h_eq_hyp_2758 val_fld_2508 h_step_hyp_44724
  obtain ⟨A₁, hA₁, h_step_hyp_34252, h_eq_hyp_322⟩ := convex_measure_le_lem_2726 (IsConvexMeasureLtPred48 D val_fld_2508) P (convex_measure_lt_lem_382 D val_fld_2508)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := val_iff_lem_8 abelianHeightsDef_526 r1 matrix_linear_le_lem_238 coreArithmeticDef_660 eA h_step_hyp_34252
  have hk : 4 * (P + 1) + 2 ≤ k := by exact_mod_cast polynomial_rings_eq_lem_4406.trans hk'
  clear eA coreArithmeticDef_660 h_step_hyp_34252 polynomial_rings_eq_lem_4406 hk'
  generalize PureShimuraBounds.MatrixLinearNs310.X 2 (R₀ : ℝ) = Y at mvpoly_poly_eq_lem_1986 ⊢
  set c := IsConvexMeasureLtPred48 D val_fld_2508 with h_step_hyp_53444
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast convex_measure_lt_lem_382 D val_fld_2508
  set E := Real.exp c with hE
  have h_step_hyp_4904 : 0 < E := Real.exp_pos _
  dsimp only
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  set m := ν {g | contDef_20 D g ≤ 1 / k} with h_step_hyp_22828
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := abs_le_lem_2292 D hH
  have hqm : Measurable (contDef_20 D) := (cont_eq_lem_116 D).measurable
  have hcont : Continuous fun g : CoreArithmeticNs2252 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := CoreArithmeticNs2252 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : CoreArithmeticNs2252 D.n => matrixMatrixDef_4 D (of g *ᵥ D.y₀) := (measurable_eq_lem_170 D).comp hcont.measurable
  have h_lt_hyp_1256 : Measurable fun g : CoreArithmeticNs2252 D.n => matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Measurable fun g : CoreArithmeticNs2252 D.n => √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) := h_lt_hyp_1256.sqrt
  have h_le_hyp_12408 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have matrix_linear_exists_lem_288 : ∀ᵐ g ∂ν, 0 ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∧
      matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ≤ √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∧ √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (contDef_20 D g ≤ 1 / k → E⁻¹ ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, polynomial_rings_eq_lem_1442⟩ := convex_measure_le_lem_3540 D val_fld_2508 hg
    set a := matrixMatrixDef_4 D (of g *ᵥ D.y₀)
    have polynomial_rings_lt_lem_106 : a ≤ 1 := by
      have : 1 ≤ 1 + contDef_20 D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le polynomial_rings_lt_lem_106
    have h_le_hyp_13560 : 0 ≤ a ^ k := by positivity
    refine ⟨h_le_hyp_13560, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_le_hyp_13560).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + contDef_20 D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + contDef_20 D g) ^ c)]
      have hb2 : ((1 + contDef_20 D g) ^ c) ^ k ≤ E := by
        calc ((1 + contDef_20 D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + contDef_20 D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + contDef_20 D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have val_fld_3706 : MeasurableSet {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_le_hyp_4298 := abs_integral_le_lem_12 D hH val_fld_2508 hA hA₁ h_finrank_le_hyp_142 h_eq_hyp_322 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have h_norm_lt_hyp_26 : ∫⁻ g in {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g}ᶜ, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (matrix_linear_exists_lem_288.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * contDef_20 D g < 1 := not_le.1 hg
          show contDef_20 D g ≤ 1 / k
          rw [le_div_iff₀ core_arithmetic_exists_lem_758]; linarith [mul_comm (contDef_20 D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_le_hyp_4298 h_norm_lt_hyp_26
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_mem_hyp_3326 : ∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : CoreArithmeticNs2252 D.n => √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_mem_hyp_3326⟩
  have h_integral_hyp_8 : ∫⁻ g, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (matrix_linear_exists_lem_288.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have h_integral_le_hyp_4 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ 1 / k}, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem val_fld_3706, ae_restrict_of_ae matrix_linear_exists_lem_288] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (matrix_linear_exists_lem_288.mono fun g h => h.1) h_lt_hyp_1256.aestronglyMeasurable
  have h_ideal_hyp_96 : ∫ g, √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) polynomial_rings_eq_of_mvpoly_poly_lem_560.aestronglyMeasurable
  have h_eq_hyp_6242 := h_integral_hyp_8.trans_lt h_mem_hyp_3326
  have h_le_hyp_10594 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have h_le_hyp_3238 : E⁻¹ * m.toReal ≤ ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_eq_hyp_6242.ne h_integral_le_hyp_4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) h_le_hyp_3238, ?_, ?_⟩
  · rw [h_ideal_hyp_96]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (le_trans (by positivity) h_le_hyp_3238)
  · intro R hR1
    have h_step_hyp_14068 : 0 < R := by linarith
    obtain ⟨ε, h_eq_hyp_9224⟩ : ∃ ε, ε = Y / R := ⟨_, rfl⟩
    have hε : 0 < ε := h_eq_hyp_9224 ▸ div_pos (lt_of_lt_of_le (by positivity) mvpoly_poly_eq_lem_1986) h_step_hyp_14068
    rw [← h_eq_hyp_9224]
    have ht := abs_integral_le_lem_12 D hH val_fld_2508 hA hA₁ h_finrank_le_hyp_142 h_eq_hyp_322 hk hR1
    have hT : MeasurableSet {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_step_hyp_45116 : ∫ g in {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g}, √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g}, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) polynomial_rings_eq_of_mvpoly_poly_lem_560.aestronglyMeasurable
    show ∫ g in {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g}, √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_step_hyp_45116]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have h_eq_hyp_600 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [le_mul_inv_iff₀ h_step_hyp_4904, h_eq_hyp_9224, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h_step_hyp_14068.le
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end PureShimura.CoreArithmeticNs3740.ConvexMeasureNs1412
