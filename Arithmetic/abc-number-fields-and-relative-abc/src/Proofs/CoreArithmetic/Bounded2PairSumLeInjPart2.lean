import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.WittSubspace.CoreArithmeticNs2854WeightsCoreArithmeticLe
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.CoreArithmeticNs2532 NumberField WittSubspaceNs70

namespace CombinatoricsGraphNs724
section Pair
variable {A : ConvexMeasureReductionNs} {P : A.CoreArithmeticInjNs2} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittSubspaceNs46 P.1}
  {u y z : Fin (K + 2) → (A.tensor_liouville_le_lem_2 P).M.F}
  {x z' : (A.tensor_liouville_le_lem_2 P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (tendstoCardNcardDef v • y v) ≤ 2)
  (hx : dist x (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) ≤ 1)
include hd hu hx

theorem sum_le_of_inj_lem_24 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => tendstoCardNcardDef v • z v) (coeffDef_52 t))
      ((∑ v : Fin (K + 2), tendstoCardNcardDef v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), tendstoCardNcardDef v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have IsSumZmodLePred8 := (sum_le_of_inj_lem_14 (A.tensor_liouville_le_lem_2 P).mass P.1 (N := fun v => zmodZmodDef_250 (N v : ZMod P.1))
      (CoreArithmeticNs1622.inj_zmod_eq_lem.comp inj) u
    (fun v => tendstoCardNcardDef v • z v) (coeffDef_52 t)).1
  have sum : ∑ v, dist (u v) (tendstoCardNcardDef v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have det_eq_lem_342 := dist_triangle (u v) (tendstoCardNcardDef v • y v) (tendstoCardNcardDef v • z v)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at det_eq_lem_342
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (tendstoCardNcardDef v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (IsSumZmodLePred8.trans sum)) exact).trans_eq
      (by ring))

theorem core_arithmetic_le_of_sum_zmod_lem_2 (det_eq_lem_278 : CoreArithmeticStruct148) {r ρ μ : ℝ} (abelianHeightsDef_526 : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, norm_integral_eq_of_measurable_lem (y v) = ρ)
    (hz : ∀ v, norm_integral_eq_of_measurable_lem (z v) = r) (hr : norm_integral_eq_of_measurable_lem z' = r) (mean : z'.integrable_integral_eq_of_tendsto_lem = 0)
    (polynomial_rings_mem_of_has_deriv_deriv_lem : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * r := by
  have hm : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have IsConvexMeasureExistsPred58 := sum_le_lem_434 det_eq_lem_278 abelianHeightsDef_526 he hz hy hd hu
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_66 z' (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) x
  have cs := (abs_le.1 (abs_le_lem_606 x.matrix_linear_eq_lem_3254 z'.matrix_linear_eq_lem_3254)).2
  have c₂ := mul_le_mul_of_nonneg_left ((FilteredRingGrading.matrix_linear_le_lem_668 hm _).trans_eq hr) (convex_measure_eq_zero_lem_728 x.matrix_linear_eq_lem_3254)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, mean, mul_zero, sub_zero, convex_measure_eq_lem_500] at cs
  rw [hr, dist_comm, convex_measure_eq_lem_500] at sum_ne_zero_of_abs_lem
  linarith [mul_le_mul_of_nonneg_left hx abelianHeightsDef_526.le]
end Pair

variable {A : ConvexMeasureReductionNs}
theorem core_arithmetic_eq_zero_lem_838 (P : A.CoreArithmeticInjNs2) (y : A.M.F) : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ConvexMeasureReductionNs.convex_measure_eq_lem_7690]

theorem core_arithmetic_le_lem_1428 (P : A.CoreArithmeticInjNs2) {y y' : A.M.F} {z z' : (A.tensor_liouville_le_lem_2 P).M.F} {e : ℝ}
    (h : dist (A.primeDef_126 P y) z ≤ e)
    (h' : dist (A.primeDef_126 P y') z' ≤ e) (mean : z.integrable_integral_eq_of_tendsto_lem = 0) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 ≤
        tensorLiouvilleDef_126 z' z + (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + norm_integral_eq_of_measurable_lem z') * e := by
  have hm : PlacedTensorLiouville.mass_2 ((A.tensor_liouville_le_lem_2 P).M.Sub Unit) = 1 := (A.tensor_liouville_le_lem_2 P).mass
  have red := ConvexMeasureReductionNs.convex_measure_le_lem_922 P y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254
  have a := convex_measure_le_lem_66 (A.primeDef_126 P y.matrix_linear_eq_lem_3254) (A.primeDef_126 P y'.matrix_linear_eq_lem_3254) z'.matrix_linear_eq_lem_3254
  have b := convex_measure_le_lem_66 z'.matrix_linear_eq_lem_3254 (A.primeDef_126 P y.matrix_linear_eq_lem_3254) z.matrix_linear_eq_lem_3254
  rw [ConvexMeasureReductionNs.convex_measure_eq_lem_3584, convex_measure_eq_lem_500 _ z'.matrix_linear_eq_lem_3254] at a
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans h') (convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254)
  have b' := mul_le_mul (FilteredRingGrading.matrix_linear_le_lem_668 hm z') ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans h) dist_nonneg
      (convex_measure_eq_zero_lem_728 z')
  rw [← core_arithmetic_eq_zero_lem_838] at a' b'
  linarith

theorem core_arithmetic_exists_lem_444 {y : A.M.F} {ρ : ℕ} (fin : A.ConvexMeasureReductionNs2 y) (convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.ConvexMeasureNs4 ρ (tendstoCardNcardDef v * A.D y) y' ∧ dist y' (tendstoCardNcardDef v • y) ≤ 2 := by
  unfold tendstoCardNcardDef
  split_ifs
  · exact ⟨y, ⟨fin, convexMeasureDef_462, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, sum_ne_zero_of_abs_lem⟩ := A.convex_measure_exists_lem_386 fin convexMeasureDef_462.computable_exists_lem_38 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, sum_ne_zero_of_abs_lem⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem core_arithmetic_le_lem_344 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem zmod_eq_of_inj_lem_24 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem core_arithmetic_ne_lem_108 {s : A.CoreArithmeticNs16} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16) : A.CoreArithmeticNs16) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end CombinatoricsGraphNs724

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

variable {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)

private theorem core_arithmetic_le_lem_4092 (hU : L.WittSubspaceNs36) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem core_arithmetic_le_lem_218 (hU : L.WittSubspaceNs36) : 0 ≤ L.J := by
  have hx := core_arithmetic_le_lem_4092 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem core_arithmetic_le_lem_516 (hU : L.WittSubspaceNs36) : 3 * L.x ≤ L.J := by
  have hx := core_arithmetic_le_lem_4092 L hU
  have hH := hU.size.2.2.1
  have h_le_hyp_11280 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem core_arithmetic_le_lem_2514 (hU : L.WittSubspaceNs36) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold CoreArithmeticGeneratorsNs.κ₁
  linarith

private theorem core_arithmetic_le_lem_6446 (hU : L.WittSubspaceNs36) : 0 ≤ L.IsLogPrimeEqPred := by
  have := core_arithmetic_le_lem_218 L hU
  unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
  positivity

private theorem mono_eq_lem_2 (hB : CoreArithmeticNs3218) (hU : L.WittSubspaceNs36) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := core_arithmetic_le_lem_218 L hU
    unfold CoreArithmeticGeneratorsNs.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem core_arithmetic_eq_lem_14572 (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P fun _ _ : Unit => (1 : A.CoreArithmeticNs16) := by
  unfold ConvexMeasureNs2250 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem core_arithmetic_le_lem_848 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem convex_measure_le_lem (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem matrix_linear_prop_of_poly_inj_lem (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem core_arithmetic_le_lem_1642 (hB : CoreArithmeticNs3218) (hD : IsLogLePred68) (hU : L.WittSubspaceNs36) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := core_arithmetic_le_lem_4092 L hU
  have hκ := core_arithmetic_le_lem_2514 L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_not_hyp_146
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 L.x 0 z := by simp [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652]
    have hb := (hB L hU).1 z (by linarith) (h_not_hyp_146 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact mono_eq_lem_2 L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_not_hyp_146
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have h_eq_hyp_4680 := core_arithmetic_le_lem_516 L hU
    have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) deriv_coeff_nat_deg_le_lem_6
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((CoreArithmeticGeneratorsNs.sumDef_10 z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have diff_on_diff_exists_lem_8 : Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (CoreArithmeticGeneratorsNs.sumDef_10 z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have h_log_le_hyp_998 : 0 ≤ Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_not_hyp_146 z' (by simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_not_hyp_146 z' (by simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have core_arithmetic_exists_lem_630 := core_arithmetic_le_lem_848 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (convex_measure_le_lem p j)
    have hUc := le_trans (matrix_linear_prop_of_poly_inj_lem (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans core_arithmetic_exists_lem_630 hUc) ih₁ ih₂
    exact mono_eq_lem_2 L hB hU le_rfl core_arithmetic_exists_lem_630 hd

private theorem core_arithmetic_eq_zero_lem_1056 : coreArithmeticDef_992 (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [coreArithmeticDef_992]

private theorem core_arithmetic_prop_lem_2188 (k : ℕ) (hk : k < n) :
    coreArithmeticDef_992 (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [coreArithmeticDef_992, Pi.single_apply, Fin.ext_iff]

theorem core_arithmetic_eq_lem_478 : IsCoreArithmeticEqPred2848 := by
  intro hB hD A n L hU p z hN hp hz hzJ h_not_hyp_146 j hj
  have hx := core_arithmetic_le_lem_4092 L hU
  have matrix_eq_zero_lem_168 := core_arithmetic_le_lem_218 L hU
  have h_step_hyp_21172 : 0 ≤ z := le_trans (by positivity) hz
  have h_step_hyp_22378 := core_arithmetic_le_lem_6446 L hU
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
  rcases Nat.eq_zero_or_pos j with rfl | h_lt_hyp_1296
  · rw [core_arithmetic_eq_zero_lem_1056]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))).1
      fun P => core_arithmetic_eq_lem_14572 P
    refine mono_eq_lem_2 L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.IsLogPrimeEqPred := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [core_arithmetic_prop_lem_2188 k hk]
    have h := core_arithmetic_le_lem_1642 L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_not_hyp_146
    refine mono_eq_lem_2 L hB hU ?_ (matrix_linear_prop_of_poly_inj_lem p ⟨k, hk⟩) h
    have matrix_linear_eq_lem_14132 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h_le_hyp_2696 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_2696
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul matrix_linear_eq_lem_14132 hzJ h_step_hyp_21172 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC matrix_eq_zero_lem_168
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have artin_galois_eq_lem_4406 := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold CoreArithmeticGeneratorsNs.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.IsLogPrimeEqPred =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
      ring
    rw [e1, e2]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs1654

variable {A : ConvexMeasureReductionNs} {n : ℕ}

theorem core_arithmetic_iff_lem_1058 (U : A.M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : A.M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by norm_num),
    FilteredRingGrading.convex_measure_eq_lem_5914 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h₀, h₁]

theorem core_arithmetic_eq_lem_11644 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.convex_measure_eq_lem_1554 (N : ℝ≥0) 0 y
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e
  rw [e, NNReal.coe_natCast]

theorem combinatorics_graph_eq_lem_1390 (g : SchemesCurvesNs400) (y : A.M.F) : norm_integral_eq_of_measurable_lem (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have e : (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 := by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]; rfl
  rw [e, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq y.matrix_linear_eq_lem_3254 0,
    A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490]

end CoreArithmeticNs1654

namespace CoreArithmeticNs104.CoreArithmeticNs1444
variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444)
include h

private theorem core_arithmetic_le_lem_3278 : K.S.coreArithmeticDef_2634 ≤ K.D₀ :=
  h.coreArithmeticDef_2634.trans ((div_le_self h.core_arithmetic_le_lem_4924.le (h.convex_measure_le_lem_26 60)).trans h.low.2.2.1)

private theorem core_arithmetic_prop_lem_758 {c : ℕ} {y : A.M.F} (hy : K.ConvexMeasureNs408 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.AbelianHeightsNs112 y := by
  obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  refine ⟨polynomial_rings_eq_lem_7266, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.core_arithmetic_le_lem_4090.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.core_arithmetic_le_lem_4584 200).le h_step_hyp_18308) h.core_arithmetic_le_lem_4090.le
    _ ≤ K.S.AbelianHeightsNs490 := h.low.2.1

private theorem core_arithmetic_eq_lem_2654 {y : A.M.F} (hy : K.CoreArithmeticNs2922 y) : K.S.AbelianHeightsNs112 y := by
  obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
  have IsCoreArithmeticExistsPred468 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.prop_fld_278; omega) (by norm_num)
  refine ⟨polynomial_rings_eq_lem_7266, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_48 (by norm_num)) IsCoreArithmeticExistsPred468)
          h.core_arithmetic_le_lem_4090.le
    _ ≤ K.S.AbelianHeightsNs490 := h.low.2.1

private theorem core_arithmetic_eq_lem_16182 (transfer : HeightTransfer) : CoreArithmeticStruct174 K := by
  have CoreArithmeticNs646 := h.core_arithmetic_le_lem_4090
  have IsCoreArithmeticExistsPred468 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  have coreArithmeticDef_2634 := h.core_arithmetic_le_lem_3278
  refine ⟨fun c y hy hc => h.core_arithmetic_prop_lem_758 hy hc, ?mid, fun y hy => h.core_arithmetic_eq_lem_2654 hy, ?mono, ?mv, ?box,
    ?smul, ?card_eq_lem_318, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨polynomial_rings_eq_lem_7266, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' CoreArithmeticNs646.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.core_arithmetic_le_lem_4584 10).le h_step_hyp_18308) CoreArithmeticNs646.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) CoreArithmeticNs646.le)⟩
  case mv =>
    intro g y polynomial_rings_eq_lem_7266
    have hD : A.D (g • y) = A.D y := A.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    refine ⟨hD, CoreArithmeticNs1654.combinatorics_graph_eq_lem_1390 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.prop_fld_278; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.core_arithmetic_prop_lem_758 hy hc) (h.core_arithmetic_prop_lem_758 hy' hc')).1
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    obtain ⟨h_eq_hyp_1952, hI', hD'⟩ := hy'
    refine ⟨polynomial_rings_eq_lem_7266.box h_eq_hyp_1952, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    refine ⟨polynomial_rings_eq_lem_7266.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [CoreArithmeticNs1654.core_arithmetic_eq_lem_11644, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case card_eq_lem_318 =>
    intro y hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    refine ⟨polynomial_rings_eq_lem_7266.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, CoreArithmeticNs1654.core_arithmetic_eq_lem_11644]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266.2 l, (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.step y _ l polynomial_rings_eq_lem_7266 hI).trans hD⟩
  case ind =>
    intro N T x hT IsPolyCoeffNatDegLePred6 hN hx
    have h_le_hyp_5122 := h.core_arithmetic_prop_lem_758 hx (h.core_arithmetic_le_lem_702 200)
    obtain ⟨fx, h_eq_hyp_9140, h_coeff_ne_zero_hyp_14⟩ := hx
    have matrixLinearDef_580 : A.ConvexMeasureReductionNs2 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) := (ConvexMeasureReductionNs.ConvexMeasureReductionNs2.propIndicator hT).smul _
    have h_step_hyp_37866 : ConvexMeasureNs2026.ConvexMeasureNs836 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T : A.M.F) (N * 1) :=
      (CoreArithmeticNs1654.core_arithmetic_iff_lem_1058 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_le_hyp_1460 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.core_arithmetic_le_lem_4584 9).le CoreArithmeticNs646.le
    have h_step_hyp_36800 : A.D ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [CoreArithmeticNs1654.core_arithmetic_eq_lem_11644, A.convex_measure_eq_lem_822]
      calc (N : ℝ) * -A.deg_ne_lem T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_le_hyp_1460
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_le_hyp_12198 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_48 (by norm_num)) IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
    have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.core_arithmetic_le_lem_4868 (i := 0) (j := 10) (by norm_num))
    have h_le_hyp_11670 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_det_hyp_42 : K.CoreArithmeticNs2922 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) :=
      ⟨matrixLinearDef_580, h_step_hyp_37866.mono (by rw [mul_one]; exact hN.trans h_le_hyp_11670), h_step_hyp_36800.trans h_le_hyp_12198⟩
    refine ⟨h_det_hyp_42, ?_⟩
    have hB := (transfer K.S x _ h_le_hyp_5122 (h.core_arithmetic_eq_lem_2654 h_det_hyp_42)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_hyp_9270
    refine ⟨fx.box matrixLinearDef_580, (h_eq_hyp_9140.box h_step_hyp_37866).mono (by omega), ?_⟩
    have PolynomialRingsNs244 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left CoreArithmeticNs646.le (one_le_mul_of_one_le_of_one_le (h.convex_measure_le_lem_26 9) h_step_hyp_18308)
    have h_step_hyp_52376 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
    rw [Nat.cast_one, one_mul] at h_coeff_ne_zero_hyp_14
    linarith
  case zero =>
    refine ⟨ConvexMeasureReductionNs.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by rw [zero_mul]; exact ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20, ?_⟩
    rw [A.witt_subspace_eq_lem_1384, Nat.cast_zero, zero_mul]

end CoreArithmeticNs104.CoreArithmeticNs1444

theorem core_arithmetic_eq_lem_17508 : IsCoreArithmeticEqPred2862 := fun transfer _ _ _ h => h.core_arithmetic_eq_lem_16182 transfer

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
