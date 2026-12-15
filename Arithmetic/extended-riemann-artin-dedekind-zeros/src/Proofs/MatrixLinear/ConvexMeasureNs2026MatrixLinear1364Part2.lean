module
public import Proofs.MatrixLinear.ConvexMeasureNs2026MatrixLinearMemPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026
namespace MatrixLinearNs2276
open CoreArithmeticNs170.Sub ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (c : ConvexMeasureNs20 M)

def matrixLinearDef_1364 (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure MatrixLinearNs80 (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (matrixLinearDef_1364 c m).1
  fix : ∀ w, (fun _ => w) ∈ (matrixLinearDef_1364 c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem measurable_eq_lem_76 (m : ℤ) (w : M.W) :
    (c.convex_measure_eq_lem_58.choose m).1 ((c.convex_measure_eq_lem_58.choose m).1 w) = (c.convex_measure_eq_lem_58.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.convex_measure_eq_lem_58.choose_spec.1 m)) w

private theorem abs_sum_prod_mem_lem_24 (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.convex_measure_eq_lem_58.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.convex_measure_eq_lem_58.choose_spec.2.2.1) w

private theorem supp_coeff_eq_zero_of_mvpoly_poly_lem {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.convex_measure_eq_lem_58.choose l).1 ((c.convex_measure_eq_lem_58.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.convex_measure_eq_lem_58.choose_spec.2.1 l m h)) w

private theorem matrix_linear_eq_zero_lem_744 {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), CoreArithmeticNs170.Sub.matrixLinearDef_58 (c.convex_measure_eq_lem_58.choose i) (⊤ : M.Sub Unit)).1) :
    (c.convex_measure_eq_lem_58.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), CoreArithmeticNs170.Sub.matrixLinearDef_58 (c.convex_measure_eq_lem_58.choose i) (⊤ : M.Sub Unit)) ≤
      CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (c.convex_measure_eq_lem_58.choose l) ⊥ := iSup₂_le fun i hi => (CoreArithmeticNs170.Sub.submodule_eq_lem_330 _).le_iff_le.1 (by
    rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, c.convex_measure_eq_lem_58.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668])
  exact congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_148.1 (hle h))) ()

private theorem core_arithmetic_iff_lem_448 (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.convex_measure_eq_lem_58.choose l).1 w = 0 := by
  rw [c.convex_measure_eq_lem_58.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => matrix_linear_eq_zero_lem_744 c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.convex_measure_eq_lem_58.choose l).1 w by
    funext; simp [Finset.sum_apply, abs_sum_prod_mem_lem_24]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => CoreArithmeticNs170.Sub.matrixLinearDef_58 (c.convex_measure_eq_lem_58.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem matrix_linear_iff_lem_376 (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.convex_measure_eq_lem_58.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using core_arithmetic_iff_lem_448 c (m + 1) w

private theorem matrix_linear_eq_zero_lem_836 {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.convex_measure_eq_lem_58.choose l).1 w = 0 :=
  matrix_linear_eq_zero_lem_744 c (P := fun i => i ≤ m) (not_le.2 hl) (c.convex_measure_eq_lem_58.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem matrix_linear_exists_lem_238 (m : ℤ) : matrixLinearDef_1364 c m = CoreArithmeticNs170.Sub.matrixLinearDef_58 (c.convex_measure_eq_lem_58.choose m) ⊤ :=
  (c.convex_measure_eq_lem_58.choose_spec.2.2.2.1 m).symm

theorem polynomial_rings_prop_of_abs_lem_38 (m : ℤ) : ∃ π, MatrixLinearNs80 c m π := by
  refine ⟨(c.convex_measure_eq_lem_58.choose m).1, fun w => matrix_linear_exists_lem_238 c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (matrix_linear_iff_lem_376 c m _).2 fun l hl => ?_, fun w hw => (matrix_linear_iff_lem_376 c m w).1 hw m le_rfl,
    fun S hS w hw => (c.convex_measure_eq_lem_58.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := (matrix_linear_exists_lem_238 c m ▸ hw : (fun _ => w) ∈ (CoreArithmeticNs170.Sub.matrixLinearDef_58 _ ⊤).1)
    rw [← congrFun core_arithmetic_eq_lem_15176 ()]
    exact measurable_eq_lem_76 c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (core_arithmetic_iff_lem_448 c m w).1 hw l hl, supp_coeff_eq_zero_of_mvpoly_poly_lem c hl.ne, sub_zero]
    · rw [map_sub, measurable_eq_lem_76, sub_self]

theorem matrix_linear_eq_lem_12176 (m : ℤ) : c.z.step (m + 1) ⊓ matrixLinearDef_1364 c m = ⊥ := by
  refine eq_bot_iff.2 fun v core_arithmetic_eq_lem_15176 => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := core_arithmetic_eq_lem_15176
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← abs_sum_prod_mem_lem_24 c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((matrix_linear_iff_lem_376 c m _).1 h₁ l) (matrix_linear_eq_zero_lem_836 c h₂)

theorem sum_le_lem_588 {m : ℤ} (h : m < -c.R) : matrixLinearDef_1364 c m = ⊥ := by
  have h0 : c.convex_measure_eq_lem_58.choose m = 0 := by
    calc c.convex_measure_eq_lem_58.choose m = c.convex_measure_eq_lem_58.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.convex_measure_eq_lem_58.choose l := by rw [c.convex_measure_eq_lem_58.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.convex_measure_eq_lem_58.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [matrix_linear_exists_lem_238, h0, CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668]

theorem sum_le_lem_1526 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ matrixLinearDef_1364 c (c.R - i)) : ∑ i ∈ Finset.range N, matrixLinearDef_900 (Y i) ≤ matrixLinearDef_900 T := by
  have h_step_hyp_33556 : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, matrixLinearDef_900 ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, matrixLinearDef_900 (Y i) := by
    intro n
    induction n with
    | zero => simp [convex_measure_eq_zero_lem_754]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          h_step_hyp_33556 n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (matrix_linear_eq_lem_12176 c (c.R - n)).le
      have h := convex_measure_eq_lem_6674 (Y n) ((Finset.range n).sup Y)
      rw [hd, convex_measure_eq_zero_lem_754] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact core_arithmetic_le_lem_1328 (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem matrix_linear_le_lem_1540 {x : M.F} {R q : ℕ} (hx : ConvexMeasureNs836 x R) (hq : q ≠ 0) (m a : ℤ) :
    matrixLinearDef_1364 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [ConvexMeasureNs836.convex_measure_prop_lem_1492 hx (c.convex_measure_eq_lem_2568.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hq']
  congr 1; push_cast; field_simp; ring

theorem matrix_linear_eq_lem_8420 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [matrix_sum_iff_lem_12]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem MatrixLinearNs80.matrix_linear_mem_of_matrix_det_lem_4 {𝔟 : MatrixLinearNs1896 M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : arithmeticAction M.W (matrixDef_736 g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : MatrixLinearNs80 c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.convexMeasureDef_436 g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have h_le_hyp_3504 : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * c.R + 1) ⊓ sum_eq_of_has_deriv_lem fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (artinGaloisDef_50 K _ i)).1 := by
      refine ⟨arithmeticAction M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').tensorLiouvilleDef_10 (matrixDef_736 g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (matrix_linear_iff_lem_502 _ _).2 fun i' => ?_
        rw [matrix_linear_eq_lem_8420]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [artinGaloisDef_50, matrix_linear_eq_lem_8420]
        · simp [artinGaloisDef_50, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.abelianHeightsDef_4 g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) h_le_hyp_3504
    have h_eq_hyp_3362 : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, h_eq_hyp_3362⟩)
  · have hm := hπ.mem (κ i)
    rw [sum_le_lem_588 c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem sum_mem_lem_1626 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem card_abs_sum_le_lem_12 (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem sum_le_lem_1188 (hx : ConvexMeasureNs836 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem sum_mem_lem_1020 (hx : ConvexMeasureNs836 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * matrixLinearDef_900 (x.step (R - i)) =
      (norm_integral_eq_of_measurable_lem x ^ 2 + (2 * (N - R) + 1) * x.integrable_integral_eq_of_tendsto_lem + (N - R) * (N - R + 1) * M.mass_2) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, matrixLinearDef_900 (x.step (R - (2 * R + i : ℕ))) = M.mass_2 := fun i => by
    rw [sum_le_lem_1188 hx (by push_cast; linarith), card_eq_lem_38]; simp
  have h_eq_hyp_8354 := hx.integral_eq_lem_234
  have h_step_hyp_16176 := hx.finrank_abs_zmod_eq_lem
  set A := ∑ i ∈ Finset.range (2 * R), matrixLinearDef_900 (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * matrixLinearDef_900 (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * matrixLinearDef_900 (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * matrixLinearDef_900 (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      matrixLinearDef_900 (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.mass_2 := by
    simp only [htop]
    rw [← Finset.sum_mul, ← card_abs_sum_le_lem_12 k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * h_eq_hyp_8354 + (-1 / 2 : ℝ) * (h_step_hyp_16176 + h2)

theorem sum_mem_lem_2082 (hx : ConvexMeasureNs836 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, matrixLinearDef_900 (x.step (R - i)) = x.integrable_integral_eq_of_tendsto_lem + (N - R) * M.mass_2 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * matrixLinearDef_900 (x.step (R - i)) =
      (norm_integral_eq_of_measurable_lem x ^ 2 + (2 * (N - R) + 1) * x.integrable_integral_eq_of_tendsto_lem + (N - R) * (N - R + 1) * M.mass_2) / 2 := by
  refine ⟨?_, sum_mem_lem_1020 hx hN⟩
  have h1 := sum_mem_lem_1020 hx (N := N + 1) (by omega)
  have h0 := sum_mem_lem_1020 hx hN
  have hN' : matrixLinearDef_900 (x.step (R - N)) = M.mass_2 := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [sum_le_lem_1188 hx (by linarith), card_eq_lem_38]; simp
  have hs := sum_mem_lem_1626 (fun i => matrixLinearDef_900 (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), matrixLinearDef_900 (x.step (R - i))) N, sum_mem_lem_1626,
    Finset.sum_range_succ (fun i => matrixLinearDef_900 (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem sum_le_lem_518 (hx : ConvexMeasureNs836 x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), matrixLinearDef_900 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass_2 - (n + 1) * MatrixLinearNs370.polynomialRingsDef_558 x a + MatrixLinearNs370.matrixPrimeZmodDef x a := by
  obtain rfl : a = R - s := by linarith
  rw [sum_mem_lem_1626 (fun i => matrixLinearDef_900 (x.step (R - s - i))) (n + 1)]
  have hb := sum_mem_lem_1020 hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * matrixLinearDef_900 (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * matrixLinearDef_900 (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * matrixLinearDef_900 (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, MatrixLinearNs370.polynomialRingsDef_558, MatrixLinearNs370.matrixPrimeZmodDef]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end MatrixLinearNs2276
end PlacedTensorLiouville.ConvexMeasureNs2026
