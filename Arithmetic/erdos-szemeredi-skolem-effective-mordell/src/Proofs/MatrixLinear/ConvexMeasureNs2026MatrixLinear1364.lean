module

public import Proofs.MatrixLinear.ConvexMeasureNs2026MatrixLinearMem
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe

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

theorem polynomial_rings_prop_of_abs_lem_38 (m : ℤ) : ∃ π, MatrixLinearNs80 c m π := by
  obtain ⟨π, idem, matrix_linear_eq_zero_lem_1342, sum, IsAbsExistsPred156, up, -, keep⟩ := c.convex_measure_eq_lem_58
  have convex_measure_eq_lem_4422 : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have h_ne_hyp_372 : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (matrix_linear_eq_zero_lem_1342 i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (matrixLinearDef_1364 c i).1 := fun i w => (IsAbsExistsPred156 i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ matrixLinearDef_58 (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [h_ne_hyp_372 i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [convex_measure_eq_lem_4422]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (IsAbsExistsPred156 m).ge hw
    rw [← congrFun e ()]
    exact convex_measure_eq_lem_4422 m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, h_ne_hyp_372 i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, convex_measure_eq_lem_4422, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem matrix_linear_eq_lem_12176 (m : ℤ) : c.z.step (m + 1) ⊓ matrixLinearDef_1364 c m = ⊥ := by
  obtain ⟨π, hπ⟩ := polynomial_rings_prop_of_abs_lem_38 c m
  exact le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem sum_le_lem_588 {m : ℤ} (h : m < -c.R) : matrixLinearDef_1364 c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.convex_measure_eq_lem_2568.2.2.le))

theorem sum_le_lem_1526 {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ matrixLinearDef_1364 c (c.R - i)) : ∑ i ∈ Finset.range N, matrixLinearDef_900 (Y i) ≤ matrixLinearDef_900 T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, matrixLinearDef_900 (Y i) ≤ matrixLinearDef_900 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using matrix_le_lem_220 _
    | succ n ih =>
      have h₁ := convex_measure_eq_lem_6674 (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (matrix_linear_eq_lem_12176 c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, convex_measure_eq_zero_lem_754] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), core_arithmetic_le_lem_1328 h₃]
  exact (h N le_rfl).trans (core_arithmetic_le_lem_1328 inf_le_left)

theorem matrix_linear_le_lem_1540 {x : M.F} {R q : ℕ} (hx : ConvexMeasureNs836 x R) (hq : q ≠ 0) (m a : ℤ) :
    matrixLinearDef_1364 c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.convex_measure_prop_lem_1492 (c.convex_measure_eq_lem_2568.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem matrix_linear_eq_lem_8420 {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [matrix_sum_iff_lem_12]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem MatrixLinearNs80.matrix_linear_mem_of_matrix_det_lem_4 {𝔟 : MatrixLinearNs1896 M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : arithmeticAction M.W (matrixDef_736 g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : MatrixLinearNs80 c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.convexMeasureDef_436 g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.convexMeasureDef_436 g c) ((sum_le_lem_588 c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.abelianHeightsDef_4 g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := CoreArithmeticNs170.Sub.map _ _) ⟨arithmeticAction M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (matrix_linear_iff_lem_502 _ _).2 fun i' => ?_
      rw [matrix_linear_eq_lem_8420]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [artinGaloisDef_50, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [artinGaloisDef_50, matrix_linear_eq_lem_8420]
  rw [← MatrixLinearNs1896.matrix_linear_eq_of_matrix_lem_578 hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := submodule_matrix_iff_lem.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (MatrixLinearNs1896.convex_measure_eq_zero_lem_156 hg 𝔟 c) _ hy.1

theorem sum_mem_lem_1626 (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem sum_mem_lem_2082 (hx : ConvexMeasureNs836 x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, matrixLinearDef_900 (x.step (R - i)) = x.integrable_integral_eq_of_tendsto_lem + (N - R) * M.mass_2 ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * matrixLinearDef_900 (x.step (R - i)) =
      (norm_integral_eq_of_measurable_lem x ^ 2 + (2 * (N - R) + 1) * x.integrable_integral_eq_of_tendsto_lem + (N - R) * (N - R + 1) * M.mass_2) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.integral_eq_lem_234
    have h₂ := hx.finrank_abs_zmod_eq_lem
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * matrixLinearDef_900 (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * matrixLinearDef_900 (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), matrixLinearDef_900 (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : matrixLinearDef_900 (x.step (R - N)) = M.mass_2 := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← sum_mem_lem_1626] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem sum_le_lem_518 (hx : ConvexMeasureNs836 x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), matrixLinearDef_900 (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass_2 - (n + 1) * MatrixLinearNs370.polynomialRingsDef_558 x a + MatrixLinearNs370.matrixPrimeZmodDef x a := by
  have h := (sum_mem_lem_2082 hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * matrixLinearDef_900 (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (matrix_le_lem_220 _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * matrixLinearDef_900 (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * matrixLinearDef_900 (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [sum_mem_lem_1626, Nat.cast_choose_two, MatrixLinearNs370.polynomialRingsDef_558, MatrixLinearNs370.matrixPrimeZmodDef]
  push_cast at h h₀ ⊢
  linarith

end MatrixLinearNs2276
end PlacedTensorLiouville.ConvexMeasureNs2026
