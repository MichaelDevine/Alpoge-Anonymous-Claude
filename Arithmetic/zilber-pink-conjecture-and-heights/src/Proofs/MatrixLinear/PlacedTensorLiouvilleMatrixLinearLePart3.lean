module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticDirectedNs
open CoreArithmeticNs170.Sub ConvexMeasureNs826 MatrixLinearNs254
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem matrix_linear_le_of_matrix_lem_14 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h]
  have : arithmeticAction M.W u x = c⁻¹ • arithmeticAction M.W (c • u) x := by rw [convex_measure_eq_lem_5700, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem combinatorics_graph_eq_lem_5736 (p : K × K) (α β : K) (e : ℕ) :
    matrixDef_770 p (e + 1) * matrixDef_328 α β e = (α * p.1 + β * p.2) • matrixDef_770 p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [core_arithmetic_eq_of_matrix_lem_266, matrixDef_770, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem combinatorics_graph_eq_lem_2438 (c : K) (p : K × K) (e : ℕ) : matrixDef_770 (c • p) e = c ^ (e - 1) • matrixDef_770 p e := by
  ext _ ⟨i, hi⟩
  simp only [matrixDef_770, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem combinatorics_graph_eq_lem_6244 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : tensorLiouvilleDef_10 (matrixDef_328 α β e) (⊥ : M.Sub _) = ⊥ := by
  refine matrix_coeff_eq_lem_4 α β e ▸ matrix_linear_prop_of_nat_deg_lem_2 (fun hq => h ?_) e 1 (matrix_nat_deg_le_lem_12 α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem polynomial_rings_ne_zero_lem_112 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem combinatorics_graph_eq_lem_3868 {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    matrixLinearDef_900 A = matrixLinearDef_900 (M := M) (A.map (matrixDef_770 p (e + 1))) + matrixLinearDef_900 (M := M) (A.tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e)) := by
  have hL := convex_measure_eq_of_matrix_lem_64 (matrixDef_328 p.2 (-p.1) e) (A.tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e))
  rw [combinatorics_graph_eq_lem_6244 (polynomial_rings_ne_zero_lem_112 hp), inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm,
    ← matrix_linear_prop_lem_1500 hp] at hL
  rw [hL]
  exact convex_measure_eq_of_matrix_lem_64 _ A

theorem combinatorics_graph_le_lem_326 {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.tensorLiouvilleDef_10 (matrixDef_328 α β e)).map (matrixDef_770 p e) ≤ A.map (matrixDef_770 p (e + 1)) :=
  (matrix_linear_le_of_matrix_lem_14 h (combinatorics_graph_eq_lem_5736 p α β e) _).trans (matrix_le_lem_6 _ ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 _).l_u_le A))

theorem coeff_eq_lem_284 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (matrixDef_770 p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (matrix_linear_le_of_matrix_lem_14 hαβ (combinatorics_graph_eq_lem_5736 p α β e) _).trans (matrix_le_lem_6 _ (h α β e))

theorem combinatorics_graph_eventually_lem_40 {s s' : OnePoint K} (h : s' ≠ s) : (IsConvexMeasureExistsPred2 s).2 * (IsConvexMeasureExistsPred2 s').1 + -(IsConvexMeasureExistsPred2 s).1 * (IsConvexMeasureExistsPred2 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [IsConvexMeasureExistsPred2, ← sub_eq_add_neg, sub_eq_zero]

theorem combinatorics_graph_ne_zero_lem_120 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (IsConvexMeasureExistsPred2 s).1 + β * (IsConvexMeasureExistsPred2 s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun coeff_ne_zero_of_val_lem => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := combinatorics_graph_eventually_lem_40 coeff_ne_zero_of_val_lem
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (IsConvexMeasureExistsPred2 s').2 * hs - (IsConvexMeasureExistsPred2 s).2 * hs'
  · linear_combination (IsConvexMeasureExistsPred2 s).1 * hs' - (IsConvexMeasureExistsPred2 s').1 * hs

private theorem matrix_linear_eq_lem_6206 {α β : K} {q : K[X]} {m : ℕ} (hq : CoreArithmeticDirectedNs2 q m) {e : ℕ} :
    matrixCoeffDef_6 ((C α * X + C β) * q) e (e + (m + 1)) = matrixDef_328 α β (e + m) * matrixCoeffDef_6 q e (e + m) := by
  rw [matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 (e' := e + m) _ (by have := hq.nat_deg_abs_le_lem_2; omega)]
  rfl

theorem CoreArithmeticDirectedNs2.combinatorics_graph_le_lem_1300 {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs2 q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.tensorLiouvilleDef_10 (matrixCoeffDef_6 q e (e + m))).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e) ≤ A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) (e + m)) := by
  induction h generalizing e with
  | one => simp [matrix_coeff_nat_deg_lt_lem]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (combinatorics_graph_ne_zero_lem_120 h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [matrix_linear_eq_lem_6206 hq, ← submodule_matrix_abs_lt_lem]
    exact (hs _).trans (combinatorics_graph_le_lem_326 hl A)

theorem coeff_mem_of_poly_card_lem (T : Finset (OnePoint K)) : ∃ q, CoreArithmeticDirectedNs2 q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), matrixLinearDef_900 A ≤ ∑ s ∈ T, matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e')) +
      matrixLinearDef_900 (M := M) (A.tensorLiouvilleDef_10 (matrixCoeffDef_6 q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [matrix_coeff_nat_deg_lt_lem]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (polynomial_rings_ne_zero_lem_112 (convex_measure_ne_zero_lem_80 s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, combinatorics_graph_eq_lem_3868 (convex_measure_ne_zero_lem_80 s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact tendsto_mono_exists_lem_2.monotone (combinatorics_graph_le_lem_326 (combinatorics_graph_eventually_lem_40 (ne_of_mem_of_not_mem ht hs)) A)
    · rw [submodule_matrix_abs_lt_lem, ← matrix_linear_eq_lem_6206 hq]

theorem card_sum_eq_zero_lem_2 (A : M.Sub (Fin 0)) : matrixLinearDef_900 A = 0 :=
  le_antisymm ((tendsto_mono_exists_lem_2.monotone le_top).trans (by simp [card_eq_lem_38])) ENNReal.toReal_nonneg

theorem sum_le_lem_676 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    matrixLinearDef_900 A ≤ ∑ s ∈ T, matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) T.card)) := by
  obtain ⟨q, -, H⟩ := coeff_mem_of_poly_card_lem (M := M) T
  simpa [card_sum_eq_zero_lem_2] using H 0 _ (zero_add _).symm A

theorem combinatorics_graph_prop_lem_612 [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ) : matrixLinearDef_900 A ≤ e * ρ := by
  have hi : {s | matrixLinearDef_900 (M := M) (A.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (sum_le_lem_676 T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem combinatorics_graph_prop_lem_562 [Infinite K] {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {ρ : ℝ}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ) (e : ℕ) : matrixLinearDef_900 (a.IsMatrixProdNeZeroPred e) ≤ e * ρ := by
  rw [core_arithmetic_eq_lem_14254]
  exact core_arithmetic_le_lem_4022 (core_arithmetic_le_lem_5522 h e) fun x => combinatorics_graph_prop_lem_612 ((x.2.combinatorics_graph_le_lem_1300 e).mono
    fun s hs => (tendsto_mono_exists_lem_2.monotone (hs _)).trans (matrix_linear_eq_of_mvpoly_poly_lem_12 s _))

theorem tendsto_prop_of_sum_lem {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem combinatorics_graph_prop_lem_1154 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {ρ C : ℝ}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ matrixLinearDef_900 (a e)) :
    Tendsto (fun s => matrixLinearDef_900 (M := M) (⨆ e, (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e))) cofinite (𝓝 ρ) := by
  have hV s := core_arithmetic_le_lem_4022 (M := M) (coeff_eq_lem_284 h (convex_measure_ne_zero_lem_80 s)).directed_le (matrix_linear_eq_of_mvpoly_poly_lem_12 s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - matrixLinearDef_900 (M := M) (⨆ e, (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (sum_le_lem_676 T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      tendsto_mono_exists_lem_2.monotone (le_iSup (fun e => (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (tendsto_prop_of_sum_lem (fun s => sub_nonneg.2 (hV s)) hT)

end CoreArithmeticDirectedNs
end ConvexMeasureNs2026
end PlacedTensorLiouville
