module
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbsLe1140
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticZmod

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

def IsZmodZmodLtPred2 {MatrixLinearNs972 : ℕ} (T : towerBound → ZMod MatrixLinearNs972) (j : ℕ) : towerBound → ℤ := if j < L.n then core_arithmetic_iff_lem_206 (L.X j) else core_arithmetic_iff_lem_206 T

def zmodDef_160 : towerBound → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def zmodDef_32 : towerBound → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))

theorem combinatorics_graph_lt_lem_262 : MatrixLinearNs1134 L.zmodDef_160 ∧ MatrixLinearNs1134 L.zmodDef_32 ∧ Indep L.zmodDef_160 L.zmodDef_32 :=
  convex_measure_iff_lem_102.mp L.deriv_norm_eventually_lem

theorem combinatorics_graph_eq_lem_900 {j : ℕ} (hj : j < L.n) : MatrixLinearNs1134 (L.X j) :=
  ((convex_measure_iff_lem_316 (E := fun k : Fin L.n => L.X k)).mp L.combinatorics_graph_lt_lem_262.1).1 ⟨j, hj⟩

theorem combinatorics_graph_eq_lem_2266 : MatrixLinearNs1134 L.Z :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))) L.combinatorics_graph_lt_lem_262.2.1

theorem combinatorics_graph_eq_lem_4968 : MatrixLinearNs1134 L.R :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))
    (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := L.Z) L.combinatorics_graph_lt_lem_262.2.1)

theorem combinatorics_graph_eq_lem_1672 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L.zmodDef_160 L.Z) :=
  convex_measure_iff_lem_102.mpr ⟨L.combinatorics_graph_lt_lem_262.1, L.combinatorics_graph_eq_lem_2266,
    L.combinatorics_graph_lt_lem_262.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem zmod_lt_lem_50 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L.zmodDef_160 L.R) :=
  convex_measure_iff_lem_102.mpr ⟨L.combinatorics_graph_lt_lem_262.1, L.combinatorics_graph_eq_lem_4968,
    L.combinatorics_graph_lt_lem_262.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def IsZmodLtPred4 {MatrixLinearNs972 : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod MatrixLinearNs972 →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod MatrixLinearNs972) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surj_prop_lem_28 {MatrixLinearNs972 : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.IsZmodLtPred4 (MatrixLinearNs972 := MatrixLinearNs972) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [IsZmodLtPred4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem combinatorics_graph_prop_of_zmod_lem_8 {MatrixLinearNs972 : ℕ} [NeZero MatrixLinearNs972] (T : towerBound → ZMod MatrixLinearNs972) (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L.zmodDef_160 T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.IsZmodZmodLtPred2 T j) (zmodDef_296 (L.n + 1) (L.IsZmodZmodLtPred2 T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := MatrixLinearNs1134.comp hT (convex_measure_prop_of_surj_lem_8 (L.IsZmodLtPred4 j hjn) (L.surj_prop_lem_28 j hjn))
    have hI := (convex_measure_iff_lem_102.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [IsZmodZmodLtPred2, if_pos hjn, core_arithmetic_iff_lem_206]
      simp only [Function.comp, IsZmodLtPred4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mvpoly_poly_eq_lem_28, zmodDef_160] at h
      rw [h]
    · simp only [Function.comp, IsZmodLtPred4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mvpoly_poly_eq_lem_28, zmodDef_160,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [zmodDef_296, IsZmodZmodLtPred2]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [core_arithmetic_iff_lem_206]
        rw [this]
      · rw [if_neg hlt]
        simp only [core_arithmetic_iff_lem_206, h2]
  · have hloc : Loc (L.IsZmodZmodLtPred2 T j) := by
      simp only [IsZmodZmodLtPred2, if_neg hjn]
      exact Loc.comp (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hT).1 (fun x : ZMod MatrixLinearNs972 => ((x.val : ℕ) : ℤ))
    exact (ConvexMeasureNs72.convex_measure_eq_lem_6748 hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem combinatorics_graph_eq_lem_756 : L.matrix_linear_mem_of_mvpoly_poly_lem_134 L.n = core_arithmetic_iff_lem_206 L.Z := by
  simp [matrix_linear_mem_of_mvpoly_poly_lem_134, absDef_414]

theorem combinatorics_graph_le_lem_2096 (top : towerBound → ℤ) : L.small top L.n = top := by
  simp [small, absDef_412]

theorem combinatorics_graph_le_lem_688 (k : ℕ) : (L.B₀ : ℝ) ≤ L.CoreArithmeticNs3984 k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem zmod_exists_lem_68 : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem card_exists_lem_28 {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : towerBound → (Fin (L.n + 1) → ZMod m), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ matrixLinearDef_666 m (L.IsCoreArithmeticLtPred26 k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := core_arithmetic_prop_of_zmod_lem_28 L.n k m hk (L.s : ℤ) 1 (L.IsZmodZmodLtPred2 L.Z) (L.IsCoreArithmeticLtPred26 k)
    (fun j => if j < L.n then (m : ℝ) / L.CoreArithmeticNs3984 j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.CoreArithmeticNs3984 j, inferInstance, L.X j, L.combinatorics_graph_eq_lem_900 hjn, by simp [IsZmodZmodLtPred2, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.combinatorics_graph_eq_lem_2266, by simp [IsZmodZmodLtPred2, hjn], by simp [hjn]⟩)
    (fun j hj => L.combinatorics_graph_prop_of_zmod_lem_8 L.Z L.combinatorics_graph_eq_lem_1672 hj)
    (fun j hj => by simp [IsCoreArithmeticLtPred26, IsZmodZmodLtPred2, hj, show j < L.n by omega])
    (fun matrix_linear_eq_lem_14132 => by simp [IsCoreArithmeticLtPred26, IsZmodZmodLtPred2, show ¬ L.n < k by omega, combinatorics_graph_eq_lem_756])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun ω => ?_)) (L.card_ne_lem_30 hjn)
      have e1 : L.IsCoreArithmeticLtPred26 k j = L.matrix_linear_mem_of_mvpoly_poly_lem_134 j := by simp [IsCoreArithmeticLtPred26, show ¬ j < k by omega]
      have e2 : L.IsZmodZmodLtPred2 L.Z j = core_arithmetic_iff_lem_206 (L.X j) := by simp [IsZmodZmodLtPred2, hjn]
      have matrix_linear_eq_lem_9940 : (if j + 1 = L.n then (1 : ℤ) * L.IsCoreArithmeticLtPred26 k L.n ω else L.IsCoreArithmeticLtPred26 k (j + 1) ω) =
          L.matrix_linear_mem_of_mvpoly_poly_lem_134 (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [IsCoreArithmeticLtPred26, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [IsCoreArithmeticLtPred26, show ¬ j + 1 < k by omega]
      rw [e1, e2, matrix_linear_eq_lem_9940])
  refine ⟨E, h_step_hyp_57612, le_trans h_le_hyp_11748 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.CoreArithmeticNs3984 j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.zmod_exists_lem_68 (L.combinatorics_graph_le_lem_688 j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem card_exists_lem_40 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : towerBound → (Fin (L.n + 1) → ZMod m), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ matrixLinearDef_666 m (L.IsCoreArithmeticLtPred8 c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := core_arithmetic_prop_of_zmod_lem_28 L.n k m hk (L.q₀ : ℤ) c (L.IsZmodZmodLtPred2 L.R) (L.IsCoreArithmeticLtPred8 c k)
    (fun j => if j < L.n then (m : ℝ) / L.CoreArithmeticNs3984 j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.CoreArithmeticNs3984 j, inferInstance, L.X j, L.combinatorics_graph_eq_lem_900 hjn, by simp [IsZmodZmodLtPred2, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.combinatorics_graph_eq_lem_4968, by simp [IsZmodZmodLtPred2, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.combinatorics_graph_prop_of_zmod_lem_8 L.R L.zmod_lt_lem_50 hj)
    (fun j hj => by simp [IsCoreArithmeticLtPred8, IsZmodZmodLtPred2, hj, show j < L.n by omega])
    (fun matrix_linear_eq_lem_14132 => by simp [IsCoreArithmeticLtPred8, IsZmodZmodLtPred2, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun ω => ?_)) (L.core_arithmetic_ne_lem_140 hc hjn)
      have e1 : L.IsCoreArithmeticLtPred8 c k j = L.small (L.coreArithmeticDef_1846 c) j := by
        simp [IsCoreArithmeticLtPred8, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.IsZmodZmodLtPred2 L.R j = core_arithmetic_iff_lem_206 (L.X j) := by simp [IsZmodZmodLtPred2, hjn]
      have matrix_linear_eq_lem_9940 : (if j + 1 = L.n then c * L.IsCoreArithmeticLtPred8 c k L.n ω else L.IsCoreArithmeticLtPred8 c k (j + 1) ω) =
          L.small (L.coreArithmeticDef_1846 c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, combinatorics_graph_le_lem_2096]
          simp [IsCoreArithmeticLtPred8, coreArithmeticDef_1846, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [IsCoreArithmeticLtPred8, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, matrix_linear_eq_lem_9940])
  refine ⟨E, h_step_hyp_57612, le_trans h_le_hyp_11748 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.CoreArithmeticNs3984 i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.zmod_exists_lem_68 (L.combinatorics_graph_le_lem_688 i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end CoreArithmeticNs884
end AnalyticZeroFree
