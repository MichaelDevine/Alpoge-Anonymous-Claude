module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogPrimeZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

def zmodZmodDef_108 {matrix_linear_exists_lem_1364 : ℕ} (sumDef_204 : ℕ) (L : towerBound → ZMod matrix_linear_exists_lem_1364) : towerBound → ZMod sumDef_204 := fun ω => ((L ω).val : ZMod sumDef_204)

def zmodZmodDef_136 {matrix_linear_exists_lem_1364 : ℕ} (sumDef_204 v : ℕ) [NeZero v] (L : towerBound → ZMod matrix_linear_exists_lem_1364) : towerBound → Fin v :=
  fun ω => ⟨((L ω).val / sumDef_204) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem zmod_eq_lem_138 {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (sumDef_204 : ℕ) {x y : ZMod matrix_linear_exists_lem_1364} (h1 : x.val % sumDef_204 = y.val % sumDef_204)
    (h2 : x.val / sumDef_204 = y.val / sumDef_204) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val sumDef_204, ← Nat.mod_add_div y.val sumDef_204, h1, h2])

theorem zmod_lt_lem_40 {a sumDef_204 v : ℕ} (h_mem_hyp_18 : 0 < sumDef_204) (ha : a < sumDef_204 * v) : a / sumDef_204 < v :=
  (Nat.div_lt_iff_lt_mul h_mem_hyp_18).2 (by rwa [mul_comm] at ha)

def zmodDef_396 {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (sumDef_204 v : ℕ) [NeZero sumDef_204] [NeZero v] (h : sumDef_204 * v = matrix_linear_exists_lem_1364) :
    ZMod matrix_linear_exists_lem_1364 ≃ ZMod sumDef_204 × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod sumDef_204), ⟨(x.val / sumDef_204) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have h_mem_hyp_18 : 0 < sumDef_204 := Nat.pos_of_ne_zero (NeZero.ne sumDef_204)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h_eq_hyp_8490 := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at h_eq_hyp_8490
      rw [Nat.mod_eq_of_lt (zmod_lt_lem_40 h_mem_hyp_18 (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (zmod_lt_lem_40 h_mem_hyp_18 (h ▸ ZMod.val_lt y))] at h2
      exact zmod_eq_lem_138 sumDef_204 h_eq_hyp_8490 h2, by simp [ZMod.card, h]⟩)

theorem core_arithmetic_eq_of_zmod_lem_218 {κ : Type} [Fintype κ] [DecidableEq κ] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (sumDef_204 v : κ → ℕ)
    [∀ k, NeZero (sumDef_204 k)] [∀ k, NeZero (v k)] (h : ∀ k, sumDef_204 k * v k = matrix_linear_exists_lem_1364) (L : κ → towerBound → ZMod matrix_linear_exists_lem_1364)
    (hL : MatrixLinearNs1134 fun ω k => L k ω) :
    MatrixLinearNs1134 fun ω k => (zmodZmodDef_108 (sumDef_204 k) (L k) ω, zmodZmodDef_136 (sumDef_204 k) (v k) (L k) ω) := by
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hL (Equiv.piCongrRight fun k => zmodDef_396 (sumDef_204 k) (v k) (h k))

theorem zmod_eq_lem_846 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (P : ℕ) {matrix_linear_exists_lem_1364 sumDef_204 Ω v : ℕ} [NeZero sumDef_204] [NeZero v]
    (hA : sumDef_204 * v = matrix_linear_exists_lem_1364) (h_step_hyp_61992 : Ω ∣ sumDef_204) (h_ne_zero_hyp_572 : 0 < Ω) (L : towerBound → ZMod matrix_linear_exists_lem_1364) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (((zmodZmodDef_108 sumDef_204 L ω).val : ZMod P), (zmodZmodDef_108 sumDef_204 L ω).val / Ω, zmodZmodDef_136 sumDef_204 v L ω)) =
      IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := h_step_hyp_61992
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => zmod_lt_lem_40 hpos (ZMod.val_lt _)
  have log_height_le_lem_26 : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ h_ne_zero_hyp_572]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply convex_measure_eq_lem_5488
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmodZmodDef_108, zmodZmodDef_136, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmodZmodDef_108, zmodZmodDef_136, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [log_height_le_lem_26 (L ω).val, log_height_le_lem_26 (L ω').val, hc, hr]⟩

theorem zmod_eq_lem_876 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (P : ℕ) {matrix_linear_exists_lem_1364 Ω v' : ℕ} [NeZero matrix_linear_exists_lem_1364]
    (hB : matrix_linear_exists_lem_1364 = Ω * v') (L : towerBound → ZMod matrix_linear_exists_lem_1364) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = IsMvpolyPolyIdealEqZeroPred12 W (IsLogPrimeZmodLePred P Ω v' L) := by
  subst hB
  have h_ne_zero_hyp_572 : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have abs_sum_le_lem_246 : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => zmod_lt_lem_40 h_ne_zero_hyp_572 (ZMod.val_lt _)
  apply convex_measure_eq_lem_5488
  · intro ω ω' h
    simp only [IsLogPrimeZmodLePred, mvpoly_poly_eq_lem_28, matrixLinearDef_666, core_arithmetic_iff_lem_206, zmodZmodDef_194, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [IsLogPrimeZmodLePred, mvpoly_poly_eq_lem_28, matrixLinearDef_666, core_arithmetic_iff_lem_206, zmodZmodDef_194, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end AnalyticZeroFree
