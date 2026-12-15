module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

theorem core_arithmetic_lt_lem_890 : L.matrix_linear_mem_of_mvpoly_poly_lem_134 L.n = core_arithmetic_iff_lem_206 L.Z := by
  simp [matrix_linear_mem_of_mvpoly_poly_lem_134, absDef_414]

theorem core_arithmetic_eq_lem_18042 {k : ℕ} (hk : k < L.n) (ω : towerBound) :
    L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω = (((core_arithmetic_iff_lem_206 (L.X k) ω + (L.s : ℤ) * L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [matrix_linear_mem_of_mvpoly_poly_lem_134, h, absDef_414]
  rw [h']

theorem core_arithmetic_le_lem_472 {k : ℕ} (hk : k ≤ L.n) (ω : towerBound) : 0 ≤ L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω ∧ L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.core_arithmetic_eq_lem_18042 h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.core_arithmetic_lt_lem_890]
    simp only [core_arithmetic_iff_lem_206, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem core_arithmetic_eq_lem_1426 {j : ℕ} (hj : j ≤ L.n) {ω ω' : towerBound}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (IsConvexMeasureExistsPred82 : L.Z ω = L.Z ω') :
    L.absDef_414 j ω = L.absDef_414 j ω' := by
  induction j with
  | zero => simp [absDef_414, core_arithmetic_iff_lem_206, IsConvexMeasureExistsPred82]
  | succ j ih =>
    simp only [absDef_414, core_arithmetic_iff_lem_206]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem core_arithmetic_lt_lem_198 (top : towerBound → ℤ) : L.small top L.n = top := by
  simp [small, absDef_412]

theorem core_arithmetic_eq_lem_214 (top : towerBound → ℤ) {k : ℕ} (hk : k < L.n) (ω : towerBound) :
    L.small top k ω =
      (((core_arithmetic_iff_lem_206 (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.CoreArithmeticNs3984 k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, absDef_412]
  rw [h']

theorem core_arithmetic_le_lem_5022 (top : towerBound → ℤ) {k : ℕ} (hk : k < L.n) (ω : towerBound) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.CoreArithmeticNs3984 k := by
  rw [L.core_arithmetic_eq_lem_214 top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem core_arithmetic_le_lem_2892 {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : towerBound) :
    0 ≤ L.coreArithmeticDef_1846 c ω ∧ L.coreArithmeticDef_1846 c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ core_arithmetic_iff_lem_206 L.R ω := Int.natCast_nonneg _
  have h1 : core_arithmetic_iff_lem_206 L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [core_arithmetic_iff_lem_206]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [coreArithmeticDef_1846] <;> omega

theorem core_arithmetic_eq_lem_21854 (top : towerBound → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : towerBound}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.absDef_412 top j ω = L.absDef_412 top j ω' := by
  induction j with
  | zero => simp [absDef_412, ht]
  | succ j ih =>
    simp only [absDef_412, core_arithmetic_iff_lem_206]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem core_arithmetic_le_lem_502 {k : ℕ} (hk : k ≤ L.n) :
    IsConvexMeasureEqPred184 (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.core_arithmetic_eq_lem_1426 (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem core_arithmetic_le_lem_4774 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    IsConvexMeasureEqPred184 (L.small (L.coreArithmeticDef_1846 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.core_arithmetic_eq_lem_21854 _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [coreArithmeticDef_1846, core_arithmetic_iff_lem_206, hR]

def IsCoreArithmeticEqPred2496 {k : ℕ} (hk : k < L.n) :=
  fun ω : towerBound => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))

theorem core_arithmetic_eq_lem_11834 {k : ℕ} (hk : k < L.n) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (L.X k) (L.IsCoreArithmeticEqPred2496 hk)) := by
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 L.deriv_norm_eventually_lem
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem core_arithmetic_lt_lem_724 {k : ℕ} (hk : k < L.n) : MatrixLinearNs1134 (L.X k) := (convex_measure_iff_lem_102.1 (L.core_arithmetic_eq_lem_11834 hk)).1

theorem core_arithmetic_eq_lem_13138 {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.IsCoreArithmeticEqPred2496 hk) :=
  (convex_measure_iff_lem_102.1 (L.core_arithmetic_eq_lem_11834 hk)).2.2

theorem core_arithmetic_eq_lem_2504 : MatrixLinearNs1134 L.Z :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (convex_measure_iff_lem_102.1 L.deriv_norm_eventually_lem).2.1

theorem convex_measure_eq_lem_1398 {Γ Δ Θ : Type} {A : towerBound → Γ} {B : towerBound → Δ} {C : towerBound → Θ} (h : IsConvexMeasureEqPred184 A B) (h' : IsConvexMeasureEqPred184 B C) :
    IsConvexMeasureEqPred184 A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem core_arithmetic_le_lem_628 {k : ℕ} (hk : k < L.n) :
    IsConvexMeasureEqPred184 (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.IsCoreArithmeticEqPred2496 hk) := by
  intro ω ω' h
  simp only [IsCoreArithmeticEqPred2496, Prod.mk.injEq] at h
  obtain ⟨hX, IsConvexMeasureExistsPred82, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) IsConvexMeasureExistsPred82
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem core_arithmetic_le_lem_582 {k : ℕ} (hk : k < L.n) :
    IsConvexMeasureEqPred184 (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.IsCoreArithmeticEqPred2496 hk) := by
  intro ω ω' h
  simp only [IsCoreArithmeticEqPred2496, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem core_arithmetic_eq_lem_11698 {k : ℕ} (hk : k < L.n) : Indep (L.X k) (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1))) :=
  (L.core_arithmetic_eq_lem_13138 hk).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    (convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (convex_measure_eq_lem_1398 (L.core_arithmetic_le_lem_502 (by omega)) (L.core_arithmetic_le_lem_628 hk)))

theorem core_arithmetic_eq_lem_11054 (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.coreArithmeticDef_1846 c) (k + 1)) :=
  (L.core_arithmetic_eq_lem_13138 hk).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    (convex_measure_eq_lem_1398 (L.core_arithmetic_le_lem_4774 c (by omega)) (L.core_arithmetic_le_lem_582 hk))

theorem norm_sum_le_lem_102 {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem core_arithmetic_lt_lem_46 (k : ℕ) : L.CoreArithmeticNs3984 k = L.u * L.M (k + 1) := by
  simp only [CoreArithmeticNs3984, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem core_arithmetic_lt_lem_14 (k : ℕ) : L.s ∣ L.CoreArithmeticNs3984 k := by
  simp only [s, CoreArithmeticNs3984]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.prop_fld_2184
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end CoreArithmeticNs884
end AnalyticZeroFree
