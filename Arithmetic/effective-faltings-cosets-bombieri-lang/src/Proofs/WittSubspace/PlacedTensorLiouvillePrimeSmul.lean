module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem matrix_iff_lem [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem witt_subspace_iff_lem_2 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, polynomial_rings_iff_lem_6, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
theorem matrix_linear_eq_lem_26 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := witt_subspace_iff_lem_2.1 hy
  e ▸ S.1.smul_mem q hx
theorem witt_subspace_eq_lem_8 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := core_arithmetic_prop_of_matrix_lem_2 _ S S'
theorem witt_subspace_eq_lem_20 (S : M.Sub ι) : S.smul 1 = S := by classical rw [matrix_iff_lem, one_smul, matrix_eq_lem]
theorem matrix_eq_lem_34 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [matrix_iff_lem, matrix_eq_lem_46, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem matrix_eq_lem_2308 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [matrix_iff_lem, matrix_eq_lem_46, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem witt_subspace_eq_lem_3362 (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.convex_measure_eq_lem_4092 B).smul q = (S.smul q).convex_measure_eq_lem_4092 (B.smul q) := by
  classical
  rw [matrix_iff_lem, matrix_iff_lem, matrix_iff_lem, ← matrix_eq_lem_878, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem matrix_eq_lem_8 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [witt_subspace_iff_lem_2, submodule_iff_lem_6]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem witt_subspace_eq_of_matrix_lem_126 [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ tensorLiouvilleDef_10 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.tensorLiouvilleDef_10 t).smul q = S.smul q ⊓ (B.smul q).tensorLiouvilleDef_10 t := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [witt_subspace_iff_lem_2, matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : arithmeticAction M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ matrix_linear_iff_lem_16.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, matrix_linear_iff_of_matrix_lem.2 (submodule_iff_lem_2.2 (by
        rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (submodule_iff_lem_2.1 this) ▸ hb⟩, rfl⟩
theorem witt_subspace_le_of_coprime_lem {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => submodule_matrix_iff_lem.2
    ⟨_, witt_subspace_iff_lem_2.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, witt_subspace_iff_lem_2.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end CoreArithmeticNs170.Sub

namespace Closed2
open CoreArithmeticNs170.Sub
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem witt_subspace_mem_lem_540 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.matrix_mem_fld_2 _ S hS
theorem witt_subspace_eq_lem_2484 (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.tensorPower t (S.smul q) = (T.tensorPower t S).smul q := convex_measure_eq_of_matrix_lem_154 t _ hS

variable (T q t) in
structure HasHasseSchmidtDerivationKernel (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.tensorPower t S

namespace HasHasseSchmidtDerivationKernel
theorem tensorPower (h : T.HasHasseSchmidtDerivationKernel q t S) (s : ℝ) : T.HasHasseSchmidtDerivationKernel q t (T.tensorPower s S) :=
  ⟨T.submodule_lt_lem_10 s S h.mem, by rw [← witt_subspace_eq_lem_2484 s q h.mem, h.eq, ← core_arithmetic_eq_lem_15122 _ _ h.mem, ← core_arithmetic_eq_lem_15122 _ _ h.mem, add_comm]⟩
theorem abs_eq_lem_14 (h : T.HasHasseSchmidtDerivationKernel q t S) (h' : T.HasHasseSchmidtDerivationKernel q t S') : T.HasHasseSchmidtDerivationKernel q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [witt_subspace_eq_lem_8, h.eq, h'.eq, convex_measure_eq_lem_2176 t h.mem h'.mem]⟩
theorem map (h : T.HasHasseSchmidtDerivationKernel q t S) (g : Matrix κ ι ℤ) : T.HasHasseSchmidtDerivationKernel q t (S.map g) :=
  ⟨T.matrix_mem_fld_2 g S h.mem, by rw [matrix_eq_lem_2308, h.eq, convex_measure_eq_of_matrix_lem_154 t g h.mem]⟩
theorem convex_measure_eq_lem_4092 (h : T.HasHasseSchmidtDerivationKernel q t S) {B : T.Sub κ} (h' : T.HasHasseSchmidtDerivationKernel q t B) : T.HasHasseSchmidtDerivationKernel q t (S.convex_measure_eq_lem_4092 B) :=
  ⟨T.prop_fld_1370 S h.mem B h'.mem, by rw [witt_subspace_eq_lem_3362, h.eq, h'.eq, convex_measure_eq_lem_2482 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.HasHasseSchmidtDerivationKernel q t U) (ι : Type) [Fintype ι] : T.HasHasseSchmidtDerivationKernel q t (U.pow ι) :=
  ⟨witt_subspace_mem_of_witt_lem h.mem, by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_8, h.eq, convex_measure_eq_lem_7308 t h.mem]⟩

variable (ho : T.HasHasseSchmidtDerivationKernel q t T.o)
include ho
theorem matrix_eq_lem_644 [DecidableEq ι] (h : T.HasHasseSchmidtDerivationKernel q t S) : S ⊓ tensorLiouvilleDef_10 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (convex_measure_le_lem_3230 (T.convex_measure_prop_of_matrix_lem_4 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).tensorPower φ
  have hS := h.abs_eq_lem_14 hB
  have e := T.core_arithmetic_eq_of_matrix_lem_782 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.tensorPower φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← matrix_iff_lem, ← matrix_iff_lem, hB.eq, hS.eq, convex_measure_eq_lem_4098 t hS.mem hB.mem] at e
  have fin := matrix_linear_ne_lem_138 (core_arithmetic_le_lem_6302 φ h.mem) (tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem convex_measure_prop_of_matrix_lem_4 (h : T.HasHasseSchmidtDerivationKernel q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.HasHasseSchmidtDerivationKernel q t B) :
    T.HasHasseSchmidtDerivationKernel q t (S ⊓ B.tensorLiouvilleDef_10 g) := by
  classical
  exact ⟨T.convex_measure_prop_of_matrix_lem_4 g S h.mem B h'.mem, by
    rw [witt_subspace_eq_of_matrix_lem_126 g (ho.matrix_eq_lem_644 ((h.map g).abs_eq_lem_14 h')), h.eq, h'.eq, convex_measure_eq_of_matrix_lem_60 t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.HasHasseSchmidtDerivationKernel q t (U a)) (e : CoreArithmeticNs3316 ℤ A ι) :
    T.HasHasseSchmidtDerivationKernel q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | convex_measure_eq_lem_4092 _ _ ih ih' => exact ih.convex_measure_eq_lem_4092 ih'
  | map g _ _ ih => exact ih.map g
  | IsMatrixIffPred12 g _ _ ih ih' => exact ho.convex_measure_prop_of_matrix_lem_4 ih g ih'
theorem witt_subspace_prop_lem_666 {A : Type} {U : A → T.Sub Unit} (gen : T.toConvexMeasureNs1682.GeneralPosition U) (hU : ∀ a, T.HasHasseSchmidtDerivationKernel q t (U a))
    (hS : S ∈ T.L ι) : T.HasHasseSchmidtDerivationKernel q t S := by
  have hC := T.prop_fld_1106 ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.core_arithmetic_le_lem_1474 fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.convex_measure_le_lem_2974 _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.convex_measure_le_of_mono_lem _ _ _
  · rw [hE.eq, convex_measure_eq_lem_4098 t hE.mem hC]
  · rw [hE.eq, convex_measure_eq_lem_4098 t hC hE.mem]
  · exact T.convex_measure_le_of_mono_lem _ _ _
theorem witt_subspace_prop_lem_246 {A : Type} {U : A → T.Sub Unit} (gen : T.toConvexMeasureNs1682.GeneralPosition U) (hU : ∀ a, T.HasHasseSchmidtDerivationKernel q t (U a))
    (hS : S ∈ T.C ι) : T.HasHasseSchmidtDerivationKernel q t S := by
  have hw : ∀ φ, (T.coreArithmeticDef_804 φ S).smul q = T.tensorPower t (T.coreArithmeticDef_804 φ S) := fun φ => (ho.witt_subspace_prop_lem_666 gen hU (core_arithmetic_le_lem_6302 φ hS)).eq
  have hq := witt_subspace_mem_lem_540 q hS
  have ht := T.submodule_lt_lem_10 t S hS
  refine ⟨hS, le_antisymm (convex_measure_le_lem_3230 hq ht fun φ => ?_) (convex_measure_le_lem_3230 ht hq fun φ => ?_)⟩
  · rw [coreArithmeticDef_804, T.core_arithmetic_eq_lem_20178 t φ S hS, ← coreArithmeticDef_804, ← hw]
    exact matrix_le_lem_6 _ (core_arithmetic_le_lem_3282 _ S)
  · refine ((submodule_abs_le_lem_32 t hS (matrix_linear_le_lem_758 φ hS)).2 (core_arithmetic_le_lem_3282 φ S)).trans ?_
    rw [← hw, coreArithmeticDef_804, witt_subspace_eq_lem_8]
    exact sup_le_sup_left (matrix_linear_eq_lem_26 _ _) _
end HasHasseSchmidtDerivationKernel

theorem tendsto_eq_lem_278 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.tensorPower k S) (T.tensorPower φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (core_arithmetic_le_lem_6302 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_3976, convex_measure_eq_lem_4098 _ hS (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976)]
  simpa using T.convex_measure_le_lem_2076 (core_arithmetic_le_lem_3282 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.tensorPower 1 S)
include h
theorem coprime_abs_mem_lem (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.tensorPower k S := by
  induction k with
  | zero => rw [pow_zero, CoreArithmeticNs170.Sub.witt_subspace_eq_lem_20, Nat.cast_zero, convex_measure_mem_lem_46 hS]
  | succ k ih => rw [pow_succ', CoreArithmeticNs170.Sub.matrix_eq_lem_34, ih, h _ (T.submodule_lt_lem_10 _ S hS), ← core_arithmetic_eq_lem_15122 _ _ hS, Nat.cast_succ, add_comm]
theorem witt_subspace_eq_of_coprime_lem_2 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (matrix_linear_eq_lem_26 q S) (convex_measure_le_lem_3230 hS (witt_subspace_mem_lem_540 q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_eq_lem_278 hS φ) fun k => ?_
  have e := witt_subspace_le_of_coprime_lem (hq.pow_right (n := k)) S
  rw [coprime_abs_mem_lem h hS] at e
  refine (T.convex_measure_le_lem_2076 e _).trans ((T.core_arithmetic_le_lem_1324 _ _ _ _).trans ?_)
  rw [T.matrix_linear_eq_zero_lem_1078, zero_add]
theorem witt_subspace_eq_of_prime_lem_120 (hℓ : ℓ.Prime) : T.MatrixLinearNs ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← matrix_iff_lem, ← coprime_abs_mem_lem h hS]
  nth_rw 1 [e]
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_34, witt_subspace_eq_of_coprime_lem_2 h hq' hS]
end Prime
end Closed2

end PlacedTensorLiouville
