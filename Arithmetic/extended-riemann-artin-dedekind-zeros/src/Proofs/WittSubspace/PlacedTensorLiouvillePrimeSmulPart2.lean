module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem matrix_iff_lem [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  submodule_iff_lem_212 fun y => by simp [smul, Sub.map, convex_measure_eq_lem_5700]
theorem witt_subspace_iff_lem_2 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, convex_measure_eq_lem_5700]
theorem matrix_linear_eq_lem_26 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := witt_subspace_iff_lem_2.1 hy; exact S.1.smul_mem q hx
theorem witt_subspace_eq_lem_8 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem witt_subspace_eq_lem_20 (S : M.Sub ι) : S.smul 1 = S := submodule_iff_lem_212 fun y => by simp [witt_subspace_iff_lem_2]
theorem matrix_eq_lem_34 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  submodule_iff_lem_212 fun y => by simp [witt_subspace_iff_lem_2, mul_smul]
theorem matrix_eq_lem_2308 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  submodule_iff_lem_212 fun y => by simp [witt_subspace_iff_lem_2]
theorem witt_subspace_eq_lem_3362 (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.convex_measure_eq_lem_4092 B).smul q = (S.smul q).convex_measure_eq_lem_4092 (B.smul q) := by
  refine submodule_iff_lem_212 fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := witt_subspace_iff_lem_2.1 hy
    exact ⟨witt_subspace_iff_lem_2.2 ⟨_, h₁, rfl⟩, witt_subspace_iff_lem_2.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := witt_subspace_iff_lem_2.1 h₁
    obtain ⟨b, hb, artin_galois_le_lem_2990⟩ := witt_subspace_iff_lem_2.1 h₂
    exact witt_subspace_iff_lem_2.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun matrix_linear_eq_lem_13958) (congrFun artin_galois_le_lem_2990))⟩
theorem matrix_eq_lem_8 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine submodule_iff_lem_212 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := witt_subspace_iff_lem_2.1 hy
    exact submodule_iff_lem_6.2 fun i => witt_subspace_iff_lem_2.2 ⟨_, submodule_iff_lem_6.1 hx i, rfl⟩
  · choose a ha e using fun i => witt_subspace_iff_lem_2.1 (submodule_iff_lem_6.1 hy i)
    exact witt_subspace_iff_lem_2.2 ⟨fun i => a i (), submodule_iff_lem_6.2 ha, funext fun i => congrFun (e i) ()⟩
theorem witt_subspace_eq_of_matrix_lem_126 [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ tensorLiouvilleDef_10 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.tensorLiouvilleDef_10 t).smul q = S.smul q ⊓ (B.smul q).tensorLiouvilleDef_10 t := by
  refine submodule_iff_lem_212 fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := witt_subspace_iff_lem_2.1 hy
    exact ⟨witt_subspace_iff_lem_2.2 ⟨x, hx, rfl⟩, witt_subspace_iff_lem_2.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := witt_subspace_iff_lem_2.1 hy
  obtain ⟨b, hb, artin_galois_le_lem_2990⟩ := witt_subspace_iff_lem_2.1 hy'
  have hz : arithmeticAction M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [convex_measure_eq_lem_5700, smul_sub, artin_galois_le_lem_2990]⟩
  exact witt_subspace_iff_lem_2.2 ⟨x, ⟨hx, show arithmeticAction M.W t x ∈ B.1 from sub_eq_zero.1 (submodule_iff_lem_2.1 hz) ▸ hb⟩, rfl⟩
theorem witt_subspace_le_of_coprime_lem {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => submodule_matrix_iff_lem.2 ⟨_, witt_subspace_iff_lem_2.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    witt_subspace_iff_lem_2.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end CoreArithmeticNs170.Sub

namespace Closed2
open CoreArithmeticNs170.Sub
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem witt_subspace_mem_lem_540 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.matrix_mem_fld_2 _ _ hS
theorem witt_subspace_eq_lem_2484 (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.tensorPower t (S.smul q) = (T.tensorPower t S).smul q := convex_measure_eq_of_matrix_lem_154 t _ hS
private theorem witt_subspace_le_lem_30 (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [matrix_iff_lem, matrix_iff_lem, T.toCoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_388]; exact T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ le_sup_left

variable (T q t) in
structure HasHasseSchmidtDerivationKernel (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.tensorPower t S

namespace HasHasseSchmidtDerivationKernel
theorem tensorPower (h : T.HasHasseSchmidtDerivationKernel q t S) (s : ℝ) : T.HasHasseSchmidtDerivationKernel q t (T.tensorPower s S) :=
  ⟨T.submodule_lt_lem_10 s S h.mem, by rw [← witt_subspace_eq_lem_2484 s q h.mem, h.eq, ← core_arithmetic_eq_lem_15122 _ _ h.mem, ← core_arithmetic_eq_lem_15122 _ _ h.mem, add_comm]⟩
theorem abs_eq_lem_14 (h : T.HasHasseSchmidtDerivationKernel q t S) (h' : T.HasHasseSchmidtDerivationKernel q t S') : T.HasHasseSchmidtDerivationKernel q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [witt_subspace_eq_lem_8, h.eq, h'.eq, convex_measure_eq_lem_2176 t h.mem h'.mem]⟩
theorem map (h : T.HasHasseSchmidtDerivationKernel q t S) (g : Matrix κ ι ℤ) : T.HasHasseSchmidtDerivationKernel q t (S.map g) :=
  ⟨T.matrix_mem_fld_2 g S h.mem, by rw [matrix_eq_lem_2308, h.eq, convex_measure_eq_of_matrix_lem_154 t g h.mem]⟩
theorem convex_measure_eq_lem_4092 (h : T.HasHasseSchmidtDerivationKernel q t S) {B : T.Sub κ} (h' : T.HasHasseSchmidtDerivationKernel q t B) : T.HasHasseSchmidtDerivationKernel q t (S.convex_measure_eq_lem_4092 B) :=
  ⟨T.prop_fld_1370 S h.mem B h'.mem, by rw [witt_subspace_eq_lem_3362, h.eq, h'.eq, convex_measure_eq_lem_2482 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.HasHasseSchmidtDerivationKernel q t U) (ι : Type) [Fintype ι] : T.HasHasseSchmidtDerivationKernel q t (U.pow ι) :=
  ⟨Closed2.witt_subspace_mem_of_witt_lem h.mem, by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_8, h.eq, convex_measure_eq_lem_7308 t h.mem]⟩

variable (ho : T.HasHasseSchmidtDerivationKernel q t T.o)
include ho
theorem matrix_eq_lem_644 [DecidableEq ι] (h : T.HasHasseSchmidtDerivationKernel q t S) : S ⊓ tensorLiouvilleDef_10 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (convex_measure_le_lem_3230 (T.convex_measure_prop_of_matrix_lem_4 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).tensorPower φ
  have hA := h.abs_eq_lem_14 hP
  have e := T.toCoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_782 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.tensorPower φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← matrix_iff_lem, ← matrix_iff_lem, hA.eq, hP.eq, convex_measure_eq_lem_4098 t hA.mem hP.mem] at e
  have fin := matrix_linear_ne_lem_138 (core_arithmetic_le_lem_6302 φ h.mem) (tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem convex_measure_prop_of_matrix_lem_4 (h : T.HasHasseSchmidtDerivationKernel q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.HasHasseSchmidtDerivationKernel q t B) :
    T.HasHasseSchmidtDerivationKernel q t (S ⊓ B.tensorLiouvilleDef_10 g) := by
  classical
  refine ⟨T.convex_measure_prop_of_matrix_lem_4 g S h.mem B h'.mem, ?_⟩
  rw [witt_subspace_eq_of_matrix_lem_126 g (matrix_eq_lem_644 ho ((h.map g).abs_eq_lem_14 h')), h.eq, h'.eq, convex_measure_eq_of_matrix_lem_60 t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.HasHasseSchmidtDerivationKernel q t (U a)) (e : CoreArithmeticNs3316 ℤ A ι) :
    T.HasHasseSchmidtDerivationKernel q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | convex_measure_eq_lem_4092 e e' ih ih' => exact ih.convex_measure_eq_lem_4092 ih'
  | map g _ e ih => exact ih.map g
  | IsMatrixIffPred12 g e e' ih ih' => exact convex_measure_prop_of_matrix_lem_4 ho ih g ih'
theorem witt_subspace_prop_lem_666 {A : Type} {U : A → T.Sub Unit} (gen : T.toConvexMeasureNs1682.GeneralPosition U) (hU : ∀ a, T.HasHasseSchmidtDerivationKernel q t (U a))
    (hS : S ∈ T.L ι) : T.HasHasseSchmidtDerivationKernel q t S := by
  have hC := T.prop_fld_1106 ι hS
  refine ⟨hC, le_antisymm (T.toCoreArithmeticNs3872.core_arithmetic_le_lem_1474 fun ε hε => ?_)
    (T.toCoreArithmeticNs3872.core_arithmetic_le_lem_1474 fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.convex_measure_le_lem_2974 _ ((e.eval U).smul q) _).trans ((add_le_add (witt_subspace_le_lem_30 q S _) ?_).trans he.le)
    rw [hE.eq, convex_measure_eq_lem_4098 t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.convex_measure_le_lem_2974 _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (witt_subspace_le_lem_30 q _ S)).trans he.le)
    rw [hE.eq, convex_measure_eq_lem_4098 t hC hE.mem]
theorem witt_subspace_prop_lem_246 {A : Type} {U : A → T.Sub Unit} (gen : T.toConvexMeasureNs1682.GeneralPosition U) (hU : ∀ a, T.HasHasseSchmidtDerivationKernel q t (U a))
    (hS : S ∈ T.C ι) : T.HasHasseSchmidtDerivationKernel q t S := by
  have hW : ∀ ψ : ℝ, T.coreArithmeticDef_804 ψ (S.smul q) = T.coreArithmeticDef_804 ψ (T.tensorPower t S) := fun ψ => by
    have hP := (ho.pow ι).tensorPower (ψ - t)
    have hw := (witt_subspace_prop_lem_666 ho gen hU (core_arithmetic_le_lem_6302 (ψ - t) hS)).eq
    unfold coreArithmeticDef_804 at hw ⊢
    rwa [witt_subspace_eq_lem_8, hP.eq, convex_measure_eq_lem_2176 t hS hP.mem, ← core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_3976, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (convex_measure_le_lem_3230 (witt_subspace_mem_lem_540 q hS) (T.submodule_lt_lem_10 t S hS) fun φ => hW φ ▸ core_arithmetic_le_lem_3282 _ _)
    (convex_measure_le_lem_3230 (T.submodule_lt_lem_10 t S hS) (witt_subspace_mem_lem_540 q hS) fun φ => hW φ ▸ core_arithmetic_le_lem_3282 _ _)⟩
end HasHasseSchmidtDerivationKernel

theorem tendsto_eq_lem_278 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.tensorPower k S) (T.tensorPower φ (T.o.pow ι))) atTop (𝓝 0) := by
  have IsMatrixLinearExistsPred212 := T.tails _ (core_arithmetic_le_lem_6302 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.coreArithmeticDef_804 0 S) (T.tensorPower (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds IsMatrixLinearExistsPred212 (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.tensorPower φ (T.o.pow ι) = T.tensorPower k (T.tensorPower (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_3976]; congr 1; ring
  show _ ≤ T.rel (T.coreArithmeticDef_804 0 S) (T.tensorPower (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, convex_measure_eq_lem_4098 _ hS (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976)]
  exact T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (core_arithmetic_le_lem_3282 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.tensorPower 1 S)
include h
theorem coprime_abs_mem_lem (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.tensorPower k S := by
  induction k with
  | zero => simp [CoreArithmeticNs170.Sub.witt_subspace_eq_lem_20, convex_measure_mem_lem_46 hS]
  | succ k ih =>
    rw [pow_succ', CoreArithmeticNs170.Sub.matrix_eq_lem_34, ih, h _ (T.submodule_lt_lem_10 _ _ hS), ← core_arithmetic_eq_lem_15122 _ _ hS]
    congr 1; push_cast; ring
theorem witt_subspace_eq_of_coprime_lem_2 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (matrix_linear_eq_lem_26 q S) (convex_measure_le_lem_3230 hS (witt_subspace_mem_lem_540 q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (tendsto_eq_lem_278 hS φ) fun k => ?_) zero_le
  calc T.rel S (T.coreArithmeticDef_804 φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.tensorPower k S) (S.smul q ⊔ T.tensorPower φ (T.o.pow ι)) :=
        T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (by rw [← coprime_abs_mem_lem h hS k]; exact witt_subspace_le_of_coprime_lem hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.tensorPower k S) (T.tensorPower φ (T.o.pow ι)) := T.toCoreArithmeticNs3730.core_arithmetic_le_lem_1324 _ _ _ _
    _ = _ := by rw [T.toCoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078, zero_add]
theorem witt_subspace_eq_of_prime_lem_120 (hℓ : ℓ.Prime) : T.MatrixLinearNs ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← matrix_iff_lem, padicValInt.of_ne_one_ne_zero, ← coprime_abs_mem_lem h hS]
  nth_rw 1 [hr]
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_34, witt_subspace_eq_of_coprime_lem_2 h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end Closed2

end PlacedTensorLiouville
