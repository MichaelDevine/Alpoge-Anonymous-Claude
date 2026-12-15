module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumEqDerivPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart24
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2994Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem CoreArithmeticNs1646.tensor_liouville_le_lem_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1646 S T) : TensorRestricts S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem CoreArithmeticNs1646.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : CoreArithmeticNs1646 S T)
    (h' : CoreArithmeticNs1646 T U) : CoreArithmeticNs1646 S U :=
  core_arithmetic_iff_lem_758.2 ((core_arithmetic_iff_lem_758.1 h).trans (core_arithmetic_iff_lem_758.1 h'))

protected theorem CoreArithmeticNs1646.core_arithmetic_prop_lem_12 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : CoreArithmeticNs1646 S T :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.core_arithmetic_prop_lem_12 _ (fun _ _ => intCast_mem _ _) g h)

theorem CoreArithmeticNs1646.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : CoreArithmeticNs1646 S T :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.sub' g h)

theorem CoreArithmeticNs1646.extend_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : CoreArithmeticNs1646 S T :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.extend_2 e he h h0)

protected theorem CoreArithmeticNs1646.core_arithmetic_eq_lem_114 (S : (∀ v, X v) → ℚ) : CoreArithmeticNs1646 S S := CoreArithmeticNs1646.sub' (fun _ x => x) fun _ => rfl

protected theorem CoreArithmeticNs1646.tensorKronecker {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1646 S T) (h' : CoreArithmeticNs1646 S' T') :
    CoreArithmeticNs1646 (tensorKronecker S S') (tensorKronecker T T') :=
  core_arithmetic_iff_lem_758.2 ((core_arithmetic_iff_lem_758.1 h).tensorKronecker (core_arithmetic_iff_lem_758.1 h'))

protected theorem CoreArithmeticNs1646.sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, CoreArithmeticNs1646 (S i) (T i)) :
    CoreArithmeticNs1646 (sum_eq_lem_390 S) (sum_eq_lem_390 T) :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.sum_eq_lem_390 fun i => core_arithmetic_iff_lem_758.1 (h i))

protected theorem CoreArithmeticNs1646.tensorPower {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1646 S T) (n : ℕ) : CoreArithmeticNs1646 (tensorPower n S) (tensorPower n T) :=
  CoreArithmeticNs1646.sum_eq_lem_390 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem CoreArithmeticNs1646.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1646 S T)
    (f : V → V') : CoreArithmeticNs1646 (push f S) (push f T) :=
  core_arithmetic_iff_lem_758.2 ((core_arithmetic_iff_lem_758.1 h).push f)

theorem CoreArithmeticNs1646.witt_subspace_eq_lem_48 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs1646 S T) (hT : Integral T) :
    Integral S :=
  core_arithmetic_iff_lem_102.2 ((core_arithmetic_iff_lem_758.1 h).convex_measure_mem_lem_12 (core_arithmetic_iff_lem_102.1 hT))

protected theorem CoreArithmeticNs1646.core_arithmetic_prop_lem_8 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, CoreArithmeticNs1646 (S i) T) :
    CoreArithmeticNs1646 (∑ i, S i) (PlacedTensorLiouville.tensorKronecker (core_arithmetic_prop_lem_1934 (A := ι) univ) T) :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.core_arithmetic_prop_lem_8 fun i => core_arithmetic_iff_lem_758.1 (h i))

theorem CoreArithmeticNs1646.sum_eq_lem_600 {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    CoreArithmeticNs1646 (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (val_iff_lem_392 u G) :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.sum_eq_lem_600 u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem core_arithmetic_lt_lem_402 {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem TensorRestricts.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : TensorRestricts S T)
    (h' : TensorRestricts T U) : TensorRestricts S U :=
  core_arithmetic_iff_lem_614.2 ((core_arithmetic_iff_lem_614.1 h).trans (core_arithmetic_iff_lem_614.1 h'))

protected theorem TensorRestricts.core_arithmetic_prop_lem_12 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : TensorRestricts S T :=
  core_arithmetic_iff_lem_614.2 (CoreArithmeticNs2994.core_arithmetic_prop_lem_12 a (fun _ _ => Subring.mem_top _) g h)

theorem TensorRestricts.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : TensorRestricts S T := (CoreArithmeticNs1646.sub' g h).tensor_liouville_le_lem_2

protected theorem TensorRestricts.core_arithmetic_eq_lem_114 (S : (∀ v, X v) → ℚ) : TensorRestricts S S := (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 S).tensor_liouville_le_lem_2

protected theorem TensorRestricts.tensorKronecker {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : TensorRestricts S T) (h' : TensorRestricts S' T') : TensorRestricts (tensorKronecker S S') (tensorKronecker T T') :=
  core_arithmetic_iff_lem_614.2 ((core_arithmetic_iff_lem_614.1 h).tensorKronecker (core_arithmetic_iff_lem_614.1 h'))

protected theorem TensorRestricts.sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, TensorRestricts (S i) (T i)) :
    TensorRestricts (sum_eq_lem_390 S) (sum_eq_lem_390 T) :=
  core_arithmetic_iff_lem_614.2 (CoreArithmeticNs2994.sum_eq_lem_390 fun i => core_arithmetic_iff_lem_614.1 (h i))

protected theorem TensorRestricts.tensorPower {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S T) (n : ℕ) : TensorRestricts (tensorPower n S) (tensorPower n T) :=
  TensorRestricts.sum_eq_lem_390 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem TensorRestricts.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S T)
    (f : V → V') : TensorRestricts (push f S) (push f T) :=
  core_arithmetic_iff_lem_614.2 ((core_arithmetic_iff_lem_614.1 h).push f)

protected theorem TensorRestricts.core_arithmetic_prop_lem_8 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, TensorRestricts (S i) T) :
    TensorRestricts (∑ i, S i) (PlacedTensorLiouville.tensorKronecker (core_arithmetic_prop_lem_1934 (A := ι) univ) T) :=
  core_arithmetic_iff_lem_614.2 (CoreArithmeticNs2994.core_arithmetic_prop_lem_8 fun i => core_arithmetic_iff_lem_614.1 (h i))

theorem TensorRestricts.sum_eq_lem_600 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    TensorRestricts (fun z => ∑ t, a (z u) t * G t z) (val_iff_lem_392 u G) :=
  core_arithmetic_iff_lem_614.2 (CoreArithmeticNs2994.sum_eq_lem_600 u a (fun _ _ => Subring.mem_top _) G)

protected theorem TensorRestricts.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : TensorRestricts (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact TensorRestricts.core_arithmetic_prop_lem_12 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem TensorRestricts.matrix_linear_ne_zero_lem_18 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (sum_eq_zero_lem_202 A))

theorem TensorRestricts.prod_eq_lem [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    TensorRestricts (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : TensorRestricts (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    TensorRestricts.core_arithmetic_prop_lem_12 a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (TensorRestricts.smul _ T)

protected theorem TensorRestricts.tensor_liouville_prop_lem_2 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : TensorRestricts T (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, TensorRestricts (S a) one := fun a =>
    (TensorRestricts.smul _ _).trans (TensorRestricts.prod_eq_lem (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have h_abs_hyp_36 : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right core_arithmetic_eq_lem_15176.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => h_abs_hyp_36 a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (TensorRestricts.core_arithmetic_prop_lem_8 hS).trans (TensorRestricts.sub' (fun _ z => z.1) fun z => mul_one _)

theorem TensorRestricts.card_lt_lem_4 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : TensorRestricts S T) :
    ∃ q : ℕ, 0 < q ∧ CoreArithmeticNs1646 ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, IsConvexMeasureExistsPred82⟩ := core_arithmetic_lt_lem_402 fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, core_arithmetic_iff_lem_758.2 ⟨fun v x y => q * A v x y, fun v x y => IsConvexMeasureExistsPred82 ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, tensorLiouvilleDef_120, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem core_arithmetic_eq_lem_7338 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : core_arithmetic_prop_lem_1934 S z = 1 :=
  ite_eq_left h

private theorem core_arithmetic_eq_zero_lem_478 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : core_arithmetic_prop_lem_1934 S z = 0 :=
  ite_eq_right h

theorem core_arithmetic_ne_zero_lem_108 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : tensorKronecker S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem core_arithmetic_ne_zero_lem_310 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    sum_eq_lem_390 T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem core_arithmetic_ne_zero_lem_650 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : tensorPower n T ≠ 0 :=
  core_arithmetic_ne_zero_lem_310 (X := fun _ : Fin n => X) fun _ => hT

theorem core_arithmetic_ne_zero_lem_100 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem core_arithmetic_ne_zero_lem_664 {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : core_arithmetic_prop_lem_1934 (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [core_arithmetic_prop_lem_1934]⟩

protected theorem Integral.tensorKronecker {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (tensorKronecker S T) :=
  core_arithmetic_iff_lem_102.2 fun _ => mul_mem (core_arithmetic_iff_lem_102.1 hS _) (core_arithmetic_iff_lem_102.1 hT _)

protected theorem Integral.sum_eq_lem_390 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (sum_eq_lem_390 T) :=
  core_arithmetic_iff_lem_102.2 fun _ => prod_mem fun i _ => core_arithmetic_iff_lem_102.1 (h i) _

protected theorem Integral.tensorPower {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (tensorPower n T) :=
  Integral.sum_eq_lem_390 (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem core_arithmetic_exists_lem_546 {A : Type} [DecidableEq A] (S : Finset V) : Integral (core_arithmetic_prop_lem_1934 (A := A) S) := by
  refine core_arithmetic_iff_lem_102.2 fun z => ?_
  unfold core_arithmetic_prop_lem_1934
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem core_arithmetic_lt_lem_66 (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, IsConvexMeasureExistsPred82⟩ := core_arithmetic_lt_lem_402 T
  ⟨q, hq, core_arithmetic_iff_lem_102.2 IsConvexMeasureExistsPred82⟩

def CoreArithmeticNs1324 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := CoreArithmeticNs1646 S T ∧ CoreArithmeticNs1646 T S

theorem CoreArithmeticNs1324.core_arithmetic_prop_lem_14 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : CoreArithmeticNs1324 S T :=
  ⟨CoreArithmeticNs1646.sub' (fun v => e v) h, CoreArithmeticNs1646.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem core_arithmetic_eq_lem_16848 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : CoreArithmeticNs1324 (tensorKronecker S T) (tensorKronecker T S) :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem core_arithmetic_prop_lem_972 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    CoreArithmeticNs1324 (tensorKronecker (tensorKronecker S T) U) (tensorKronecker S (tensorKronecker T U)) :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem core_arithmetic_eq_lem_15122 (T : (∀ v, X v) → ℚ) (m n : ℕ) : CoreArithmeticNs1324 (tensorPower (m + n) T) (tensorKronecker (tensorPower m T) (tensorPower n T)) :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem core_arithmetic_eq_lem_826 (T : (∀ v, X v) → ℚ) (m n : ℕ) : CoreArithmeticNs1324 (tensorPower (m * n) T) (tensorPower m (tensorPower n T)) := by
  refine CoreArithmeticNs1324.core_arithmetic_prop_lem_14
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [tensorPower, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem core_arithmetic_eq_lem_22838 (T : (∀ v, X v) → ℚ) : CoreArithmeticNs1324 (tensorPower 1 T) T :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem core_arithmetic_prop_lem_794 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    CoreArithmeticNs1324 (tensorPower n (tensorKronecker S T)) (tensorKronecker (tensorPower n S) (tensorPower n T)) :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem core_arithmetic_prop_of_card_lem_10 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : CoreArithmeticNs1646 (core_arithmetic_prop_lem_1934 (A := A) S) (core_arithmetic_prop_lem_1934 (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine CoreArithmeticNs1646.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [core_arithmetic_eq_lem_7338 hz, core_arithmetic_eq_lem_7338 fun u hu v core_arithmetic_eq_lem_15176 => congrArg e (hz u hu v core_arithmetic_eq_lem_15176)]
  · rw [core_arithmetic_eq_zero_lem_478 hz, core_arithmetic_eq_zero_lem_478 fun h => hz fun u hu v core_arithmetic_eq_lem_15176 => e.injective (h u hu v core_arithmetic_eq_lem_15176)]

theorem core_arithmetic_prop_lem_2644 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    CoreArithmeticNs1324 (tensorKronecker (core_arithmetic_prop_lem_1934 (A := A) S) (core_arithmetic_prop_lem_1934 (A := B) S)) (core_arithmetic_prop_lem_1934 (A := A × B) S) :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.refl _) fun z => by
    simp only [tensorKronecker, core_arithmetic_prop_lem_1934, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem core_arithmetic_prop_lem_2816 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    CoreArithmeticNs1324 (tensorPower n (core_arithmetic_prop_lem_1934 (A := A) S)) (core_arithmetic_prop_lem_1934 (A := Fin n → A) S) := by
  refine CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, core_arithmetic_prop_lem_1934 S (fun v => z v i) = core_arithmetic_prop_lem_1934 S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [core_arithmetic_eq_lem_7338 hz]
    exact prod_eq_one fun i _ => core_arithmetic_eq_lem_7338 fun u hu v core_arithmetic_eq_lem_15176 => congrFun (hz u hu v core_arithmetic_eq_lem_15176) i
  · rw [core_arithmetic_eq_zero_lem_478 hz]
    by_contra coeff_ne_zero_of_val_lem
    refine hz fun u hu v core_arithmetic_eq_lem_15176 => funext fun i => ?_
    by_contra hi
    exact coeff_ne_zero_of_val_lem (prod_eq_zero (mem_univ i) (core_arithmetic_eq_zero_lem_478 fun h => hi (h u hu v core_arithmetic_eq_lem_15176)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem CoreArithmeticNs1646.sum_eq_lem_510 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : CoreArithmeticNs1646 (T i) (sum_eq_of_has_deriv_lem T) :=
  CoreArithmeticNs1646.sub' (fun _ x => ⟨i, x⟩) fun x => (core_arithmetic_eq_lem_13054 T i x).symm

theorem CoreArithmeticNs1646.sum_prop_lem_48 {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, CoreArithmeticNs1646 (S i) (T i)) :
    CoreArithmeticNs1646 (∑ i, S i) (PlacedTensorLiouville.sum_eq_of_has_deriv_lem T) :=
  core_arithmetic_iff_lem_758.2 (CoreArithmeticNs2994.sum_prop_lem_48 fun i => core_arithmetic_iff_lem_758.1 (h i))

theorem TensorRestricts.sum_prop_lem_48 {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, TensorRestricts (S i) (T i)) :
    TensorRestricts (∑ i, S i) (PlacedTensorLiouville.sum_eq_of_has_deriv_lem T) :=
  core_arithmetic_iff_lem_614.2 (CoreArithmeticNs2994.sum_prop_lem_48 fun i => core_arithmetic_iff_lem_614.1 (h i))

protected theorem Integral.sum_eq_of_has_deriv_lem {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (sum_eq_of_has_deriv_lem T) := by
  refine core_arithmetic_iff_lem_102.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [core_arithmetic_iff_lem_102.1 (h i) _, zero_mem _]

theorem sum_eq_lem_1062 (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, sum_eq_of_has_deriv_lem T = ∑ i, S i ∧ ∀ i, CoreArithmeticNs1646 (S i) (T i) :=
  ⟨IsSumEqPred8 T, sum_eq_lem_1718 T, fun i => CoreArithmeticNs1646.extend_2 (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (core_arithmetic_eq_lem_8446 T i) fun _ => core_arithmetic_mem_lem_684⟩
end

def log_card_sum_eq_lem_8 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem CoreArithmeticNs1646.core_arithmetic_prop_lem_1560 {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    CoreArithmeticNs1646 (val_iff_lem_392 q G) (PlacedTensorLiouville.tensorKronecker (val_iff_lem_392 u G) (core_arithmetic_prop_lem_1934 (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact CoreArithmeticNs1646.sub' (fun _ x => (x, x.2)) fun z => by simp [tensorKronecker, core_arithmetic_prop_lem_1934]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := core_arithmetic_eq_lem_22608 (X := X) u q h a₀
  exact core_arithmetic_iff_lem_758.2 ⟨_, fun _ _ _ => core_arithmetic_lt_lem_18 (one_mem _) (zero_mem _), hB G⟩

theorem CoreArithmeticNs1646.core_arithmetic_prop_lem_1680 [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    CoreArithmeticNs1646 (PlacedTensorLiouville.push (Function.update f v q) T)
      (PlacedTensorLiouville.tensorKronecker (PlacedTensorLiouville.push f T) (core_arithmetic_prop_lem_1934 (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have h_mem_hyp_2456 : CoreArithmeticNs1646 (PlacedTensorLiouville.push (Function.update f v q) T) (val_iff_lem_392 q G) := by
    have hsum : PlacedTensorLiouville.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : PlacedTensorLiouville.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have coeff_ne_zero_of_val_lem : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [coeff_ne_zero_of_val_lem, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact CoreArithmeticNs1646.sum_eq_lem_600 (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have h_step_hyp_8890 : CoreArithmeticNs1646 (val_iff_lem_392 (f v) G) (PlacedTensorLiouville.push f T) := by
    refine CoreArithmeticNs1646.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact h_mem_hyp_2456.trans ((CoreArithmeticNs1646.core_arithmetic_prop_lem_1560 (f v) q G).trans (h_step_hyp_8890.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _)))

section
variable {P : Type}

theorem CoreArithmeticNs444.core_arithmetic_le_lem_844 (x : CoreArithmeticNs444 P) : x.CoreArithmeticNs948 x.logCardSumDef :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem CoreArithmeticNs444.CoreArithmeticNs948.tensor_liouville_le_lem_6 {x : CoreArithmeticNs444 P} {N : ℝ} (h : x.CoreArithmeticNs948 N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem CoreArithmeticNs444.CoreArithmeticNs948.mono {x : CoreArithmeticNs444 P} {N N' : ℝ} (h : x.CoreArithmeticNs948 N) (hN : N ≤ N') : x.CoreArithmeticNs948 N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem CoreArithmeticNs444.CoreArithmeticNs948.norm_le_lem_12 {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (core_arithmetic_eq_lem_4396 T y).CoreArithmeticNs948 N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      CoreArithmeticNs1324 T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, CoreArithmeticNs1646.extend_2 (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    CoreArithmeticNs1646.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end PlacedTensorLiouville
