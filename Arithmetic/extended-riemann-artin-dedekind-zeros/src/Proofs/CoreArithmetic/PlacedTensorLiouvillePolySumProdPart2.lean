module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1266SumProdEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1266CoreArithmetic1218Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem CoreArithmeticNs682.poly_sum_prod_ne_lem (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, CoreArithmeticNs682 A e S T → tensorPower n S = ∑ j, tensorLiouvilleDef_120 (B j) (tensorPower n T) := by
  refine ⟨CoreArithmeticNs1266.deg_ne_lem A, fun n => ⟨fun j v a b => (if v = o then (CoreArithmeticNs1266.norm_le_lem_1096 j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (CoreArithmeticNs1266.coreArithmeticDef_22 j), fun j v core_arithmetic_eq_lem_15176 a ha x y => by simp [core_arithmetic_eq_lem_15176, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, CoreArithmeticNs1266.coeff_prod_eq_of_sum_lem_4 h n x]
  exact Finset.sum_congr rfl fun j _ => (CoreArithmeticNs1266.core_arithmetic_eq_lem_12600 o _ _ _ x).symm

theorem LogPlacedTensorCost.core_arithmetic_le_of_poly_lem_2 {P : Type} (F : LogPlacedTensorCost P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs682 A e S T) (y : V → P) : F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.matrix_linear_prop_lem_2592 S y fun u => isEmptyElim u).le.trans (F.tensor_liouville_le_lem_6 _)
  obtain ⟨D, hD⟩ := CoreArithmeticNs682.poly_sum_prod_ne_lem A e o
  refine CoreArithmeticNs1266.core_arithmetic_le_of_log_lem_38 D (F.log_le_lem_16 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, tensorLiouvilleDef_120 (B j) (tensorPower n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.tensor_liouville_le_lem_6 _) (mul_nonneg (F.log_le_lem_16 y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.log_card_sum_le_lem_2 (fun j => tensorLiouvilleDef_120 (B j) (tensorPower n T)) y (fun j _ => F.tensor_liouville_le_lem_2 ⟨B j, fun _ => rfl⟩ y) h0

def IsTensorLiouvillePropPred4 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem core_arithmetic_ne_zero_of_poly_card_lem [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        CoreArithmeticNs682 A e (IsTensorLiouvillePropPred4 S q c T)
          (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨CoreArithmeticNs1266.coreArithmeticDef_1218 (insert q S) (CoreArithmeticNs1266.tensor_liouville_eq_lem_910 _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v core_arithmetic_eq_lem_15176 a b => by simp [CoreArithmeticNs1266.coreArithmeticDef_1218, core_arithmetic_eq_lem_15176],
    fun T hT x i hi => ?_⟩
  rw [CoreArithmeticNs1266.prod_prop_of_sum_lem_4 (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [IsTensorLiouvillePropPred4, h0]
  rw [CoreArithmeticNs1266.card_coeff_sum_mem_lem hq hs c x (hT _ h0) rfl hi]
  simp only [IsTensorLiouvillePropPred4]
  split_ifs <;> simp_all

private def coreArithmeticDef_1160 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem log_card_le_lem_218 {P : Type} (F : LogPlacedTensorCost P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : coreArithmeticDef_1160 S q c T ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_1160 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (core_arithmetic_eq_lem_4396 T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := core_arithmetic_ne_zero_of_poly_card_lem (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.core_arithmetic_le_of_poly_lem_2 (hA T fun x hx u hu v core_arithmetic_eq_lem_15176 => congrArg e (hc x hx u hu v core_arithmetic_eq_lem_15176)) y
  have hu : core_arithmetic_prop_lem_1934 (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [core_arithmetic_prop_lem_1934] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : TensorRestricts (tensorKronecker (coreArithmeticDef_1160 S q c T) (core_arithmetic_prop_lem_1934 (A := Fin (Fintype.card M)) S))
      (IsTensorLiouvillePropPred4 S q (fun v x => e (c v x)) T) :=
    TensorRestricts.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [tensorKronecker, coreArithmeticDef_1160, IsTensorLiouvillePropPred4, core_arithmetic_prop_lem_1934, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.tensor_liouville_le_lem_8 T (core_arithmetic_prop_lem_1934 (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.tensor_liouville_prop_lem_124, Fintype.card_fin] at h1 h2
  linarith [F.tensor_liouville_le_lem_2 hr y]

private theorem log_le_lem_684 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem log_card_le_lem_40 {P : Type} (F : LogPlacedTensorCost P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : coreArithmeticDef_1160 S q c T ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_1160 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (core_arithmetic_eq_lem_4396 T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine CoreArithmeticNs1266.core_arithmetic_le_lem_462
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : tensorPower n (coreArithmeticDef_1160 S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : TensorRestricts (tensorPower n (coreArithmeticDef_1160 S q c T))
      (coreArithmeticDef_1160 S q (fun v (x : Fin n → X v) i => c v (x i)) (tensorPower n T)) :=
    TensorRestricts.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [tensorPower, coreArithmeticDef_1160, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := log_card_le_lem_218 F (tensorPower n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v core_arithmetic_eq_lem_15176 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v core_arithmetic_eq_lem_15176)
    hq (hr.matrix_linear_ne_zero_lem_18 hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.tensor_liouville_le_lem_2 hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (log_le_lem_684 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.log_le_lem_16 fun v : (insert q S : Finset V) => y v)
  linarith

theorem LogPlacedTensorCost.log_card_le_lem_140 {P : Type} (F : LogPlacedTensorCost P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (core_arithmetic_eq_lem_4396 (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (core_arithmetic_eq_lem_4396 T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_1160 S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.tensor_liouville_le_lem_202 fun _ ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, core_arithmetic_eq_lem_15176⟩
  by_cases h0 : coreArithmeticDef_1160 S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_prop_lem_12 (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [coreArithmeticDef_1160, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [coreArithmeticDef_1160, e]
  · linarith [log_card_le_lem_40 F T y hS hc hq h0]

end PlacedTensorLiouville
