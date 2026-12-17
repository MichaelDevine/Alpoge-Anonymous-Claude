module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero
import Proofs.Polynomial.PolyFinsetCoeff2
import Proofs.Polynomial.PolyFinsetCard2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem IsTensorDegenerationAt.poly_sum_ne_lem (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, IsTensorDegenerationAt A e S T → aux_sym_9569 n S = ∑ j, aux_decl_727 (B j) (aux_sym_9569 n T) := by
  refine ⟨AuxNs2246.aux_sym_377 A, fun n => ⟨fun j v a b => (if v = o then (AuxNs2246.aux_sym_9907 j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (AuxNs2246.aux_sym_118 j), fun j v aux_sym_6589 a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right aux_sym_6589, ha, Polynomial.eval_C, one_mul]
  · simp only [AuxNs2246.coeff_eval_eq_of_poly_lem_17 h n x, Finset.sum_apply, AuxNs2246.aux_eq_lem_8137]

theorem AuxStruct18.aux_sym_10573 {P : Type} (F : AuxStruct18 P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsTensorDegenerationAt A e S T) (y : V → P) : F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.aux_sym_10984 S y fun u => hV.elim u, F.aux_sym_10984 T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.aux_sym_189 _
  obtain ⟨D, hD⟩ := IsTensorDegenerationAt.poly_sum_ne_lem A e o
  refine AuxNs2246.le_of_log_lem_70 D (F.aux_sym_342 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.aux_lem_504 (fun j => aux_decl_727 (B j) (aux_sym_9569 n T)) y (s := F.val (aux_sym_2072 (aux_sym_9569 n T) y))
    (fun j _ => F.aux_sym_81 ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ aux_sym_9249 hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def aux_sym_5038 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem poly_card_ne_zero_of_finset_lem [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        IsTensorDegenerationAt A e (aux_sym_5038 S q c T) (aux_sym_6806 T (finset_aux (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨AuxNs2246.polyFinsetDef_4 (insert q S) (AuxNs2246.aux_sym_10417 _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v aux_sym_6589 a b => ite_eq_right aux_sym_6589, fun T hT x i hi => ?_⟩
  rw [AuxNs2246.sum_prod_mem_of_poly_lem_3 (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [aux_sym_5038, h0]
  · rw [AuxNs2246.card_coeff_eq_of_finset_lem hq hs c x (hT _ h0) rfl hi]
    simp only [aux_sym_5038, ite_mul, one_mul, zero_mul]

private def finsetDef_185 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem log_finset_le_lem_40 {P : Type} (F : AuxStruct18 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : finsetDef_185 S q c T ≠ 0) :
    F.val (aux_sym_2072 (finsetDef_185 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (aux_sym_2072 T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := poly_card_ne_zero_of_finset_lem (Fintype.card M) S hS q hq fun v a => e (c v a)
  have aux_sym_8921 := F.aux_sym_10573 (hA T fun x hx u hu v aux_sym_6589 => congrArg e (hc x hx u hu v aux_sym_6589)) y
  have hres : AuxNs451 (aux_sym_6806 (finsetDef_185 S q c T) (finset_aux (A := M) S)) (aux_sym_5038 S q (fun v a => e (c v a)) T) := by
    refine AuxNs451.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v aux_sym_6589 => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem aux_sym_6589 hq)]
    simp only [aux_sym_6806, finsetDef_185, finset_aux, aux_sym_5038, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.aux_sym_81 hres y
  have h2 := F.aux_sym_351 T (finset_aux (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (ne_zero_of_finset_lem_31 S), F.log_card_eq_of_finset_lem_3] at h1
  rw [F.log_card_eq_of_finset_lem_3, Fintype.card_fin] at h2
  exact h1.trans (aux_sym_8921.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem of_finset_lem_248 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : aux_sym_9569 n (finsetDef_185 S q c T) z =
      finsetDef_185 S q (fun v a i => c v (a i)) (aux_sym_9569 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [finsetDef_185, aux_sym_9569, Fintype.prod_ite_zero, funext_iff, h]

private theorem log_le_lem_352 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem log_finset_le_lem_9 {P : Type} (F : AuxStruct18 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : finsetDef_185 S q c T ≠ 0) :
    F.val (aux_sym_2072 (finsetDef_185 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (aux_sym_2072 T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine AuxNs2246.aux_le_lem_605 (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : AuxNs451 (aux_sym_9569 n (finsetDef_185 S q c T)) (finsetDef_185 S q (fun v a i => c v (a i)) (aux_sym_9569 n T)) :=
    AuxNs451.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (of_finset_lem_248 S q c T n)
  have aux_sym_7077 : ∀ x, aux_sym_9569 n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v aux_sym_6589 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v aux_sym_6589
  have h1 := log_finset_le_lem_40 F (aux_sym_9569 n T) y hS aux_sym_7077 hq (hres.aux_sym_356 (aux_sym_9249 h0 n))
  have h2 := F.aux_sym_81 hres y
  have h3 := mul_le_mul_of_nonneg_left (log_le_lem_352 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.aux_sym_342 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem AuxStruct18.log_finset_le_lem_29 {P : Type} (F : AuxStruct18 P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (aux_sym_2072 (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (aux_sym_2072 T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (aux_sym_2072 (finsetDef_185 S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.aux_lem_22657 fun _ ⟨v, aux_sym_6589⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, aux_sym_6589⟩
  have h_step_7159 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : finsetDef_185 S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.aux_sym_189 _) h_step_7159
  by_cases hq : q ∈ S
  · refine (F.aux_sym_81 (AuxNs451.aux_sym_60 (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right h_step_7159)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [finsetDef_185, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := log_finset_le_lem_9 F T y hS hc hq h0
    linarith

end aux_sym_4249
