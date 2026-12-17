module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
import Proofs.Polynomial.PolyFinsetCoeff14
import Proofs.Polynomial.PolyFinsetCard15

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem IsTensorDegenerationAt.poly_sum_ne_lem (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, IsTensorDegenerationAt A e S T → aux_sym_9569 n S = ∑ j, aux_decl_727 (B j) (aux_sym_9569 n T) := by
  refine ⟨AuxNs2246.aux_sym_377 A, fun n => ⟨fun j v a b => (if v = o then (AuxNs2246.aux_sym_9907 j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (AuxNs2246.aux_sym_118 j), fun j v aux_sym_6589 a ha x y => by simp [aux_sym_6589, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, AuxNs2246.coeff_eval_eq_of_poly_lem_17 h n x]
  exact Finset.sum_congr rfl fun j _ => (AuxNs2246.aux_eq_lem_8137 o _ _ _ x).symm

theorem AuxStruct18.aux_sym_10573 {P : Type} (F : AuxStruct18 P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsTensorDegenerationAt A e S T) (y : V → P) : F.val (aux_sym_2072 S y) ≤ F.val (aux_sym_2072 T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.aux_sym_10984 S y fun u => isEmptyElim u).le.trans (F.aux_sym_189 _)
  obtain ⟨D, hD⟩ := IsTensorDegenerationAt.poly_sum_ne_lem A e o
  refine AuxNs2246.le_of_log_lem_70 D (F.aux_sym_342 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, aux_decl_727 (B j) (aux_sym_9569 n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.aux_sym_189 _) (mul_nonneg (F.aux_sym_342 y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.aux_lem_504 (fun j => aux_decl_727 (B j) (aux_sym_9569 n T)) y (fun j _ => F.aux_sym_81 ⟨B j, fun _ => rfl⟩ y) h0

def aux_sym_5038 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem poly_card_ne_zero_of_finset_lem [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        IsTensorDegenerationAt A e (aux_sym_5038 S q c T)
          (aux_sym_6806 T (finset_aux (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨AuxNs2246.polyFinsetDef_4 (insert q S) (AuxNs2246.aux_sym_10417 _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v aux_sym_6589 a b => by simp [AuxNs2246.polyFinsetDef_4, aux_sym_6589],
    fun T hT x i hi => ?_⟩
  rw [AuxNs2246.sum_prod_mem_of_poly_lem_3 (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [aux_sym_5038, h0]
  rw [AuxNs2246.card_coeff_eq_of_finset_lem hq hs c x (hT _ h0) rfl hi]
  simp only [aux_sym_5038]
  split_ifs <;> simp_all

private def finsetDef_185 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem log_finset_le_lem_40 {P : Type} (F : AuxStruct18 P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : finsetDef_185 S q c T ≠ 0) :
    F.val (aux_sym_2072 (finsetDef_185 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (aux_sym_2072 T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := poly_card_ne_zero_of_finset_lem (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.aux_sym_10573 (hA T fun x hx u hu v aux_sym_6589 => congrArg e (hc x hx u hu v aux_sym_6589)) y
  have hu : finset_aux (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [finset_aux] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : AuxNs451 (aux_sym_6806 (finsetDef_185 S q c T) (finset_aux (A := Fin (Fintype.card M)) S))
      (aux_sym_5038 S q (fun v x => e (c v x)) T) :=
    AuxNs451.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [aux_sym_6806, finsetDef_185, aux_sym_5038, finset_aux, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.aux_sym_351 T (finset_aux (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.log_card_eq_of_finset_lem_3, Fintype.card_fin] at h1 h2
  linarith [F.aux_sym_81 hr y]

private theorem log_le_lem_352 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem log_finset_le_lem_9 {P : Type} (F : AuxStruct18 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : finsetDef_185 S q c T ≠ 0) :
    F.val (aux_sym_2072 (finsetDef_185 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (aux_sym_2072 T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine AuxNs2246.aux_le_lem_605
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : aux_sym_9569 n (finsetDef_185 S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : AuxNs451 (aux_sym_9569 n (finsetDef_185 S q c T))
      (finsetDef_185 S q (fun v (x : Fin n → X v) i => c v (x i)) (aux_sym_9569 n T)) :=
    AuxNs451.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [aux_sym_9569, finsetDef_185, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := log_finset_le_lem_40 F (aux_sym_9569 n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v aux_sym_6589 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v aux_sym_6589)
    hq (hr.aux_sym_356 hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.aux_sym_81 hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (log_le_lem_352 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.aux_sym_342 fun v : (insert q S : Finset V) => y v)
  linarith

theorem AuxStruct18.log_finset_le_lem_29 {P : Type} (F : AuxStruct18 P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (aux_sym_2072 (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (aux_sym_2072 T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (aux_sym_2072 (finsetDef_185 S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.aux_lem_22657 fun _ ⟨v, aux_sym_6589⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, aux_sym_6589⟩
  by_cases h0 : finsetDef_185 S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.aux_sym_189 (aux_sym_2072 T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.aux_sym_81 (AuxNs451.aux_sym_60 (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [finsetDef_185, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [finsetDef_185, e]
  · linarith [log_finset_le_lem_9 F T y hS hc hq h0]

end aux_sym_4249
