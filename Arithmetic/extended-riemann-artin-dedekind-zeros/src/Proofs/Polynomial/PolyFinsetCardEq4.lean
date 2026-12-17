module
public import Proofs.Measure.MeasurePolyZmod4

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1091

variable {k : Type} [Field k]

@[simp] theorem eq_of_poly_lem_307 (f g : k[X]) : aux_sym_5435 OnePoint.infty f g = f := rfl
@[simp] theorem eq_of_poly_lem_56 (v : k) (f g : k[X]) : aux_sym_5435 (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem poly_eq_lem_39 (D : ℕ) (q : k[X]) : aux_sym_7900 OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem aux_eq_lem_7340 (v : k) (D : ℕ) (q : k[X]) :
    aux_sym_7900 (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem poly_le_lem_100 (f g : k[X]) : f.natDegree ≤ aux_sym_6382 f g := le_max_left _ _
theorem poly_le_lem_95 (f g : k[X]) : g.natDegree ≤ aux_sym_6382 f g := le_max_right _ _

theorem poly_le_lem_77 (l : OnePoint k) (f g : k[X]) :
    (aux_sym_5435 l f g).natDegree ≤ aux_sym_6382 f g := by
  cases l with
  | infty => exact poly_le_lem_100 f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (poly_le_lem_95 f g)
        ((natDegree_C_mul_le v f).trans (poly_le_lem_100 f g)))

private theorem poly_sum_le_of_finset_lem_2 {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem sum_le_of_poly_finset_lem_4 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, aux_sym_7900 v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v aux_sym_6589
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using aux_sym_6589))
  calc ∑ v ∈ N, aux_sym_7900 v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), aux_sym_7900 v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (poly_sum_le_of_finset_lem_2 S) _
    _ = D := Nat.sub_add_cancel hD

theorem aux_sym_10210 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    aux_sym_7900 v D q ≤ D := by
  simpa using sum_le_of_poly_finset_lem_4 hq hD {v}

theorem eq_of_poly_lem_32 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem aux_eq_lem_16337 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    aux_sym_7900 v (n * D) (q ^ n) = n * aux_sym_7900 v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact eq_of_poly_lem_32 hq x n

theorem aux_sym_4180 (f g : k[X]) (n : ℕ) : aux_sym_6382 (f ^ n) (g ^ n) = n * aux_sym_6382 f g := by
  unfold aux_sym_6382
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem eq_zero_of_poly_lem_30 {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : aux_sym_5435 l f g = 0) :
    aux_sym_6382 f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [aux_sym_6382, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold aux_sym_6382
    omega

theorem eq_of_poly_lem_285 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : aux_sym_5435 l f g = 0) (hl' : aux_sym_5435 l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have aux_sym_6589 : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf aux_sym_6589
      have hC : C v * f = C w * f := by linear_combination hw - aux_sym_6589
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem eq_of_poly_lem_194 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : aux_sym_5435 l f g ≠ 0) :
    aux_sym_2126 a b l f g = min (a : ℤ) (2 * aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g) - a) := by
  simp only [aux_sym_2126, hl, ↓reduceIte]

theorem le_of_poly_lem_75 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : aux_sym_2126 a b l f g ≤ a := by
  unfold aux_sym_2126
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem card_le_of_poly_finset_lem_7 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : aux_sym_6382 f g = 0) : aux_sym_2569 (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have h_step_12338 : ∀ v ∈ N,
      aux_sym_2126 a v v f g ≤ -a + if aux_sym_5435 v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : aux_sym_5435 v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [le_of_poly_lem_75 a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [eq_of_poly_lem_194 a v v h0, hD]
      have h_step_44196 : aux_sym_7900 v 0 (aux_sym_5435 v f g) = 0 :=
        Nat.le_zero.mp (aux_sym_10210 h0 ((poly_le_lem_77 v f g).trans hD.le) v)
      rw [h_step_44196]
      simp
  have aux_sym_3753 : (N.filter fun v => aux_sym_5435 v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      eq_of_poly_lem_285 h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have h_step_12345 : ((N.filter fun v => aux_sym_5435 v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast aux_sym_3753
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have aux_sym_3898 : aux_sym_2569 (fun _ => a) N f g = ∑ v ∈ N, aux_sym_2126 a v v f g := by
    simp [aux_sym_2569, auxDef_1133, hD]
  rw [aux_sym_3898]
  nlinarith

theorem sum_mem_of_poly_finset_lem (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : aux_sym_6382 f g ≠ 0) :
    aux_sym_2569 (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) - a) - 2 * aux_sym_6382 f g := by
  unfold aux_sym_2569 auxDef_1133
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    eq_of_poly_lem_194 a v v fun h0 => hD (eq_zero_of_poly_lem_30 h h0)

theorem le_of_poly_lem_30 {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) (v : OnePoint k) :
    aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) ≤ aux_sym_6382 f g :=
  aux_sym_10210 (fun h0 => hD (eq_zero_of_poly_lem_30 h h0)) (poly_le_lem_77 v f g) v

theorem card_le_of_poly_finset_lem_6 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : aux_sym_6382 f g ≠ 0) :
    aux_sym_2569 (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * aux_sym_6382 f g - a) - 2 * aux_sym_6382 f g := by
  rw [sum_mem_of_poly_finset_lem a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * aux_sym_6382 f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := le_of_poly_lem_30 h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem le_of_poly_finset_lem_3 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : aux_sym_2569 (fun _ => a) N f g ≤ 0 := by
  by_cases hD : aux_sym_6382 f g = 0
  · simpa [h2] using card_le_of_poly_finset_lem_7 a N h hD
  · have ht := card_le_of_poly_finset_lem_6 a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * aux_sym_6382 f g - a), min_le_right (a : ℤ) (2 * aux_sym_6382 f g - a)]

end aux_sym_4249.aux_sym_1256.AuxNs1091
