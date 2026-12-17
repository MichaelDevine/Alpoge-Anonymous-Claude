module

public import Proofs.Measure.MeasurePolyZmod

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1091

variable {k : Type} [Field k]

@[simp] theorem eq_of_poly_lem_307 (f g : k[X]) : aux_sym_5435 OnePoint.infty f g = f := rfl
@[simp] theorem eq_of_poly_lem_56 (v : k) (f g : k[X]) : aux_sym_5435 (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem poly_eq_lem_39 (D : ℕ) (q : k[X]) : aux_sym_7900 OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem aux_eq_lem_7340 (v : k) (D : ℕ) (q : k[X]) : aux_sym_7900 (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem poly_le_lem_100 (f g : k[X]) : f.natDegree ≤ aux_sym_6382 f g := le_max_left _ _
theorem poly_le_lem_95 (f g : k[X]) : g.natDegree ≤ aux_sym_6382 f g := le_max_right _ _

theorem poly_le_lem_77 (l : OnePoint k) (f g : k[X]) : (aux_sym_5435 l f g).natDegree ≤ aux_sym_6382 f g := by
  induction l using OnePoint.rec with
  | infty => exact poly_le_lem_100 f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (poly_le_lem_95 f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (poly_le_lem_100 f g)

theorem sum_le_of_poly_finset_lem_4 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, aux_sym_7900 v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, aux_sym_7900 v D q ≤ ∑ v ∈ insert OnePoint.infty S, aux_sym_7900 v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ aux_sym_6589 => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero aux_sym_6589)
  have h₂ : ∑ v ∈ S, aux_sym_7900 v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, poly_eq_lem_39] at h₁
  have := card_roots' q
  omega

theorem aux_sym_10210 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : aux_sym_7900 v D q ≤ D := by
  simpa using sum_le_of_poly_finset_lem_4 hq hD {v}

theorem eq_of_poly_lem_32 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem aux_eq_lem_16337 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    aux_sym_7900 v (n * D) (q ^ n) = n * aux_sym_7900 v D q := by
  induction v using OnePoint.rec with
  | infty => rw [poly_eq_lem_39, poly_eq_lem_39, natDegree_pow, Nat.mul_sub]
  | coe v => exact eq_of_poly_lem_32 hq v n

theorem aux_sym_4180 (f g : k[X]) (n : ℕ) : aux_sym_6382 (f ^ n) (g ^ n) = n * aux_sym_6382 f g := by
  rw [aux_sym_6382, aux_sym_6382, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem eq_zero_of_poly_lem_30 {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : aux_sym_5435 l f g = 0) :
    aux_sym_6382 f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [aux_sym_6382, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [aux_sym_6382]
    omega

theorem eq_of_poly_lem_285 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : aux_sym_5435 l f g = 0)
    (hl' : aux_sym_5435 l' f g = 0) : l = l' := by
  have aux_sym_8036 : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ aux_sym_8036
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ aux_sym_8036
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => aux_sym_8036 ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem eq_of_poly_lem_194 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : aux_sym_5435 l f g ≠ 0) :
    aux_sym_2126 a b l f g = min (a : ℤ) (2 * aux_sym_7900 b (aux_sym_6382 f g) (aux_sym_5435 l f g) - a) := ite_eq_right hl

theorem le_of_poly_lem_75 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : aux_sym_2126 a b l f g ≤ a := by
  unfold aux_sym_2126
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem card_le_of_poly_finset_lem_7 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : aux_sym_6382 f g = 0) : aux_sym_2569 (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, aux_sym_2126 a v v f g ≤ (if aux_sym_5435 v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with aux_sym_6589
    · linarith [le_of_poly_lem_75 a v v f g]
    · have := aux_sym_10210 aux_sym_6589 (poly_le_lem_77 v f g) v
      rw [eq_of_poly_lem_194 a v v aux_sym_6589]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => aux_sym_5435 v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v aux_sym_6589 w hw =>
      eq_of_poly_lem_285 h (Finset.mem_filter.1 aux_sym_6589).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have h_step_24792 : ((N.filter fun v => aux_sym_5435 v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [aux_sym_2569, auxDef_1133, id, hD]
  nlinarith

theorem sum_mem_of_poly_finset_lem (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    aux_sym_2569 (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) - a) - 2 * aux_sym_6382 f g := by
  simp only [aux_sym_2569, auxDef_1133, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => eq_of_poly_lem_194 a v v fun e => hD (eq_zero_of_poly_lem_30 h e)

theorem le_of_poly_lem_30 {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) (v : OnePoint k) :
    aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) ≤ aux_sym_6382 f g :=
  aux_sym_10210 (fun e => hD (eq_zero_of_poly_lem_30 h e)) (poly_le_lem_77 v f g) v

theorem card_le_of_poly_finset_lem_6 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    aux_sym_2569 (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * aux_sym_6382 f g - a) - 2 * aux_sym_6382 f g := by
  rw [sum_mem_of_poly_finset_lem a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := le_of_poly_lem_30 h hD v
  omega

theorem le_of_poly_finset_lem_3 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : aux_sym_2569 (fun _ => a) N f g ≤ 0 := by
  by_cases hD : aux_sym_6382 f g = 0
  · simpa [h2] using card_le_of_poly_finset_lem_7 a N h hD
  · have := card_le_of_poly_finset_lem_6 a N h hD
    rw [h2] at this
    omega

end aux_sym_4249.aux_sym_1256.AuxNs1091
