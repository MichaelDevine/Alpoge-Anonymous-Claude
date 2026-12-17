module
public import Foundations.WittVector.WittMvpolyPoly2

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : aux_sym_6440 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace WittMvpolyNs16

def aux_sym_3879 (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem coeff_eq_lem_31 (i : ℕ) (x : S) (j : ℕ) : (aux_sym_3879 p i x).coeff j = if j = i then x else 0 := by
  unfold aux_sym_3879
  rcases lt_trichotomy j i with h | h | h
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, if_neg h.ne]
  · subst h
    have := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) j 0
    rw [zero_add] at this
    rw [this, if_pos rfl, WittVector.teichmuller_coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = (k + 1) + i := ⟨j - i - 1, by omega⟩
    rw [WittVector.iterate_verschiebung_coeff, if_neg (by omega)]
    exact WittVector.teichmuller_coeff_pos (p := p) x (k + 1) (Nat.succ_pos k)

theorem finset_coeff_lt_of_witt_lem (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, aux_sym_3879 p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hd : ∀ n, (∑ i ∈ Finset.range k, aux_sym_3879 p i (a.coeff i)).coeff n = 0 ∨
        (aux_sym_3879 p k (a.coeff k)).coeff n = 0 := by
      intro n
      rw [ih, coeff_eq_lem_31]
      by_cases hn : n < k
      · right; rw [if_neg (by omega)]
      · left; rw [if_neg hn]
    rw [Finset.sum_range_succ, WittVector.coeff_add_of_disjoint (h := hd), ih, coeff_eq_lem_31]
    rcases lt_trichotomy j k with h | h | h
    · rw [if_pos h, if_neg (by omega), if_pos (by omega), add_zero]
    · subst h; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem witt_finset_mem_lem_2 (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), aux_sym_3879 p i (a.coeff i)) := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, finset_coeff_lt_of_witt_lem, if_pos i.isLt]

theorem witt_lem_53 [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, ← pow_mul, pow_succ]

theorem aux_eq_lem_15772 [CharP S p] (i l : ℕ) (u w : S) :
    aux_sym_3879 p i u * aux_sym_3879 p l w = aux_sym_3879 p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold aux_sym_3879
  rw [WittVector.iterate_verschiebung_mul, witt_lem_53, witt_lem_53, map_mul]

theorem aux_lem_14535 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : AuxNs5581 Φ γ m (aux_sym_3879 p i x) := by
  intro j _
  rw [coeff_eq_lem_31]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _

theorem of_witt_lem_29 (ha : AuxNs5581 Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : AuxNs5581 Φ γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]; exact ha j hj

def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  have ex := WittVector.eq_iterate_verschiebung hx
  have aux_sym_5223 := WittVector.eq_iterate_verschiebung hy
  rw [ex, aux_sym_5223, WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem of_coeff_lem_13 [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  have hc : ∀ r : ℕ, WittVector.constantCoeff (a ^ r) = 1 := fun r => by
    rw [map_pow, show WittVector.constantCoeff a = 1 from h, one_pow]
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    show WittVector.constantCoeff (a ^ p ^ 0 - 1) = 0
    rw [map_sub, hc, map_one, sub_self]
  | succ k ih =>
    have hg : Z 1 (∑ r ∈ Finset.range p, (a ^ p ^ k) ^ r) := by
      intro j hj
      obtain rfl : j = 0 := by omega
      show WittVector.constantCoeff _ = 0
      rw [map_sum]
      simp_rw [← pow_mul, hc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    have := Z.mul ih hg
    rw [mul_geom_sum, ← pow_mul, ← pow_succ] at this
    exact this

end WittMvpolyNs16

theorem aux_sym_3264.toR (hm : Monotone Φ.F) (ha : aux_sym_3264 Φ γ m a) : AuxNs5581 Φ γ m a := fun j hj =>
  hm (by
    rw [add_mul]
    have : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) ^ j := by positivity
    linarith) (ha j hj)
theorem AuxNs5581.toI (hm : Monotone Φ.F) (ha : AuxNs5581 Φ γ m a) : aux_sym_3264 Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
theorem AuxNs5581.add (hm : Monotone Φ.F) (ha : AuxNs5581 Φ γ m a) (hb : AuxNs5581 Φ γ m b) : AuxNs5581 Φ γ m (a + b) := by
  intro j hj
  have key : ∀ {c : WittVector p S}, AuxNs5581 Φ γ m c → aux_sym_3264 Φ (γ + j) j c := fun hc i hi =>
    hm (mul_le_mul_of_nonneg_right (by
      have : (i : ℤ) ≤ j := by exact_mod_cast hi
      linarith) (by positivity)) (hc i (hi.trans hj))
  exact (aux_sym_3264.add (key ha) (key hb)) j le_rfl
theorem AuxNs5581.aux_sym_39 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, AuxNs5581 Φ γ m (c i)) : AuxNs5581 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro j _; rw [Finset.sum_empty, WittVector.zero_coeff]; exact zero_mem _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact AuxNs5581.add hm (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem AuxNs5581.mul [CharP S p] (hm : Monotone Φ.F) (ha : AuxNs5581 Φ γ m a) (hb : AuxNs5581 Φ δ m b) :
    AuxNs5581 Φ (γ + δ) m (a * b) := by
  refine WittMvpolyNs16.of_witt_lem_29 (a := (∑ i ∈ Finset.range (m + 1), WittMvpolyNs16.aux_sym_3879 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), WittMvpolyNs16.aux_sym_3879 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine AuxNs5581.aux_sym_39 hm fun i hi => AuxNs5581.aux_sym_39 hm fun l hl => ?_
    rw [WittMvpolyNs16.aux_eq_lem_15772]
    apply WittMvpolyNs16.aux_lem_14535
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast; ring
  · rw [map_mul, map_mul, ← WittMvpolyNs16.witt_finset_mem_lem_2, ← WittMvpolyNs16.witt_finset_mem_lem_2]
theorem AuxNs5581.pow [CharP S p] (hm : Monotone Φ.F) (ha : AuxNs5581 Φ 0 m a) (r : ℕ) : AuxNs5581 Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact aux_sym_3264.toR hm aux_sym_3264.aux_sym_62
  | succ r ih => rw [pow_succ]; simpa using AuxNs5581.mul hm ih ha
theorem AuxNs5581.aux_sym_47 [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, AuxNs5581 Φ γ m (z i)) (i : Fin n) :
    AuxNs5581 Φ γ m (aux_sym_47 B z i) := by
  simp only [aux_sym_6310.aux_sym_47, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact AuxNs5581.aux_sym_39 hm fun j _ => by simpa using AuxNs5581.mul hm ((aux_sym_3264.aux_sym_2745 hk (B i j)).toR hm) (hz j)
theorem witt_eq_of_coeff_lem_2 [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := WittMvpolyNs16.of_coeff_lem_13 h m
  have : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, hz i i.isLt, TruncatedWittVector.coeff_zero]
  rwa [map_sub, map_one, sub_eq_zero] at this

end aux_sym_6310
