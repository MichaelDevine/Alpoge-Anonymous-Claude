module
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : FilteredRingGrading S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace WittSubspaceNs716

def witt_subspace_prop_lem_328 (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem witt_coeff_abs_eq_lem (i : ℕ) (x : S) (j : ℕ) : (witt_subspace_prop_lem_328 p i x).coeff j = if j = i then x else 0 := by
  unfold witt_subspace_prop_lem_328
  rcases lt_trichotomy j i with h | h | h
  · rw [if_neg h.ne]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ h
  · rw [if_pos h, h]
    have e := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) i 0
    rwa [zero_add, WittVector.teichmuller_coeff_zero] at e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), show i + k + 1 = k + 1 + i by omega,
      WittVector.iterate_verschiebung_coeff, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]
theorem coeff_sum_lt_of_witt_lem (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, witt_subspace_prop_lem_328 p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  rw [WittVector.sum_coeff_eq_coeff_sum]
  · simp [witt_coeff_abs_eq_lem, Finset.mem_range]
  · refine fun n => ⟨?_⟩
    rintro ⟨r, -, hr⟩ ⟨s, -, hs⟩
    rw [witt_coeff_abs_eq_lem] at hr hs
    split_ifs at hr hs <;> simp_all
theorem witt_coeff_sum_mem_lem (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), witt_subspace_prop_lem_328 p i (a.coeff i)) :=
  witt_coeff_iff_lem_8.2 fun j hj => by rw [coeff_sum_lt_of_witt_lem, if_pos (by omega)]
theorem witt_prop_lem_44 [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  refine WittVector.ext fun k => ?_
  rcases k with _ | k <;> simp [WittVector.iterate_frobenius_coeff,
    WittVector.teichmuller_coeff_pos, (Fact.out : p.Prime).ne_zero, -map_pow]
theorem witt_subspace_eq_lem_3400 [CharP S p] (i l : ℕ) (u w : S) :
    witt_subspace_prop_lem_328 p i u * witt_subspace_prop_lem_328 p l w = witt_subspace_prop_lem_328 p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold witt_subspace_prop_lem_328
  rw [WittVector.iterate_verschiebung_mul, witt_prop_lem_44, witt_prop_lem_44, ← map_mul]
theorem witt_eq_lem_128 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : WittSubspaceNs982 Φ γ m (witt_subspace_prop_lem_328 p i x) := by
  intro j _
  rw [witt_coeff_abs_eq_lem]
  split_ifs with h
  · rw [h]; exact hx
  · exact zero_mem _
theorem witt_subspace_prop_of_witt_lem_52 (ha : WittSubspaceNs982 Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : WittSubspaceNs982 Φ γ m b := by
  intro j hj
  rw [← witt_coeff_iff_lem_8.1 h j hj]
  exact ha j hj
def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

private theorem Z.core_arithmetic_eq_lem_72 {n : ℕ} {x : WittVector p S} (hx : Z n x) (y : WittVector p S) :
    Z n (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
theorem witt_eq_of_coeff_lem_14 [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_one,
      WittVector.constantCoeff_apply, h, one_pow, sub_self]
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    generalize a ^ p ^ k = b at ih ⊢
    have hp : Z 1 (p : WittVector p S) := fun j hj => by
      obtain rfl : j = 0 := by omega
      exact WittVector.coeff_p_zero p S
    have e : b ^ p - 1 = (b - 1) * ∑ i ∈ Finset.range p, (b ^ i - 1) + (b - 1) * p := by
      rw [Finset.sum_sub_distrib, ← mul_geom_sum b p]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    refine (MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (j := k + 1 + 1) ?_ (ih.mul hp)).1
    exact fun j hj => ih.mul (Finset.sum_induction (fun i => b ^ i - 1) (Z (k + 1))
      (fun _ _ x y => (MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 x y).1) (fun _ _ => by simp)
      fun i _ => by simpa only [mul_geom_sum] using ih.core_arithmetic_eq_lem_72 (∑ j ∈ Finset.range i, b ^ j))
      j (by omega)
end WittSubspaceNs716

theorem LinearRecurrenceNs54.toR (hm : Monotone Φ.F) (ha : LinearRecurrenceNs54 Φ γ m a) : WittSubspaceNs982 Φ γ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)
theorem WittSubspaceNs982.toI (hm : Monotone Φ.F) (ha : WittSubspaceNs982 Φ γ m a) : LinearRecurrenceNs54 Φ (γ + m) m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)

private theorem WittSubspaceNs982.core_arithmetic_prop_lem_2 (hm : Monotone Φ.F) (ha : WittSubspaceNs982 Φ γ m a) {j : ℕ} (hj : j ≤ m) :
    LinearRecurrenceNs54 Φ (γ + j) j a :=
  fun i hi => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha i (hi.trans hj))

theorem WittSubspaceNs982.add (hm : Monotone Φ.F) (ha : WittSubspaceNs982 Φ γ m a) (hb : WittSubspaceNs982 Φ γ m b) : WittSubspaceNs982 Φ γ m (a + b) :=
  fun j hj => (LinearRecurrenceNs54.add (WittSubspaceNs982.core_arithmetic_prop_lem_2 hm ha hj) (WittSubspaceNs982.core_arithmetic_prop_lem_2 hm hb hj)) j le_rfl
theorem WittSubspaceNs982.core_arithmetic_prop_lem_8 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, WittSubspaceNs982 Φ γ m (c i)) : WittSubspaceNs982 Φ γ m (∑ i ∈ t, c i) :=
  fun j hj => (LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => WittSubspaceNs982.core_arithmetic_prop_lem_2 hm (h i hi) hj) j le_rfl
theorem WittSubspaceNs982.mul [CharP S p] (hm : Monotone Φ.F) (ha : WittSubspaceNs982 Φ γ m a) (hb : WittSubspaceNs982 Φ δ m b) :
    WittSubspaceNs982 Φ (γ + δ) m (a * b) := by
  refine WittSubspaceNs716.witt_subspace_prop_of_witt_lem_52 (a := (∑ i ∈ Finset.range (m + 1), WittSubspaceNs716.witt_subspace_prop_lem_328 p i (a.coeff i)) *
    ∑ l ∈ Finset.range (m + 1), WittSubspaceNs716.witt_subspace_prop_lem_328 p l (b.coeff l)) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine WittSubspaceNs982.core_arithmetic_prop_lem_8 hm fun i hi => WittSubspaceNs982.core_arithmetic_prop_lem_8 hm fun l hl => ?_
    have hi' := Finset.mem_range.1 hi
    have hl' := Finset.mem_range.1 hl
    rw [WittSubspaceNs716.witt_subspace_eq_lem_3400]
    refine WittSubspaceNs716.witt_eq_lem_128 ?_
    have hx := Φ.pow (ha i (by omega)) (p ^ l)
    have hy := Φ.pow (hb l (by omega)) (p ^ i)
    convert Φ.mul hx hy using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← WittSubspaceNs716.witt_coeff_sum_mem_lem a m, ← WittSubspaceNs716.witt_coeff_sum_mem_lem b m]
theorem WittSubspaceNs982.pow [CharP S p] (hm : Monotone Φ.F) (ha : WittSubspaceNs982 Φ 0 m a) (r : ℕ) : WittSubspaceNs982 Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact LinearRecurrenceNs54.mvpoly_poly_eq_lem.toR hm
  | succ r ih =>
    rw [pow_succ]
    have e := WittSubspaceNs982.mul hm ih ha
    rwa [add_zero] at e
theorem WittSubspaceNs982.arithmeticAction [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, WittSubspaceNs982 Φ γ m (z i)) (i : Fin n) :
    WittSubspaceNs982 Φ γ m (arithmeticAction B z i) := by
  show WittSubspaceNs982 Φ γ m (∑ j, (B.map (IsAbelianHeightsLePred24 p k S)) i j * z j)
  refine WittSubspaceNs982.core_arithmetic_prop_lem_8 hm fun j _ => ?_
  have e := WittSubspaceNs982.mul hm ((LinearRecurrenceNs54.IsAbelianHeightsLePred24 hk (B i j)).toR hm) (hz j)
  rwa [zero_add] at e
theorem witt_eq_of_coeff_lem_6 [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := WittSubspaceNs716.witt_eq_of_coeff_lem_14 h m
  have e : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = WittVector.truncate (m + 1) 0 :=
    witt_coeff_iff_lem_8.2 fun j hj => by rw [WittVector.zero_coeff]; exact hz j (by omega)
  rwa [map_sub, map_one, map_zero, sub_eq_zero] at e
end WittJetPolynomials
