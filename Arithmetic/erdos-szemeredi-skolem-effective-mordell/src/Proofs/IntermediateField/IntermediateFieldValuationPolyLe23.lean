module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleDefs2
public import Proofs.Polynomial.PolyRingHomFinset7

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem alg_hom_le_lem_15 (Q : aux_sym_360 k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem aux_le_lem_2385 {Q : aux_sym_360 k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem aux_lt_lem_1174 {Q : aux_sym_360 k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem eq_of_finset_sum_lem_5 (Q : aux_sym_360 k K) {n : ℕ} {f : ℕ → K} {t : K}
    (aux_sym_875 : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (aux_sym_706 : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := aux_lt_lem_1174 hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, aux_sym_875, one_mul, ← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have h_step_13577 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((aux_le_lem_2385 hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at h_step_13577
    exact lt_irrefl _ h_step_13577
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have e : f 0 = -∑ j ∈ Finset.range n, f (j + 1) * t ^ (j + 1) := by
    rw [Finset.sum_range_succ'] at ht
    simp only [pow_zero, mul_one] at ht
    linear_combination ht
  have h0 : Q.1 (f 0) < 1 := by
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hf (j + 1) (by omega))).trans_lt
      ((aux_le_lem_2385 hle (by omega)).trans_lt hlt)
  rw [aux_sym_706] at h0
  exact lt_irrefl _ h0

private theorem finset_sum_eq_zero_lem_3 {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
    (h : ∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j = 0 := by
  have e : ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j =
      (∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j)) / (u * W) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Nat.add_sub_cancel_left, div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hW) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hW)))
        (pow_ne_zero _ (mul_ne_zero hu hW))]
    ring
  rw [e, h, zero_div]

private theorem alg_hom_coeff_lt_of_poly_lem_2 (Q : aux_sym_360 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := aux_lt_lem_1174 hx
  have e : aeval x p / x ^ d - algebraMap k K (p.coeff d) =
      ∑ i ∈ Finset.range d, algebraMap k K (p.coeff i) * x⁻¹ ^ (d - i) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_div, Finset.sum_div]
    simp only [Algebra.smul_def]
    rw [mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hm, show i + m + 1 - i = m + 1 by omega, inv_pow, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)]
    ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi' => ?_
  have := Finset.mem_range.1 hi'
  rw [map_mul]
  exact (mul_le_of_le_one_left' (alg_hom_le_lem_15 Q _)).trans_lt
    ((aux_le_lem_2385 hi.le (by omega)).trans_lt hi)

private theorem aeval_le_of_poly_lem_2 (Q : aux_sym_360 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (alg_hom_coeff_lt_of_poly_lem_2 Q hx hp).le (alg_hom_le_lem_15 Q _)

private theorem aeval_eq_of_poly_coeff_lem_2 (Q : aux_sym_360 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (alg_hom_coeff_lt_of_poly_lem_2 Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev AuxNs1848.auxDef_7343 {s : AuxNs1294} {k : Type} [Field k] [IsAlgClosed k] (b : AuxNs1848 s k)
    (C : aux_decl_720 b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.auxDef_6814 C.ξ C.υ (AuxNs38.aux_sym_4716 b.core) (AuxNs38.polyDef_198 b.core) c

private theorem aux_lt_lem_714 (s : AuxNs1294) : 0 < s.σ.auxDef_1669 := by
  have := s.σ.two_le
  unfold AuxNs38.auxDef_1669
  omega

variable {s : AuxNs1294} {k : Type} [Field k] [IsAlgClosed k] {b : AuxNs1848 s k} {P : AuxNs484 k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.AuxNs5487 b A B e) (C : aux_decl_720 b.core)

private theorem aux_ne_zero_lem_84 (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_1845 A (s.σ.s c j)) = b.auxDef_7343 C c j * lam := by
  have hpc := C.aux_sym_7173.toAuxStruct20.aux_lem_30649
  have hD : aux_sym_1376 k C.ξ (b.aux_sym_6969 C A) ≠ 0 := (aux_iff_lem_1412 (b.aux_lem_20657 C)).1 (hpc.aux_sym_4098 A)
  have hg := b.aux_ne_zero_lem_422 C A
  refine ⟨aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (derivative (b.aux_sym_4716 A)) ^ (4 * s.σ.auxDef_1669) /
    aux_sym_1376 k C.ξ (b.aux_sym_6969 C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have aux_sym_6589 := C.aux_sym_7173.value A (s.σ.s c j)
  simp only [AuxNs38.auxDef_284, s.σ.aux_sym_8720] at aux_sym_6589
  have e : b.auxDef_7343 C c j = s.σ.polyDef_134 C.ξ C.υ (AuxNs38.aux_sym_4716 b.core) (AuxNs38.polyDef_198 b.core) A 4
      (b.aux_sym_1845 A (s.σ.s c j)) := aux_sym_6589
  rw [e, AuxNs38.polyDef_134, aux_sym_10157]
  field_simp

private theorem aux_lem_31767 {Q : aux_sym_360 k C.K} {z : C.K} (hz : AuxNs2323 (((4 : ℕ) : ℤ) • aux_sym_10661 k C.ξ) z Q)
    (aux_sym_6589 : Q.1 (polyDef_216 (b.auxDef_7343 C B) (b.aux_sym_4716 B)) = Q.1 z ^ s.σ.auxDef_1669) :
    AuxNs6688 (b.aux_sym_6969 C B) (b.auxDef_3203 C B) (b.aux_sym_4716 B) Q := by
  refine ((C.aux_sym_7173.aux_sym_7565 B).poly_iff_lem_4 Q).1 ?_
  unfold AuxNs2323 at hz ⊢
  rw [aux_sym_6589, hz, C.aux_sym_7173.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem AuxNs484.AuxNs5487.aux_lem_183 {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.auxDef_1669 + 1), aeval (b.aux_sym_6969 C A) (P.χ.coeff j) / (w ^ s.σ.auxDef_1669) ^ (s.σ.auxDef_1669 - j) *
      (polyDef_216 (b.auxDef_7343 C B) (b.aux_sym_4716 B) / (b.auxDef_7343 C A 0 * w) ^ s.σ.auxDef_1669) ^ j = 0 := by
  obtain ⟨lam, aux_sym_6910, aux_sym_1515⟩ := aux_ne_zero_lem_84 C A
  have hpc := C.aux_sym_7173.toAuxStruct20.aux_lem_30649
  have hp := b.aux_lem_24313 C A
  have hB0 : b.auxDef_7343 C B 0 ≠ 0 := (C.aux_sym_7173.aux_sym_7565 B).aux_sym_356.1
  have h_step_37854 : b.auxDef_7343 C A 0 ≠ 0 := (C.aux_sym_7173.aux_sym_7565 A).aux_sym_356.1
  have hu : b.aux_sym_6969 C B * aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_1845 A (s.σ.s B 0)) =
      aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_1845 A (s.σ.s B 1)) := by
    rw [aux_sym_1515, aux_sym_1515]
    change b.auxDef_7343 C B 1 / b.auxDef_7343 C B 0 * _ = _
    field_simp
  have aux_sym_6589 : b.auxDef_3203 C B * aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_1845 A (s.σ.s B 0)) =
      aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_1845 A (s.σ.s B 2)) := by
    rw [aux_sym_1515, aux_sym_1515]
    change b.auxDef_7343 C B 2 / b.auxDef_7343 C B 0 * _ = _
    field_simp
  have aux_sym_10215 : aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (s.σ.polyDef_147 b.aux_sym_4716 (b.aux_sym_1845 A) B) =
      aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_1845 A (s.σ.s B 0)) ^ (s.σ.auxDef_1669 - 1) *
        aevalAeval (b.aux_sym_6969 C B) (b.auxDef_3203 C B) (derivative (b.aux_sym_4716 B)) :=
    AuxNs38.eq_of_poly_lem_171 hu aux_sym_6589 (hpc.fld_1937 B).aux_lem_224
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_4716 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aux_sym_10215, aux_sym_1515, pow_mul] at e0
  have e1 := finset_sum_eq_zero_lem_3 (W := w ^ s.σ.auxDef_1669) (pow_ne_zero _ (mul_ne_zero h_step_37854 aux_sym_6910)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.auxDef_1669 + 1), aeval (b.aux_sym_6969 C A) (P.χ.coeff j) /
    (w ^ s.σ.auxDef_1669) ^ (s.σ.auxDef_1669 - j) * t ^ j) ?_).trans e1
  rw [polyDef_216, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.auxDef_1669 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (aux_lt_lem_714 s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem AuxNs484.AuxNs5487.of_aeval_lem_17 {Q : aux_sym_360 k C.K} (hx : Q.1 (b.aux_sym_6969 C A) ≤ 1)
    (hn : Q.1 (aeval (b.aux_sym_6969 C A) P.n) = 1) : AuxNs6688 (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_4716 A) Q := by
  have hp := b.aux_lem_24313 C A
  have hy : Q.1 (b.auxDef_3203 C A) ≤ 1 := le_of_poly_lem_2 Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (b.aux_sym_4716 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (le_of_poly_lem_13 Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) (derivative (b.aux_sym_4716 A)) ^ s.σ.auxDef_1669 *
      aevalAeval (b.aux_sym_6969 C A) (b.auxDef_3203 C A) P.fld_2484) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (le_of_poly_lem_13 Q hx hy _)).trans_lt
      ((aux_le_lem_2385 hlt.le (aux_lt_lem_714 s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem AuxNs484.AuxNs5487.of_aeval_lem_14 (he : 0 < e) {Q : aux_sym_360 k C.K}
    (hQ : ¬(Q.1 (b.aux_sym_6969 C A) ≤ 1 ∧ Q.1 (aeval (b.aux_sym_6969 C A) P.n) = 1)) :
    AuxNs6688 (b.aux_sym_6969 C B) (b.auxDef_3203 C B) (b.aux_sym_4716 B) Q := by
  have hA := C.aux_sym_7173.aux_sym_7565 A
  have h_step_37854 : b.auxDef_7343 C A 0 ≠ 0 := hA.aux_sym_356.1
  have aux_sym_875 : aeval (b.aux_sym_6969 C A) (P.χ.coeff s.σ.auxDef_1669) = 1 := by rw [h.fld_2830.1, map_one]
  by_cases hx : Q.1 (b.aux_sym_6969 C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.aux_sym_6969 C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using le_of_poly_lem_13 Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.aux_sym_6969 C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.aux_sym_1393
    have e1 := congrArg (aeval (b.aux_sym_6969 C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.aux_sym_6969 C A) P.a * aeval (b.aux_sym_6969 C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have h_step_13302 : Q.1 (aeval (b.aux_sym_6969 C A) P.polyCoeffDef_32) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.aux_sym_6969 C A) P.polyCoeffDef_32 ^ e) * Q.1 (aeval (b.aux_sym_6969 C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((aux_le_lem_2385 hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.aux_sym_6969 C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [AuxNs484.polyCoeffDef_32, map_mul, aeval_C, map_mul] at h_step_13302
      have h2 := (mul_le_of_le_one_left' (alg_hom_le_lem_15 Q P.lcInv)).trans_lt hlt
      rw [h_step_13302] at h2
      exact lt_irrefl _ h2
    have aux_sym_5102 := eq_of_finset_sum_lem_5 Q
      (f := fun j => aeval (b.aux_sym_6969 C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.auxDef_1669) ^ (s.σ.auxDef_1669 - j))
      (by simp [aux_sym_875]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.aux_lem_183 C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 h_step_37854))] at aux_sym_5102
    exact aux_lem_31767 C ((hA.aux_iff_lem_1540 Q).1 hx) aux_sym_5102
  · have hx1 : 1 < Q.1 (b.aux_sym_6969 C A) := lt_of_not_ge hx
    have hx0 : b.aux_sym_6969 C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : AuxNs2323 (((4 : ℕ) : ℤ) • aux_sym_10661 k C.ξ) (b.auxDef_7343 C A 0 * b.aux_sym_6969 C A) Q := by
      have e2 : b.auxDef_7343 C A 0 * b.aux_sym_6969 C A = b.auxDef_7343 C A 1 := by
        change _ * (b.auxDef_7343 C A 1 / b.auxDef_7343 C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.aux_iff_lem_1540 Q).2 h0)
    have h_step_36023 : ∀ j ≤ s.σ.auxDef_1669, Q.1 (aeval (b.aux_sym_6969 C A) (P.χ.coeff j) /
        (b.aux_sym_6969 C A ^ s.σ.auxDef_1669) ^ (s.σ.auxDef_1669 - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.auxDef_1669]
      exact aeval_le_of_poly_lem_2 Q hx1 (h.poly_coeff_fld j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.auxDef_1669 * s.σ.auxDef_1669) = 1 := by
      have h2 := h.aux_sym_9797.1
      rwa [AuxNs484.polyCoeffDef_32, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.aux_sym_6969 C A) (P.χ.coeff 0) /
        (b.aux_sym_6969 C A ^ s.σ.auxDef_1669) ^ (s.σ.auxDef_1669 - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact aeval_eq_of_poly_coeff_lem_2 Q hx1 ((h.poly_coeff_fld 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have aux_sym_5102 := eq_of_finset_sum_lem_5 Q
      (f := fun j => aeval (b.aux_sym_6969 C A) (P.χ.coeff j) / (b.aux_sym_6969 C A ^ s.σ.auxDef_1669) ^ (s.σ.auxDef_1669 - j))
      (by simp [aux_sym_875]) h_step_36023 h0 (h.aux_lem_183 C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero h_step_37854 hx0)))] at aux_sym_5102
    exact aux_lem_31767 C hs1 aux_sym_5102

end aux_sym_5167.aux_sym_3096
