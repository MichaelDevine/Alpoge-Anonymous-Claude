module
public import Proofs.MatrixLinear.CurveReductionMvpolyPolyInf
public import Proofs.CoreArithmetic.CurveReductionMvpolyPolyNat

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem inj_nat_deg_le_lem (Q : CoreArithmeticNs226 k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem artin_galois_le_lem_788 {Q : CoreArithmeticNs226 k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem artin_galois_ne_zero_lem_782 {Q : CoreArithmeticNs226 k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem artin_galois_eq_of_sum_lem_20 (Q : CoreArithmeticNs226 k K) {n : ℕ} {f : ℕ → K} {t : K}
    (matrix_eq_lem_224 : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (core_arithmetic_eq_zero_lem_46 : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := artin_galois_ne_zero_lem_782 hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, matrix_eq_lem_224, one_mul, ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have h_lt_hyp_516 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((artin_galois_le_lem_788 hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at h_lt_hyp_516
    exact lt_irrefl _ h_lt_hyp_516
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
      ((artin_galois_le_lem_788 hle (by omega)).trans_lt hlt)
  rw [core_arithmetic_eq_zero_lem_46] at h0
  exact lt_irrefl _ h0

private theorem sum_eq_zero_lem_86 {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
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

private theorem coeff_lt_of_nat_deg_lem_2 (Q : CoreArithmeticNs226 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := artin_galois_ne_zero_lem_782 hx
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
  exact (mul_le_of_le_one_left' (inj_nat_deg_le_lem Q _)).trans_lt
    ((artin_galois_le_lem_788 hi.le (by omega)).trans_lt hi)

private theorem artin_galois_le_of_nat_deg_lem_4 (Q : CoreArithmeticNs226 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (coeff_lt_of_nat_deg_lem_2 Q hx hp).le (inj_nat_deg_le_lem Q _)

private theorem artin_galois_eq_of_coeff_nat_deg_lem_6 (Q : CoreArithmeticNs226 k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (coeff_lt_of_nat_deg_lem_2 Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev CoreArithmeticNs1012.artinGaloisDef_868 {s : ArtinGaloisNs502} {k : Type} [Field k] [IsAlgClosed k] (b : CoreArithmeticNs1012 s k)
    (C : IsMvpolyPolyInfPlaceExistsPred4 b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.artinGaloisDef_798 C.ξ C.υ (WittSubspaceNs8.mvpolyPolyDef_636 b.core) (WittSubspaceNs8.coreArithmeticDef_2572 b.core) c

private theorem artin_galois_lt_lem_484 (s : ArtinGaloisNs502) : 0 < s.σ.coreArithmeticDef_362 := by
  have := s.σ.two_le
  unfold WittSubspaceNs8.coreArithmeticDef_362
  omega

variable {s : ArtinGaloisNs502} {k : Type} [Field k] [IsAlgClosed k] {b : CoreArithmeticNs1012 s k} {P : CoreArithmeticNs244 k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.ArtinGaloisNs2492 b A B e) (C : IsMvpolyPolyInfPlaceExistsPred4 b.core)

private theorem artin_galois_ne_zero_lem_48 (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.coreArithmeticDef_472 A (s.σ.s c j)) = b.artinGaloisDef_868 C c j * lam := by
  have hpc := C.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198
  have hD : matrixLinearDef_196 k C.ξ (b.matrixLinearDef_1008 C A) ≠ 0 := (artin_galois_iff_lem_552 (b.artin_galois_eq_lem_6484 C)).1 (hpc.IsMvpolyPolyExistsPred114 A)
  have hg := b.deriv_ne_zero_lem_16 C A
  refine ⟨aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (derivative (b.mvpolyPolyDef_636 A)) ^ (4 * s.σ.coreArithmeticDef_362) /
    matrixLinearDef_196 k C.ξ (b.matrixLinearDef_1008 C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have core_arithmetic_eq_lem_15176 := C.witt_subspace_eq_lem_2302.value A (s.σ.s c j)
  simp only [WittSubspaceNs8.artinGaloisDef_68, s.σ.prop_fld_1860] at core_arithmetic_eq_lem_15176
  have e : b.artinGaloisDef_868 C c j = s.σ.artinGaloisDef_1016 C.ξ C.υ (WittSubspaceNs8.mvpolyPolyDef_636 b.core) (WittSubspaceNs8.coreArithmeticDef_2572 b.core) A 4
      (b.coreArithmeticDef_472 A (s.σ.s c j)) := core_arithmetic_eq_lem_15176
  rw [e, WittSubspaceNs8.artinGaloisDef_1016, derivDef_126]
  field_simp

private theorem artin_galois_prop_lem_2956 {Q : CoreArithmeticNs226 k C.K} {z : C.K} (hz : ArtinGaloisNs998 (((4 : ℕ) : ℤ) • submoduleSuppDef k C.ξ) z Q)
    (core_arithmetic_eq_lem_15176 : Q.1 (derivNatDegDef (b.artinGaloisDef_868 C B) (b.mvpolyPolyDef_636 B)) = Q.1 z ^ s.σ.coreArithmeticDef_362) :
    ArtinGaloisNs3078 (b.matrixLinearDef_1008 C B) (b.matrixLinearDef_378 C B) (b.mvpolyPolyDef_636 B) Q := by
  refine ((C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 B).nat_deg_iff_lem_16 Q).1 ?_
  unfold ArtinGaloisNs998 at hz ⊢
  rw [core_arithmetic_eq_lem_15176, hz, C.witt_subspace_eq_lem_2302.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem CoreArithmeticNs244.ArtinGaloisNs2492.coeff_sum_eq_zero_lem {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.coreArithmeticDef_362 + 1), aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff j) / (w ^ s.σ.coreArithmeticDef_362) ^ (s.σ.coreArithmeticDef_362 - j) *
      (derivNatDegDef (b.artinGaloisDef_868 C B) (b.mvpolyPolyDef_636 B) / (b.artinGaloisDef_868 C A 0 * w) ^ s.σ.coreArithmeticDef_362) ^ j = 0 := by
  obtain ⟨lam, val_fld_4140, zmodDef_48⟩ := artin_galois_ne_zero_lem_48 C A
  have hpc := C.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198
  have hp := b.deriv_ne_zero_lem_44 C A
  have hB0 : b.artinGaloisDef_868 C B 0 ≠ 0 := (C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 B).matrix_linear_ne_zero_lem_18.1
  have h_ne_zero_hyp_1368 : b.artinGaloisDef_868 C A 0 ≠ 0 := (C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 A).matrix_linear_ne_zero_lem_18.1
  have hu : b.matrixLinearDef_1008 C B * aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.coreArithmeticDef_472 A (s.σ.s B 0)) =
      aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.coreArithmeticDef_472 A (s.σ.s B 1)) := by
    rw [zmodDef_48, zmodDef_48]
    change b.artinGaloisDef_868 C B 1 / b.artinGaloisDef_868 C B 0 * _ = _
    field_simp
  have core_arithmetic_eq_lem_15176 : b.matrixLinearDef_378 C B * aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.coreArithmeticDef_472 A (s.σ.s B 0)) =
      aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.coreArithmeticDef_472 A (s.σ.s B 2)) := by
    rw [zmodDef_48, zmodDef_48]
    change b.artinGaloisDef_868 C B 2 / b.artinGaloisDef_868 C B 0 * _ = _
    field_simp
  have mvpoly_poly_log_height_exists_lem_14 : aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (s.σ.derivDef_90 b.mvpolyPolyDef_636 (b.coreArithmeticDef_472 A) B) =
      aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.coreArithmeticDef_472 A (s.σ.s B 0)) ^ (s.σ.coreArithmeticDef_362 - 1) *
        aevalAeval (b.matrixLinearDef_1008 C B) (b.matrixLinearDef_378 C B) (derivative (b.mvpolyPolyDef_636 B)) :=
    WittSubspaceNs8.core_arithmetic_eq_lem_14840 hu core_arithmetic_eq_lem_15176 (hpc.nat_deg_fld_2 B).mvpoly_poly_deriv_mem_lem
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.mvpolyPolyDef_636 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, mvpoly_poly_log_height_exists_lem_14, zmodDef_48, pow_mul] at e0
  have e1 := sum_eq_zero_lem_86 (W := w ^ s.σ.coreArithmeticDef_362) (pow_ne_zero _ (mul_ne_zero h_ne_zero_hyp_1368 val_fld_4140)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.coreArithmeticDef_362 + 1), aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff j) /
    (w ^ s.σ.coreArithmeticDef_362) ^ (s.σ.coreArithmeticDef_362 - j) * t ^ j) ?_).trans e1
  rw [derivNatDegDef, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.coreArithmeticDef_362 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (artin_galois_lt_lem_484 s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem CoreArithmeticNs244.ArtinGaloisNs2492.artin_galois_prop_lem_2620 {Q : CoreArithmeticNs226 k C.K} (hx : Q.1 (b.matrixLinearDef_1008 C A) ≤ 1)
    (hn : Q.1 (aeval (b.matrixLinearDef_1008 C A) P.n) = 1) : ArtinGaloisNs3078 (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.mvpolyPolyDef_636 A) Q := by
  have hp := b.deriv_ne_zero_lem_44 C A
  have hy : Q.1 (b.matrixLinearDef_378 C A) ≤ 1 := artin_galois_le_lem_34 Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (b.mvpolyPolyDef_636 A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (artin_galois_le_lem_358 Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) (derivative (b.mvpolyPolyDef_636 A)) ^ s.σ.coreArithmeticDef_362 *
      aevalAeval (b.matrixLinearDef_1008 C A) (b.matrixLinearDef_378 C A) P.prop_fld_1980) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (artin_galois_le_lem_358 Q hx hy _)).trans_lt
      ((artin_galois_le_lem_788 hlt.le (artin_galois_lt_lem_484 s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem CoreArithmeticNs244.ArtinGaloisNs2492.artin_galois_prop_lem_2324 (he : 0 < e) {Q : CoreArithmeticNs226 k C.K}
    (hQ : ¬(Q.1 (b.matrixLinearDef_1008 C A) ≤ 1 ∧ Q.1 (aeval (b.matrixLinearDef_1008 C A) P.n) = 1)) :
    ArtinGaloisNs3078 (b.matrixLinearDef_1008 C B) (b.matrixLinearDef_378 C B) (b.mvpolyPolyDef_636 B) Q := by
  have hA := C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 A
  have h_ne_zero_hyp_1368 : b.artinGaloisDef_868 C A 0 ≠ 0 := hA.matrix_linear_ne_zero_lem_18.1
  have matrix_eq_lem_224 : aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff s.σ.coreArithmeticDef_362) = 1 := by rw [h.val_fld_6388.1, map_one]
  by_cases hx : Q.1 (b.matrixLinearDef_1008 C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.matrixLinearDef_1008 C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using artin_galois_le_lem_358 Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.matrixLinearDef_1008 C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.artin_galois_eq_lem_1140
    have e1 := congrArg (aeval (b.matrixLinearDef_1008 C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.matrixLinearDef_1008 C A) P.a * aeval (b.matrixLinearDef_1008 C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have h_dvd_hyp_62 : Q.1 (aeval (b.matrixLinearDef_1008 C A) P.coeffDef_66) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.matrixLinearDef_1008 C A) P.coeffDef_66 ^ e) * Q.1 (aeval (b.matrixLinearDef_1008 C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((artin_galois_le_lem_788 hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [CoreArithmeticNs244.coeffDef_66, map_mul, aeval_C, map_mul] at h_dvd_hyp_62
      have h2 := (mul_le_of_le_one_left' (inj_nat_deg_le_lem Q P.lcInv)).trans_lt hlt
      rw [h_dvd_hyp_62] at h2
      exact lt_irrefl _ h2
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := artin_galois_eq_of_sum_lem_20 Q
      (f := fun j => aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.coreArithmeticDef_362) ^ (s.σ.coreArithmeticDef_362 - j))
      (by simp [matrix_eq_lem_224]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.coeff_sum_eq_zero_lem C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 h_ne_zero_hyp_1368))] at witt_subspace_prop_of_mvpoly_poly_lem_138
    exact artin_galois_prop_lem_2956 C ((hA.artin_galois_iff_lem_610 Q).1 hx) witt_subspace_prop_of_mvpoly_poly_lem_138
  · have hx1 : 1 < Q.1 (b.matrixLinearDef_1008 C A) := lt_of_not_ge hx
    have hx0 : b.matrixLinearDef_1008 C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : ArtinGaloisNs998 (((4 : ℕ) : ℤ) • submoduleSuppDef k C.ξ) (b.artinGaloisDef_868 C A 0 * b.matrixLinearDef_1008 C A) Q := by
      have e2 : b.artinGaloisDef_868 C A 0 * b.matrixLinearDef_1008 C A = b.artinGaloisDef_868 C A 1 := by
        change _ * (b.artinGaloisDef_868 C A 1 / b.artinGaloisDef_868 C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.artin_galois_iff_lem_610 Q).2 h0)
    have h_step_hyp_40776 : ∀ j ≤ s.σ.coreArithmeticDef_362, Q.1 (aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff j) /
        (b.matrixLinearDef_1008 C A ^ s.σ.coreArithmeticDef_362) ^ (s.σ.coreArithmeticDef_362 - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.coreArithmeticDef_362]
      exact artin_galois_le_of_nat_deg_lem_4 Q hx1 (h.coeff_nat_deg_le_fld j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) = 1 := by
      have h2 := h.detDef_34.1
      rwa [CoreArithmeticNs244.coeffDef_66, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff 0) /
        (b.matrixLinearDef_1008 C A ^ s.σ.coreArithmeticDef_362) ^ (s.σ.coreArithmeticDef_362 - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact artin_galois_eq_of_coeff_nat_deg_lem_6 Q hx1 ((h.coeff_nat_deg_le_fld 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := artin_galois_eq_of_sum_lem_20 Q
      (f := fun j => aeval (b.matrixLinearDef_1008 C A) (P.χ.coeff j) / (b.matrixLinearDef_1008 C A ^ s.σ.coreArithmeticDef_362) ^ (s.σ.coreArithmeticDef_362 - j))
      (by simp [matrix_eq_lem_224]) h_step_hyp_40776 h0 (h.coeff_sum_eq_zero_lem C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero h_ne_zero_hyp_1368 hx0)))] at witt_subspace_prop_of_mvpoly_poly_lem_138
    exact artin_galois_prop_lem_2956 C hs1 witt_subspace_prop_of_mvpoly_poly_lem_138

end Arithmetic2.CurveReduction
