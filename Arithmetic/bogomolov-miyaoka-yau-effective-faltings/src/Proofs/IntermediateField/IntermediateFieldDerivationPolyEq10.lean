module
public import Proofs.Polynomial.PolyRingHomSubringLt
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq4

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {k K : Type} [Field k] [Field K] [Algebra k K] {b : AuxNs1848 s k} {η : s.auxDef_1933} {x y : K}
  {sc : auxDef_12251 s.σ.g → k}

namespace AuxNs1848

theorem aux_lem_16021 (b : AuxNs1848 s k) (sc : auxDef_12251 s.σ.g → k) (η : s.auxDef_1933) (x : K) :
    (b.aux_sym_288 sc η).aux_sym_271 x = aeval x (b.aux_sym_4650 η) := rfl

theorem alg_hom_lem_56 : (b.aux_sym_288 sc η).aux_sym_42 x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.aux_sym_6956 η) := by
  simp [AuxNs3029.aux_sym_42, aux_sym_288, AuxNs1294.auxDef_5715]

theorem alg_hom_eq_lem_171 : (b.aux_sym_288 sc η).aux_sym_42 x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [AuxNs3029.aux_sym_42, aux_sym_288, AuxNs1294.auxDef_5715]

theorem alg_hom_aeval_of_derivation_lem_4 (D : Derivation k K K) : D (aeval x (b.aux_sym_4650 η)) =
    algebraMap k K (b.aux_sym_8676 η) * aeval x (derivative (b.auxDef_6200 η)) * D x := by
  rw [Derivation.map_aeval, aux_sym_4650, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem aux_lem_14704 (h : AuxNs4401.AuxNs364 b.branch b.core) {q : aux_sym_5642 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.aux_sym_177 q = AuxNs150.auxDef_3910 b.aux_sym_42 q := by
  have hi := h.inverse _ _ hq
  have aux_sym_8036 : b.aux_sym_42 q.2.2.1 - b.aux_sym_42 q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [aux_sym_177, AuxNs150.auxDef_3910, eq_div_iff aux_sym_8036, mul_assoc, mul_comm (b.branch _), aux_sym_42, aux_sym_42, hi, mul_one]

theorem aux_eq_lem_14140 (h : AuxNs4401.AuxNs364 b.branch b.core) (v : auxDef_58 (Fin s.β.r)) :
    polyDef_109 b.aux_sym_177 v = polyDef_109 (AuxNs150.auxDef_3910 b.aux_sym_42) v := by
  obtain ⟨⟨T, i, j⟩, hij, h_step_53039, h_step_23378⟩ := v
  simp only [polyDef_109, AuxNs150.auxDef_8968, AuxNs150.polyFinsetDef_3]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [aux_lem_14704 h (Ne.symm hij)]
  · rw [aux_lem_14704 h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact h_step_53039)]

theorem alg_hom_aeval_eq_lem_14 (h : AuxNs4401.AuxNs364 b.branch b.core) (v : auxDef_58 (Fin s.β.r)) (x : K) :
    aeval x (b.aux_sym_4650 (.inr v)) = (aeval x (AuxNs4401.polyCoeffSumDef_2 b.branch) - algebraMap k K (b.aux_sym_42 v.1.2.1)) /
      algebraMap k K (b.aux_sym_42 v.1.2.2 - b.aux_sym_42 v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have aux_sym_8036 : b.aux_sym_42 v.1.2.2 - b.aux_sym_42 v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 aux_sym_8036), aux_sym_4650, map_mul, aeval_C, map_sub, aeval_C]
  simp only [aux_sym_8676, aux_decl_415, auxDef_6200, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, aux_sym_42, aux_sym_42, hi, map_one, one_mul]

theorem aeval_eq_lem_78 (v : auxDef_58 (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.aux_sym_6956 (.inr v)) = aeval (aeval x (b.aux_sym_4650 (.inr v))) (polyDef_109 b.aux_sym_177 v) := by
  rw [aux_sym_6956, aevalAeval_C, aeval_comp]

private theorem AuxNs5487.aux_ne_zero_lem_6 (hb : b.AuxNs5487) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [AuxNs6744, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.AuxNs5487) (hxy : AuxNs2547 x y (b.aux_sym_4716 (s.auxDef_10157 η)))
  (hG : aevalAeval x y (derivative (b.aux_sym_4716 (s.auxDef_10157 η))) ≠ 0)
include hb hxy

theorem AuxNs5487.aux_lem_1284 : Transcendental k (aeval x (b.aux_sym_4650 η)) :=
  (aux_lem_11303 hb.branch (fun _ => 0) η).aux_lem_1284 (s.aux_lt_lem_867 η) hxy

theorem AuxNs5487.aeval_ne_zero_lem_23 : aeval (aeval x (b.aux_sym_4650 η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.aux_ne_zero_lem_6 (transcendental_iff.1 (hb.aux_lem_1284 hxy) _ h0)

theorem AuxNs5487.aux_sym_8590 {t : AuxNs1363 (auxDef_12251 s.σ.g) s.auxDef_3911 k}
    (ht : t.AuxNs545 (b.aux_sym_288 sc η) s.σ.auxDef_1669 (s.auxDef_922 η)) :
    t.AuxNs1608 (aeval x (b.aux_sym_4650 η)) ((b.aux_sym_288 sc η).aux_sym_42 x y) :=
  ((AuxNs1363.aux_iff_lem_2034 (aux_lem_11303 hb.branch sc η) (by have := AuxNs38.aux_le_lem_2594 s.σ; omega)
    (s.aux_lt_lem_867 η) hxy (hb.aux_ne_zero_lem_6)).1 ht).2

private theorem AuxNs5487.alg_hom_aeval_eq_lem_15 :
    aevalAeval x y (b.aux_sym_9082 η) * (aevalAeval x y (derivative (b.aux_sym_4716 (s.auxDef_10157 η))) ^ s.σ.auxDef_1669 *
      aeval x (derivative (b.auxDef_6200 η))) = algebraMap k K (b.aux_sym_91 η) * aevalAeval x y (b.aux_sym_6956 η) *
        aeval (aeval x (b.aux_sym_4650 η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.aux_sym_9082 η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem AuxNs5487.aux_ne_zero_lem_384 : aevalAeval x y (b.aux_sym_6956 η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.aux_sym_4716 c) ^ s.σ.auxDef_1669) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [aeval_eq_lem_78]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.aux_lem_1284 hxy) _ h0
    simp only [polyDef_109, AuxNs150.auxDef_8968, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold AuxNs150.polyFinsetDef_3 at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem AuxNs5487.aeval_ne_zero_of_derivation_lem {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.aux_sym_4650 η)) ≠ 0 := by
  have hunit : b.aux_sym_91 η * b.aux_sym_8676 η = 1 := (aux_lem_11303 hb.branch (fun _ => 0) η).unit
  have hρ : b.aux_sym_91 η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have h_step_31008 : b.aux_sym_8676 η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.aux_sym_9082 η) * (aevalAeval x y (derivative (b.aux_sym_4716 (s.auxDef_10157 η))) ^
      s.σ.auxDef_1669 * aeval x (derivative (b.auxDef_6200 η))) ≠ 0 := by
    rw [hb.alg_hom_aeval_eq_lem_15 hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.aux_ne_zero_lem_384 hxy hG))
      (hb.aeval_ne_zero_lem_23 hxy)
  rw [alg_hom_aeval_of_derivation_lem_4]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 h_step_31008) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem AuxNs5487.alg_hom_aeval_of_derivation_lem_2 (D : Derivation k K K) (i : auxDef_13761 s.σ.g) {h : K}
    (hh : aevalAeval x y (b.aux_sym_1845 (s.auxDef_10157 η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.aux_sym_4716 (s.auxDef_10157 η))) ^ (i.1.1 * s.σ.auxDef_1669)) :
    (b.aux_sym_288 sc η).aux_sym_42 x y (.inl i) * D (aeval x (b.aux_sym_4650 η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.aux_sym_6956 η) ^ i.1.1 := by
  have hunit : b.aux_sym_91 η * b.aux_sym_8676 η = 1 := (aux_lem_11303 hb.branch (fun _ => 0) η).unit
  have h_step_16601 := hb.aeval_ne_zero_lem_23 hxy (η := η)
  have he := hb.alg_hom_aeval_eq_lem_15 hxy
  set aux_sym_4596 := aeval (aeval x (b.aux_sym_4650 η)) (b.denom η)
  set aux_sym_2617 := aevalAeval x y (derivative (b.aux_sym_4716 (s.auxDef_10157 η)))
  set cof := aevalAeval x y (b.aux_sym_9082 η)
  set P := aeval x (derivative (b.auxDef_6200 η))
  set μ := aevalAeval x y (b.aux_sym_6956 η)
  have key : aux_sym_2617 ^ s.σ.auxDef_1669 * (cof * algebraMap k K (b.aux_sym_8676 η) * P / aux_sym_4596) = μ := by
    rw [← mul_div_assoc, div_eq_iff h_step_16601]
    calc aux_sym_2617 ^ s.σ.auxDef_1669 * (cof * algebraMap k K (b.aux_sym_8676 η) * P)
        = algebraMap k K (b.aux_sym_8676 η) * (cof * (aux_sym_2617 ^ s.σ.auxDef_1669 * P)) := by ring
      _ = algebraMap k K (b.aux_sym_91 η * b.aux_sym_8676 η) * μ * aux_sym_4596 := by rw [he, map_mul]; ring
      _ = μ * aux_sym_4596 := by rw [hunit, map_one, one_mul]
  have aux_sym_6589 : (b.aux_sym_288 sc η).aux_sym_42 x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.aux_sym_1845 (s.auxDef_10157 η) (s.basis i)) * cof ^ i.1.1 /
        aux_sym_4596 ^ i.1.1 := by
    rw [AuxNs3029.aux_sym_42, aux_lem_16021]
    simp [aux_sym_288, AuxNs1294.auxDef_5715, aux_sym_4596, cof, mul_assoc]
  rw [aux_sym_6589, alg_hom_aeval_of_derivation_lem_4, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.aux_sym_1845 (s.auxDef_10157 η) (s.basis i)) * cof ^ i.1.1 /
        aux_sym_4596 ^ i.1.1 * (algebraMap k K (b.aux_sym_8676 η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.aux_sym_1845 (s.auxDef_10157 η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.aux_sym_8676 η) * P / aux_sym_4596) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end AuxNs1848

end aux_sym_5167.aux_sym_3096
