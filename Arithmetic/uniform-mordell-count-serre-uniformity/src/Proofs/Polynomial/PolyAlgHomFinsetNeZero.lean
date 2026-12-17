module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries3

@[expose] public section

namespace AuxNs3019

open scoped Polynomial

variable {L : Type} [Field L]

private lemma poly_alg_hom_ne_zero_lem_16 {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma poly_alg_hom_eq_lem_4 (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (poly_alg_hom_ne_zero_lem_16 r.denom_ne_zero)] at h
  exact h.symm

theorem poly_alg_hom_lem_11 (P Q : L[X]) (hQ : Q ≠ 0) :
    polyAlgHomDef_15 (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := poly_alg_hom_ne_zero_lem_16 hQ
  have hd' := poly_alg_hom_ne_zero_lem_16 r.denom_ne_zero
  have hm := poly_alg_hom_eq_lem_4 r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have aux_sym_4918 : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) aux_sym_4918
  simp only [map_mul, map_add] at e1 e2
  unfold polyAlgHomDef_15
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem poly_alg_hom_lem_14 {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    polyAlgHomDef_15 r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact poly_alg_hom_lem_11 P Q hQ

theorem poly_alg_hom_lem_28 (P : L[X]) :
    polyAlgHomDef_15 (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [poly_alg_hom_lem_14 (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem aux_eq_zero_lem_412 (c : L) : polyAlgHomDef_15 (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, poly_alg_hom_lem_28]
  simp

theorem aux_eq_lem_13386 : polyAlgHomDef_15 (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, poly_alg_hom_lem_28]
  simp

theorem aux_eq_zero_lem_1654 : polyAlgHomDef_15 (0 : RatFunc L) = 0 := by
  have h := poly_alg_hom_lem_28 (0 : L[X])
  simpa using h

theorem alg_hom_eq_zero_lem_8 (c : L) :
    polyAlgHomDef_15 (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, poly_alg_hom_lem_28]
  simp

private lemma poly_alg_hom_eq_lem_39 (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem aux_eq_lem_8508 (r s : RatFunc L) :
    polyAlgHomDef_15 (r + s) = polyAlgHomDef_15 r + polyAlgHomDef_15 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := poly_alg_hom_ne_zero_lem_16 h1
  have a2 := poly_alg_hom_ne_zero_lem_16 h2
  have hr := poly_alg_hom_eq_lem_4 r
  have hs := poly_alg_hom_eq_lem_4 s
  rw [poly_alg_hom_lem_14 h1 (poly_alg_hom_eq_lem_39 r), poly_alg_hom_lem_14 h2 (poly_alg_hom_eq_lem_39 s),
    poly_alg_hom_lem_14 (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (poly_alg_hom_ne_zero_lem_16 (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem aux_eq_lem_9018 (r s : RatFunc L) :
    polyAlgHomDef_15 (r * s) = polyAlgHomDef_15 r * s + r * polyAlgHomDef_15 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := poly_alg_hom_ne_zero_lem_16 h1
  have a2 := poly_alg_hom_ne_zero_lem_16 h2
  have hr := poly_alg_hom_eq_lem_4 r
  have hs := poly_alg_hom_eq_lem_4 s
  have aux_sym_5656 := poly_alg_hom_eq_lem_39 r
  have aux_sym_4847 := poly_alg_hom_eq_lem_39 s
  rw [poly_alg_hom_lem_14 h1 aux_sym_5656, poly_alg_hom_lem_14 h2 aux_sym_4847,
    poly_alg_hom_lem_14 (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (poly_alg_hom_ne_zero_lem_16 (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear aux_sym_5656 aux_sym_4847
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem aux_eq_lem_10515 (c : L) (r : RatFunc L) :
    polyAlgHomDef_15 (RatFunc.C c * r) = RatFunc.C c * polyAlgHomDef_15 r := by
  rw [aux_eq_lem_9018, aux_eq_zero_lem_412, zero_mul, zero_add]

theorem aux_eq_lem_13041 (r : RatFunc L) : polyAlgHomDef_15 (-r) = -polyAlgHomDef_15 r := by
  have h := aux_eq_lem_8508 r (-r)
  rw [add_neg_cancel, aux_eq_zero_lem_1654] at h
  linear_combination -h

theorem aux_eq_lem_6037 (r s : RatFunc L) :
    polyAlgHomDef_15 (r - s) = polyAlgHomDef_15 r - polyAlgHomDef_15 s := by
  rw [sub_eq_add_neg, aux_eq_lem_8508, aux_eq_lem_13041, ← sub_eq_add_neg]

theorem sum_eq_of_finset_lem_3 {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    polyAlgHomDef_15 (∑ i ∈ s, f i) = ∑ i ∈ s, polyAlgHomDef_15 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, aux_eq_zero_lem_1654]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_eq_lem_8508, ih]

theorem aux_eq_lem_8310 (r : RatFunc L) (n : ℕ) :
    polyAlgHomDef_15 (r ^ n) = n * r ^ (n - 1) * polyAlgHomDef_15 r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), poly_alg_hom_lem_28]
    simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_9018, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem poly_aeval_lem_3 (I : RatFunc L) (P : L[X]) :
    polyAlgHomDef_15 (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * polyAlgHomDef_15 I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, aux_eq_lem_8508, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      aux_eq_lem_9018, aux_eq_lem_8310, alg_hom_eq_zero_lem_8]
    simp only [map_mul, map_natCast]
    ring

theorem aux_eq_lem_4722 (r s : RatFunc L) (hs : s ≠ 0) :
    polyAlgHomDef_15 (r / s) = (polyAlgHomDef_15 r * s - r * polyAlgHomDef_15 s) / s ^ 2 := by
  have h := aux_eq_lem_9018 (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - polyAlgHomDef_15 s * hc

end AuxNs3019
