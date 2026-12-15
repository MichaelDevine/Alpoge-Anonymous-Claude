import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G.AbelianHeightsNs202

open Finset PowerSeries

theorem combinatorics_graph_eq_lem_2448 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem polynomial_rings_eq_zero_lem_334 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) :
    (⇑D)^[n] (0 : A) = 0 :=
  Function.iterate_fixed (map_zero D) n

theorem combinatorics_graph_eq_zero_lem_518 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) :
    (⇑D)^[n + 1] (1 : A) = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, polynomial_rings_eq_zero_lem_334]

theorem sum_mem_lem_2194 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • ((⇑D)^[mvpolyPolyAbsDef_78.1] a * (⇑D)^[mvpolyPolyAbsDef_78.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

theorem combinatorics_graph_eq_lem_6256 {O : Type} [CommRing O] (i j : ℕ) :
    ((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O) =
      (Nat.factorial (i + j) : O) := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n : O)) (Nat.add_choose_mul_factorial_mul_factorial i j)
  push_cast at h
  exact h

noncomputable def trunc {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (T : ℕ) (b : A) : Polynomial O :=
  ∑ j ∈ range T, Polynomial.C (α ((⇑D)^[j] b) * Ring.inverse (Nat.factorial j : O)) *
    Polynomial.X ^ j

theorem coeff_lt_lem {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (T : ℕ) (b : A) (n : ℕ) :
    (trunc D α T b).coeff n =
      if n < T then α ((⇑D)^[n] b) * Ring.inverse (Nat.factorial n : O) else 0 := by
  rw [trunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [mem_range]

theorem ideal_eq_of_poly_lem {O : Type} [CommRing O] (t : O) (T : ℕ) {p q : Polynomial O}
    (h : Polynomial.X ^ T ∣ p - q) :
    Ideal.Quotient.mk (Ideal.span {t ^ T}) (p.eval t) =
      Ideal.Quotient.mk (Ideal.span {t ^ T}) (q.eval t) := by
  rw [Ideal.Quotient.eq, ← Polynomial.eval_sub, Ideal.mem_span_singleton]
  simpa using Polynomial.eval_dvd (x := t) h

theorem combinatorics_graph_prop_lem_282 {O : Type} [CommRing O] {T j : ℕ} (hT : IsUnit (Nat.factorial T : O))
    (hj : j ≤ T) : IsUnit (Nat.factorial j : O) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hj)) hT

theorem combinatorics_graph_eq_lem_1804 {O : Type} [CommRing O] (i j : ℕ) (tensor_liouville_eq_lem_620 : IsUnit (Nat.factorial i : O))
    (complex_analytic_eq_of_nat_deg_lem : IsUnit (Nat.factorial j : O)) (core_arithmetic_le_lem_1128 : IsUnit (Nat.factorial (i + j) : O)) :
    ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O) =
      Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) := by
  have h := combinatorics_graph_eq_lem_6256 (O := O) i j
  calc ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O)
      = ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O) *
          (Ring.inverse (Nat.factorial i : O) * (Nat.factorial i : O)) *
          (Ring.inverse (Nat.factorial j : O) * (Nat.factorial j : O)) := by
        rw [Ring.inverse_mul_cancel _ tensor_liouville_eq_lem_620, Ring.inverse_mul_cancel _ complex_analytic_eq_of_nat_deg_lem]; ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) *
          (((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O)) *
          Ring.inverse (Nat.factorial (i + j) : O) := by ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) *
          ((Nat.factorial (i + j) : O) * Ring.inverse (Nat.factorial (i + j) : O)) := by
        rw [h]; ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) := by
        rw [Ring.mul_inverse_cancel _ core_arithmetic_le_lem_1128, mul_one]

noncomputable def abelianHeightsDef_370 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) : A →+* PowerSeries L where
  toFun := wittSubspaceDef_46 D α
  map_one' := by
    ext n
    rcases n with _ | n
    · simp [wittSubspaceDef_46]
    · simp [wittSubspaceDef_46, combinatorics_graph_eq_zero_lem_518]
  map_mul' := by
    intro a b
    ext n
    simp only [wittSubspaceDef_46, coeff_mul, coeff_mk]
    rw [sum_mem_lem_2194, map_sum, smul_sum]
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    obtain ⟨i, j⟩ := mvpolyPolyAbsDef_78
    have hn : i + j = n := mem_antidiagonal.1 hij
    subst hn
    rw [map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]
    congr 1
    have h := combinatorics_graph_eq_lem_6256 (O := ℚ) i j
    have hi : (Nat.factorial i : ℚ) ≠ 0 := by positivity
    have hj : (Nat.factorial j : ℚ) ≠ 0 := by positivity
    have hc : ((i + j).choose i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
    rw [← h]
    field_simp
  map_zero' := by
    ext n
    simp [wittSubspaceDef_46]
  map_add' := by
    intro a b
    ext n
    simp [wittSubspaceDef_46, smul_add]

end AbelianHeightsNs446.G.AbelianHeightsNs202

namespace AbelianHeightsNs446.G

open Finset PowerSeries AbelianHeightsNs446.G.AbelianHeightsNs202

theorem deriv_coeff_eq_lem_54 : DerivStruct14 := by
  intro A L _ _ _ D α
  refine ⟨⟨abelianHeightsDef_370 D α, fun b => rfl⟩, ?_⟩
  intro b
  ext n
  rw [coeff_derivative]
  simp only [wittSubspaceDef_46, coeff_mk]
  rw [← Function.iterate_succ_apply]
  have e : ((n : L) + 1) = ((n + 1 : ℕ) : L) := by push_cast; ring
  rw [e, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem coeff_eq_lem_696 : CoeffStruct16 := by
  intro A _ _ D b
  ext j
  simp only [wittSubspaceDef_46, coeff_mk, RingHom.id_apply]
  rw [map_rat_smul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem deriv_eq_lem_650 : DerivStruct16 := by
  intro Y L _ _ _ D S hS Φ hΦ
  have core_arithmetic_eq_lem_7230 : ∀ b, derivative (Φ b) = Φ (D b) := by
    intro b
    have hb : b ∈ Subring.closure S := hS ▸ Subring.mem_top b
    induction hb using Subring.closure_induction with
    | mem x hx => exact hΦ x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | neg x _ hx => simp only [map_neg, hx]
    | mul x y _ _ hx hy => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hx, hy]
  have key : ∀ n b, coeff n (Φ b) =
      ((Nat.factorial n : ℚ))⁻¹ • constantCoeff (Φ ((⇑D)^[n] b)) := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      have h1 := coeff_derivative (Φ b) n
      rw [core_arithmetic_eq_lem_7230, ih, ← Function.iterate_succ_apply] at h1
      have e : coeff (n + 1) (Φ b) =
          ((n + 1 : ℚ))⁻¹ • (coeff (n + 1) (Φ b) * ((n : L) + 1)) := by
        rw [show ((n : L) + 1) = algebraMap ℚ L (n + 1) by simp, mul_comm, ← Algebra.smul_def,
          smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [e, ← h1, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
  intro b
  ext n
  rw [key]
  simp only [wittSubspaceDef_46, coeff_mk, RingHom.comp_apply]

end AbelianHeightsNs446.G

namespace AbelianHeightsNs446.G.AbelianHeightsNs202

open Finset PowerSeries

noncomputable def idealDef_280 {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (t : O) (T : ℕ) (hT : IsUnit (Nat.factorial T : O)) :
    A →+* O ⧸ Ideal.span {t ^ T} where
  toFun b := Ideal.Quotient.mk _ ((trunc D α T b).eval t)
  map_one' := by
    show Ideal.Quotient.mk _ ((trunc D α T 1).eval t) = 1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t ^ T})), ← Polynomial.eval_one (x := t)]
    apply ideal_eq_of_poly_lem
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_lt_lem, if_pos hd, Polynomial.coeff_one]
    rcases d with _ | d
    · simp
    · simp [combinatorics_graph_eq_zero_lem_518]
  map_mul' := by
    intro a b
    show Ideal.Quotient.mk _ ((trunc D α T (a * b)).eval t) =
      Ideal.Quotient.mk _ ((trunc D α T a).eval t) * Ideal.Quotient.mk _ ((trunc D α T b).eval t)
    rw [← map_mul, ← Polynomial.eval_mul]
    apply ideal_eq_of_poly_lem
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_lt_lem, if_pos hd, Polynomial.coeff_mul, sub_eq_zero,
      sum_mem_lem_2194, map_sum, sum_mul]
    refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    obtain ⟨i, j⟩ := mvpolyPolyAbsDef_78
    have hn : i + j = d := mem_antidiagonal.1 hij
    subst hn
    have hi : i < T := by omega
    have hj : j < T := by omega
    rw [coeff_lt_lem, coeff_lt_lem, if_pos hi, if_pos hj, map_nsmul, map_mul, nsmul_eq_mul]
    have e := combinatorics_graph_eq_lem_1804 (O := O) i j (combinatorics_graph_prop_lem_282 hT hi.le) (combinatorics_graph_prop_lem_282 hT hj.le)
      (combinatorics_graph_prop_lem_282 hT hd.le)
    calc ((i + j).choose i : O) * (α ((⇑D)^[i] a) * α ((⇑D)^[j] b)) *
          Ring.inverse (Nat.factorial (i + j) : O)
        = α ((⇑D)^[i] a) * α ((⇑D)^[j] b) *
          (((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O)) := by ring
      _ = _ := by rw [e]; ring
  map_zero' := by
    show Ideal.Quotient.mk _ ((trunc D α T 0).eval t) = 0
    simp [trunc]
  map_add' := by
    intro a b
    show Ideal.Quotient.mk _ ((trunc D α T (a + b)).eval t) =
      Ideal.Quotient.mk _ ((trunc D α T a).eval t) + Ideal.Quotient.mk _ ((trunc D α T b).eval t)
    rw [← map_add, ← Polynomial.eval_add]
    congr 2
    simp only [trunc, combinatorics_graph_eq_lem_2448, map_add, add_mul, sum_add_distrib]

end AbelianHeightsNs446.G.AbelianHeightsNs202

namespace AbelianHeightsNs446.G

open AbelianHeightsNs446.G.AbelianHeightsNs202 in
theorem poly_ideal_eq_lem_2 : IdealSumStruct := by
  intro A O _ _ D α t T hT
  refine ⟨idealDef_280 D α t T hT, fun b => ?_⟩
  show Ideal.Quotient.mk _ ((trunc D α T b).eval t) = _
  congr 1
  rw [trunc, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end AbelianHeightsNs446.G
