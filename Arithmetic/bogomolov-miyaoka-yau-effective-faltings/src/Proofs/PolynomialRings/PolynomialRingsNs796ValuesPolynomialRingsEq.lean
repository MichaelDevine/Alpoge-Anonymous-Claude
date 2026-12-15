module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs796
open MvPolynomial Arithmetic2.V.EffectiveForm

variable {K K₀ ι : Type} [Field K] [Field K₀]

section Values
variable (z : Arithmetic2.V.CoreArithmeticNs62 K K₀) {x y : K}

private lemma polynomial_rings_eq_lem_4206 (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  unfold Arithmetic2.V.CoreArithmeticNs62.val
  rw [dif_pos hx]

private lemma artin_galois_mem_lem_22 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma artin_galois_mem_lem_24 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma artin_galois_mem_lem_6 (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [polynomial_rings_eq_lem_4206 z (neg_mem hx), polynomial_rings_eq_lem_4206 z hx]
  exact map_neg z.φ ⟨x, hx⟩

private lemma artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem z.A)]
  exact map_one z.φ

private lemma artin_galois_eq_lem_28 (n : ℤ) : z.val (n : K) = n := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem z.A n),
    show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from Subtype.ext (by simp)]
  exact map_intCast z.φ n

private lemma abs_ne_zero_lem (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (core_arithmetic_eq_lem_15176 : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_lem_15176 (artin_galois_eq_zero_lem_6 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← artin_galois_mem_lem_24 z hx hi, mul_inv_cancel₀ hx0, tensor_liouville_eq_zero_lem_2 z]

end Values

section Compatible
variable [CharZero K] [CharZero K₀]

private def PolynomialRingsValuesNs (z : Arithmetic2.V.CoreArithmeticNs62 K K₀) (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀) (x : K) : Prop :=
  x ∈ z.A ∧ D x ∈ z.A ∧ z.val (D x) = D₀ (z.val x)

variable {z : Arithmetic2.V.CoreArithmeticNs62 K K₀} {D : Derivation ℚ K K} {D₀ : Derivation ℚ K₀ K₀} {x y : K}

private lemma PolynomialRingsValuesNs.add (hx : PolynomialRingsValuesNs z D D₀ x) (hy : PolynomialRingsValuesNs z D D₀ y) :
    PolynomialRingsValuesNs z D D₀ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, ?_, ?_⟩
  · rw [map_add]
    exact add_mem hx.2.1 hy.2.1
  · rw [map_add, artin_galois_mem_lem_22 z hx.2.1 hy.2.1, artin_galois_mem_lem_22 z hx.1 hy.1, map_add, hx.2.2, hy.2.2]

private lemma PolynomialRingsValuesNs.mul (hx : PolynomialRingsValuesNs z D D₀ x) (hy : PolynomialRingsValuesNs z D D₀ y) :
    PolynomialRingsValuesNs z D D₀ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, ?_, ?_⟩
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul, artin_galois_mem_lem_22 z (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1),
      artin_galois_mem_lem_24 z hx.1 hy.2.1, artin_galois_mem_lem_24 z hy.1 hx.2.1, artin_galois_mem_lem_24 z hx.1 hy.1, D₀.leibniz, smul_eq_mul, smul_eq_mul,
      hx.2.2, hy.2.2]

private lemma polynomial_rings_ne_zero_lem_126 (n : ℤ) : PolynomialRingsValuesNs z D D₀ (n : K) := by
  refine ⟨intCast_mem z.A n, ?_, ?_⟩
  · rw [D.map_intCast]
    exact zero_mem z.A
  · rw [D.map_intCast, artin_galois_eq_zero_lem_6 z, artin_galois_eq_lem_28 z, D₀.map_intCast]

private lemma PolynomialRingsValuesNs.core_arithmetic_eq_lem_90 (hx : PolynomialRingsValuesNs z D D₀ x) (hi : x⁻¹ ∈ z.A) (core_arithmetic_eq_lem_15176 : z.val x ≠ 0) :
    PolynomialRingsValuesNs z D D₀ x⁻¹ := by
  have hD : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by rw [D.leibniz_inv, smul_eq_mul, sq, neg_mul]
  have hm : x⁻¹ * x⁻¹ * D x ∈ z.A := mul_mem (mul_mem hi hi) hx.2.1
  refine ⟨hi, ?_, ?_⟩
  · rw [hD]
    exact neg_mem hm
  · rw [hD, artin_galois_mem_lem_6 z hm, artin_galois_mem_lem_24 z (mul_mem hi hi) hx.2.1, artin_galois_mem_lem_24 z hi hi, abs_ne_zero_lem z hx.1 hi core_arithmetic_eq_lem_15176, hx.2.2,
      D₀.leibniz_inv, smul_eq_mul, sq, neg_mul]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_62 (W : ι → K) (hW : ∀ i, PolynomialRingsValuesNs z D D₀ (W i)) (p : MvPolynomial ι ℤ) :
    PolynomialRingsValuesNs z D D₀ (aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact polynomial_rings_ne_zero_lem_126 c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hW i)

end Compatible

section h_step_hyp_1688
variable (W : ι → K) (w : ι → K₀) (h : Specialises W w)

include h in
private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) : aeval W q ≠ 0 :=
  fun h0 => hq (h q h0)

include h in
private lemma polynomial_rings_eq_of_mvpoly_poly_lem_152 {p q p' q' : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0)
    (hq' : aeval w q' ≠ 0) (he : aeval W p / aeval W q = aeval W p' / aeval W q') :
    aeval w p / aeval w q = aeval w p' / aeval w q' := by
  rw [div_eq_div_iff (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 W w h hq) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 W w h hq')] at he
  rw [div_eq_div_iff hq hq']
  have h0 : aeval W (p * q' - p' * q) = 0 := by rw [map_sub, map_mul, map_mul, he, sub_self]
  have h1 := h _ h0
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at h1

private def polynomialRingsDef_404 : Subring K where
  carrier := {x | ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [div_add_div _ _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 W w h hq) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 W w h hq'), map_add, map_mul, map_mul,
        map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
private def IsMvpolyPolyExistsPred116 (x : K) : K₀ :=
  if hx : ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q then
    aeval w hx.choose / aeval w hx.choose_spec.choose else 0

include h in
private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1192 {p q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) :
    IsMvpolyPolyExistsPred116 W w (aeval W p / aeval W q) = aeval w p / aeval w q := by
  have hx : ∃ p' q' : MvPolynomial ι ℤ, aeval w q' ≠ 0 ∧ aeval W p / aeval W q = aeval W p' / aeval W q' :=
    ⟨p, q, hq, rfl⟩
  rw [IsMvpolyPolyExistsPred116, dif_pos hx]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_152 W w h hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2.symm

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_18 (p : MvPolynomial ι ℤ) : aeval W p ∈ polynomialRingsDef_404 W w h :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

private def polynomialRingsDef_66 : polynomialRingsDef_404 W w h →+* K₀ where
  toFun x := IsMvpolyPolyExistsPred116 W w x
  map_one' := by
    have := polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h (p := 1) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_zero' := by
    have := polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h (p := 0) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show IsMvpolyPolyExistsPred116 W w (aeval W p / aeval W q * (aeval W p' / aeval W q')) =
      IsMvpolyPolyExistsPred116 W w (aeval W p / aeval W q) * IsMvpolyPolyExistsPred116 W w (aeval W p' / aeval W q')
    rw [div_mul_div_comm, ← map_mul (aeval W) p p', ← map_mul (aeval W) q q', polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hm,
      polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hq, polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hq', map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show IsMvpolyPolyExistsPred116 W w (aeval W p / aeval W q + aeval W p' / aeval W q') =
      IsMvpolyPolyExistsPred116 W w (aeval W p / aeval W q) + IsMvpolyPolyExistsPred116 W w (aeval W p' / aeval W q')
    rw [div_add_div _ _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 W w h hq) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 W w h hq'), ← map_mul (aeval W) p q',
      ← map_mul (aeval W) q p', ← map_add (aeval W) (p * q') (q * p'), ← map_mul (aeval W) q q',
      polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hm, polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hq, polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hq',
      div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

private def polynomialRingsDef_740 : Arithmetic2.V.CoreArithmeticNs62 K K₀ := ⟨polynomialRingsDef_404 W w h, polynomialRingsDef_66 W w h⟩

private lemma polynomial_rings_eq_lem_4324 {x : K} (hx : x ∈ polynomialRingsDef_404 W w h) :
    (polynomialRingsDef_740 W w h).val x = IsMvpolyPolyExistsPred116 W w x :=
  polynomial_rings_eq_lem_4206 (polynomialRingsDef_740 W w h) (x := x) hx

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1332 (p : MvPolynomial ι ℤ) :
    (polynomialRingsDef_740 W w h).val (aeval W p) = aeval w p := by
  rw [polynomial_rings_eq_lem_4324 W w h (polynomial_rings_mem_of_mvpoly_poly_lem_18 W w h p)]
  simpa using polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h (p := p) (q := 1) (by rw [map_one]; exact one_ne_zero)

end h_step_hyp_1688

theorem mvpoly_poly_ne_zero_lem_8 {K K₀ ι : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [Fintype ι] (W : ι → K)
    (w : ι → K₀) (h : Specialises W w) :
    ∃ z : Arithmetic2.V.CoreArithmeticNs62 K K₀,
      (∀ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 →
        aeval W p / aeval W q ∈ z.A ∧ z.val (aeval W p / aeval W q) = aeval w p / aeval w q) ∧
      ∀ (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀), (∀ i, D (W i) ∈ z.A ∧ z.val (D (W i)) = D₀ (w i)) →
        ∀ a ∈ z.A, D a ∈ z.A ∧ z.val (D a) = D₀ (z.val a) := by
  refine ⟨polynomialRingsDef_740 W w h, fun p q hq => ⟨⟨p, q, hq, rfl⟩, ?_⟩, fun D D₀ hD a ha => ?_⟩
  · rw [polynomial_rings_eq_lem_4324 W w h ⟨p, q, hq, rfl⟩]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_1192 W w h hq
  · have h_integrable_hyp_114 : ∀ i, W i ∈ (polynomialRingsDef_740 W w h).A ∧ (polynomialRingsDef_740 W w h).val (W i) = w i := by
      intro i
      have h1 := polynomial_rings_mem_of_mvpoly_poly_lem_18 W w h (X i)
      have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_1332 W w h (X i)
      simp only [aeval_X] at h1 h2
      exact ⟨h1, h2⟩
    have hW : ∀ i, PolynomialRingsValuesNs (polynomialRingsDef_740 W w h) D D₀ (W i) := fun i =>
      ⟨(h_integrable_hyp_114 i).1, (hD i).1, by rw [(hD i).2, (h_integrable_hyp_114 i).2]⟩
    obtain ⟨p, q, hq, rfl⟩ := ha
    have hi : (aeval W q)⁻¹ ∈ (polynomialRingsDef_740 W w h).A := ⟨1, q, hq, by rw [map_one, one_div]⟩
    have core_arithmetic_eq_lem_15176 : (polynomialRingsDef_740 W w h).val (aeval W q) ≠ 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1332 W w h q]
      exact hq
    have hc := (polynomial_rings_prop_of_mvpoly_poly_lem_62 W hW p).mul ((polynomial_rings_prop_of_mvpoly_poly_lem_62 W hW q).core_arithmetic_eq_lem_90 hi core_arithmetic_eq_lem_15176)
    rw [← div_eq_mul_inv] at hc
    exact hc.2

end Corollaries.LogCotangent.PolynomialRingsNs796

