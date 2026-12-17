module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2500
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {K K₀ ι : Type} [Field K] [Field K₀]

section Values
variable (z : aux_sym_5167.V.AuxStruct13 K K₀) {x y : K}

private lemma aux_sym_6400 (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  unfold aux_sym_5167.V.AuxStruct13.val
  rw [dif_pos hx]

private lemma aux_lem_530 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_lem_585 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_eq_lem_77 (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [aux_sym_6400 z (neg_mem hx), aux_sym_6400 z hx]
  exact map_neg z.φ ⟨x, hx⟩

private lemma aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

private lemma aux_eq_lem_60 (n : ℤ) : z.val (n : K) = n := by
  rw [aux_sym_6400 z (intCast_mem z.A n),
    show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from Subtype.ext (by simp)]
  exact map_intCast z.φ n

private lemma aux_sym_63 (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (aux_sym_6589 : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact aux_sym_6589 (aux_sym_290 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← aux_lem_585 z hx hi, mul_inv_cancel₀ hx0, aux_lem_319 z]

end Values

section Compatible
variable [CharZero K] [CharZero K₀]

private def AuxNs178 (z : aux_sym_5167.V.AuxStruct13 K K₀) (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀) (x : K) : Prop :=
  x ∈ z.A ∧ D x ∈ z.A ∧ z.val (D x) = D₀ (z.val x)

variable {z : aux_sym_5167.V.AuxStruct13 K K₀} {D : Derivation ℚ K K} {D₀ : Derivation ℚ K₀ K₀} {x y : K}

private lemma AuxNs178.add (hx : AuxNs178 z D D₀ x) (hy : AuxNs178 z D D₀ y) :
    AuxNs178 z D D₀ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, ?_, ?_⟩
  · rw [map_add]
    exact add_mem hx.2.1 hy.2.1
  · rw [map_add, aux_lem_530 z hx.2.1 hy.2.1, aux_lem_530 z hx.1 hy.1, map_add, hx.2.2, hy.2.2]

private lemma AuxNs178.mul (hx : AuxNs178 z D D₀ x) (hy : AuxNs178 z D D₀ y) :
    AuxNs178 z D D₀ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, ?_, ?_⟩
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul, aux_lem_530 z (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1),
      aux_lem_585 z hx.1 hy.2.1, aux_lem_585 z hy.1 hx.2.1, aux_lem_585 z hx.1 hy.1, D₀.leibniz, smul_eq_mul, smul_eq_mul,
      hx.2.2, hy.2.2]

private lemma aux_lem_7935 (n : ℤ) : AuxNs178 z D D₀ (n : K) := by
  refine ⟨intCast_mem z.A n, ?_, ?_⟩
  · rw [D.map_intCast]
    exact zero_mem z.A
  · rw [D.map_intCast, aux_sym_290 z, aux_eq_lem_60 z, D₀.map_intCast]

private lemma AuxNs178.aux_decl_130 (hx : AuxNs178 z D D₀ x) (hi : x⁻¹ ∈ z.A) (aux_sym_6589 : z.val x ≠ 0) :
    AuxNs178 z D D₀ x⁻¹ := by
  have hD : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by rw [D.leibniz_inv, smul_eq_mul, sq, neg_mul]
  have hm : x⁻¹ * x⁻¹ * D x ∈ z.A := mul_mem (mul_mem hi hi) hx.2.1
  refine ⟨hi, ?_, ?_⟩
  · rw [hD]
    exact neg_mem hm
  · rw [hD, aux_eq_lem_77 z hm, aux_lem_585 z (mul_mem hi hi) hx.2.1, aux_lem_585 z hi hi, aux_sym_63 z hx.1 hi aux_sym_6589, hx.2.2,
      D₀.leibniz_inv, smul_eq_mul, sq, neg_mul]

private lemma aeval_of_mvpoly_lem_5 (W : ι → K) (hW : ∀ i, AuxNs178 z D D₀ (W i)) (p : MvPolynomial ι ℤ) :
    AuxNs178 z D D₀ (aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact aux_lem_7935 c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hW i)

end Compatible

section h_step_1466
variable (W : ι → K) (w : ι → K₀) (h : AuxNs3351 W w)

include h in
private lemma aeval_ne_zero_lem_27 {q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) : aeval W q ≠ 0 :=
  fun h0 => hq (h q h0)

include h in
private lemma aeval_eq_of_mvpoly_lem_26 {p q p' q' : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0)
    (hq' : aeval w q' ≠ 0) (he : aeval W p / aeval W q = aeval W p' / aeval W q') :
    aeval w p / aeval w q = aeval w p' / aeval w q' := by
  rw [div_eq_div_iff (aeval_ne_zero_lem_27 W w h hq) (aeval_ne_zero_lem_27 W w h hq')] at he
  rw [div_eq_div_iff hq hq']
  have h0 : aeval W (p * q' - p' * q) = 0 := by rw [map_sub, map_mul, map_mul, he, sub_self]
  have h1 := h _ h0
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at h1

private def mvpolySubringAevalDef : Subring K where
  carrier := {x | ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [div_add_div _ _ (aeval_ne_zero_lem_27 W w h hq) (aeval_ne_zero_lem_27 W w h hq'), map_add, map_mul, map_mul,
        map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
private def mvpolyAevalDef_32 (x : K) : K₀ :=
  if hx : ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q then
    aeval w hx.choose / aeval w hx.choose_spec.choose else 0

include h in
private lemma aeval_eq_of_mvpoly_lem_215 {p q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) :
    mvpolyAevalDef_32 W w (aeval W p / aeval W q) = aeval w p / aeval w q := by
  have hx : ∃ p' q' : MvPolynomial ι ℤ, aeval w q' ≠ 0 ∧ aeval W p / aeval W q = aeval W p' / aeval W q' :=
    ⟨p, q, hq, rfl⟩
  rw [mvpolyAevalDef_32, dif_pos hx]
  exact aeval_eq_of_mvpoly_lem_26 W w h hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2.symm

private lemma aeval_mem_of_mvpoly_lem_7 (p : MvPolynomial ι ℤ) : aeval W p ∈ mvpolySubringAevalDef W w h :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

private def ringHomAevalDef : mvpolySubringAevalDef W w h →+* K₀ where
  toFun x := mvpolyAevalDef_32 W w x
  map_one' := by
    have := aeval_eq_of_mvpoly_lem_215 W w h (p := 1) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_zero' := by
    have := aeval_eq_of_mvpoly_lem_215 W w h (p := 0) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show mvpolyAevalDef_32 W w (aeval W p / aeval W q * (aeval W p' / aeval W q')) =
      mvpolyAevalDef_32 W w (aeval W p / aeval W q) * mvpolyAevalDef_32 W w (aeval W p' / aeval W q')
    rw [div_mul_div_comm, ← map_mul (aeval W) p p', ← map_mul (aeval W) q q', aeval_eq_of_mvpoly_lem_215 W w h hm,
      aeval_eq_of_mvpoly_lem_215 W w h hq, aeval_eq_of_mvpoly_lem_215 W w h hq', map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show mvpolyAevalDef_32 W w (aeval W p / aeval W q + aeval W p' / aeval W q') =
      mvpolyAevalDef_32 W w (aeval W p / aeval W q) + mvpolyAevalDef_32 W w (aeval W p' / aeval W q')
    rw [div_add_div _ _ (aeval_ne_zero_lem_27 W w h hq) (aeval_ne_zero_lem_27 W w h hq'), ← map_mul (aeval W) p q',
      ← map_mul (aeval W) q p', ← map_add (aeval W) (p * q') (q * p'), ← map_mul (aeval W) q q',
      aeval_eq_of_mvpoly_lem_215 W w h hm, aeval_eq_of_mvpoly_lem_215 W w h hq, aeval_eq_of_mvpoly_lem_215 W w h hq',
      div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

private def auxDef_8192 : aux_sym_5167.V.AuxStruct13 K K₀ := ⟨mvpolySubringAevalDef W w h, ringHomAevalDef W w h⟩

private lemma aux_eq_lem_9744 {x : K} (hx : x ∈ mvpolySubringAevalDef W w h) :
    (auxDef_8192 W w h).val x = mvpolyAevalDef_32 W w x :=
  aux_sym_6400 (auxDef_8192 W w h) (x := x) hx

private lemma aeval_eq_of_mvpoly_lem_238 (p : MvPolynomial ι ℤ) :
    (auxDef_8192 W w h).val (aeval W p) = aeval w p := by
  rw [aux_eq_lem_9744 W w h (aeval_mem_of_mvpoly_lem_7 W w h p)]
  simpa using aeval_eq_of_mvpoly_lem_215 W w h (p := p) (q := 1) (by rw [map_one]; exact one_ne_zero)

end h_step_1466

theorem aux_lem_593 {K K₀ ι : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [Fintype ι] (W : ι → K)
    (w : ι → K₀) (h : AuxNs3351 W w) :
    ∃ z : aux_sym_5167.V.AuxStruct13 K K₀,
      (∀ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 →
        aeval W p / aeval W q ∈ z.A ∧ z.val (aeval W p / aeval W q) = aeval w p / aeval w q) ∧
      ∀ (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀), (∀ i, D (W i) ∈ z.A ∧ z.val (D (W i)) = D₀ (w i)) →
        ∀ a ∈ z.A, D a ∈ z.A ∧ z.val (D a) = D₀ (z.val a) := by
  refine ⟨auxDef_8192 W w h, fun p q hq => ⟨⟨p, q, hq, rfl⟩, ?_⟩, fun D D₀ hD a ha => ?_⟩
  · rw [aux_eq_lem_9744 W w h ⟨p, q, hq, rfl⟩]
    exact aeval_eq_of_mvpoly_lem_215 W w h hq
  · have h_step_34015 : ∀ i, W i ∈ (auxDef_8192 W w h).A ∧ (auxDef_8192 W w h).val (W i) = w i := by
      intro i
      have h1 := aeval_mem_of_mvpoly_lem_7 W w h (X i)
      have h2 := aeval_eq_of_mvpoly_lem_238 W w h (X i)
      simp only [aeval_X] at h1 h2
      exact ⟨h1, h2⟩
    have hW : ∀ i, AuxNs178 (auxDef_8192 W w h) D D₀ (W i) := fun i =>
      ⟨(h_step_34015 i).1, (hD i).1, by rw [(hD i).2, (h_step_34015 i).2]⟩
    obtain ⟨p, q, hq, rfl⟩ := ha
    have hi : (aeval W q)⁻¹ ∈ (auxDef_8192 W w h).A := ⟨1, q, hq, by rw [map_one, one_div]⟩
    have aux_sym_6589 : (auxDef_8192 W w h).val (aeval W q) ≠ 0 := by
      rw [aeval_eq_of_mvpoly_lem_238 W w h q]
      exact hq
    have hc := (aeval_of_mvpoly_lem_5 W hW p).mul ((aeval_of_mvpoly_lem_5 W hW q).aux_decl_130 hi aux_sym_6589)
    rw [← div_eq_mul_inv] at hc
    exact hc.2

end AuxNs3019.AuxNs3294.AuxNs2500

