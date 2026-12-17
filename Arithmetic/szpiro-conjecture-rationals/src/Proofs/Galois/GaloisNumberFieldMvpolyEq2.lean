module
public import Proofs.General.AuxLemmas67
public import Proofs.NumberField.NumberFieldValuationIdealEq5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.AuxNs6858
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.Loc

section Eval
variable {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)

theorem alg_hom_eq_lem_177 : (algebraMap ℚ L).comp (aux_sym_3563 c t) = aux_sym_3563 c (fun l => (t l : L)) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [aux_sym_3563]) (fun i => ?_)
  cases i <;> simp [aux_sym_3563]

theorem eq_of_mvpoly_lem_251 (p : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_3563 c (fun l => (t l : L)) p = ((aux_sym_3563 c t p : ℚ) : L) := by
  rw [← alg_hom_eq_lem_177 c t, RingHom.comp_apply, eq_ratCast]

theorem alg_hom_eq_of_mvpoly_lem_14 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) :
    (p.map (aux_sym_3563 c t)).map (algebraMap ℚ L) = p.map (aux_sym_3563 c (fun l => (t l : L))) := by
  rw [Polynomial.map_map, alg_hom_eq_lem_177]

theorem alg_hom_eval_eq_of_mvpoly_lem_6 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    (p.map (aux_sym_3563 c t)).eval₂ (algebraMap ℚ L) y = aux_sym_7206 c (fun l => (t l : L)) y p := by
  rw [eval₂_map, alg_hom_eq_lem_177]; rfl

theorem aeval_eq_of_mvpoly_lem_217 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    aeval y (p.map (aux_sym_3563 c t)) = aux_sym_7206 c (fun l => (t l : L)) y p := by
  rw [aeval_def, alg_hom_eval_eq_of_mvpoly_lem_6]
end Eval

section Roots
variable {L : Type} [Field L] [DecidableEq L]

theorem prod_eq_of_poly_lem {p : L[X]} (hm : p.Monic) (hs : p.Splits) (hn : p.roots.Nodup) :
    p = ∏ a : p.roots.toFinset, (X - C (a : L)) := by
  have e : (∏ a : p.roots.toFinset, (X - C (a : L))) = ∏ a ∈ p.roots.toFinset, (X - C a) :=
    Finset.prod_coe_sort p.roots.toFinset (fun a : L => (X - C a : L[X]))
  rw [e, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hn]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (splits_iff_card_roots.1 hs)).symm

theorem of_poly_eval_lem_8 {p : L[X]} (hp : p ≠ 0) (h : ∀ a, p.IsRoot a → (derivative p).eval a ≠ 0) :
    p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra hlt
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).1 (not_le.1 hlt)
  exact h a h1 h2

theorem poly_card_le_lem_5 (p : L[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)
end Roots

section Val
variable {L : Type} [Field L] [NumberField L]

theorem aux_le_lem_4310 (w : aux_sym_7730 L) {x : L} (hx : IsIntegral ℤ x) : w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem aux_lem_4313 {K V : ℕ} (h : K ∣ V) {x : L} (hx : IsIntegral ℤ ((K : L) * x)) :
    IsIntegral ℤ ((V : L) * x) := by
  obtain ⟨m, rfl⟩ := h
  have := (isIntegral_natCast m : IsIntegral ℤ (m : L)).mul hx
  rw [Nat.cast_mul]
  convert this using 1
  ring

theorem aux_lem_15099 {K N U : ℕ} (hU : 0 < U) {b d : L} (hd : d ≠ 0) (hb : IsIntegral ℤ ((K : L) * b))
    (hN : IsIntegral ℤ ((N : L) / ((U : L) * d))) : IsIntegral ℤ (((K * N : ℕ) : L) * (b / d)) := by
  have hU' : (U : L) ≠ 0 := Nat.cast_ne_zero.2 hU.ne'
  have := ((isIntegral_natCast U : IsIntegral ℤ (U : L)).mul hb).mul hN
  convert this using 1
  push_cast
  field_simp

theorem aux_le_lem_2385 {w : aux_sym_7730 L} {q N V : ℕ} (hw : Over w q) (hN : 0 < N) (hV : 0 < V) (h_step_44478 : N ∣ V)
    {x : L} (hx : x ≠ 0) (h_step_21100 : IsIntegral ℤ ((N : L) / x)) :
    w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L x := by
  have hle : padicValNat q N ≤ padicValNat q V := by
    rw [← Nat.factorization_def N hw.1, ← Nat.factorization_def V hw.1]
    exact (Nat.factorization_le_iff_dvd hN.ne' hV.ne').2 h_step_44478 q
  have aux_sym_1386 : w.valuation L (q : L) ≤ 1 := aux_le_lem_4310 w (isIntegral_natCast q : IsIntegral ℤ (q : L))
  calc w.valuation L ((q : L) ^ padicValNat q V) = w.valuation L (q : L) ^ padicValNat q V := map_pow _ _ _
    _ ≤ w.valuation L (q : L) ^ padicValNat q N := pow_le_pow_right_of_le_one' aux_sym_1386 hle
    _ = w.valuation L (N : L) := (aux_eq_lem_11140 hw hN.ne').symm
    _ = w.valuation L x * w.valuation L ((N : L) / x) := by rw [← map_mul, mul_div_cancel₀ _ hx]
    _ ≤ w.valuation L x := mul_le_of_le_one_right' (aux_le_lem_4310 w h_step_21100)

theorem aux_le_lem_7965 {w : aux_sym_7730 L} {u : L} (hu : IsIntegral ℤ u) (y : L) :
    w.valuation L (u * y) ≤ w.valuation L y := by
  rw [map_mul]; exact mul_le_of_le_one_left' (aux_le_lem_4310 w hu)
end Val

section House
variable {L : Type} [Field L] [NumberField L]

theorem norm_le_lem_44 (x : L) (φ : L →+* ℂ) : ‖φ x‖ ≤ house x := norm_le_pi_norm (canonicalEmbedding L x) φ

theorem aux_le_lem_1985 {x : L} {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem norm_eq_of_ring_hom_complex_lem_5 (V : ℕ) (x : L) (φ : L →+* ℂ) : ‖φ ((V : L) * x)‖ = V * ‖φ x‖ := by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]

theorem norm_le_of_ring_hom_complex_lem_5 {V : ℕ} (hV : 0 < V) {x : L} {B : ℝ} (h : house ((V : L) * x) ≤ B)
    (φ : L →+* ℂ) : ‖φ x‖ ≤ B := by
  have h1 : ‖φ ((V : L) * x)‖ ≤ B := (norm_le_lem_44 _ φ).trans h
  rw [norm_eq_of_ring_hom_complex_lem_5] at h1
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  nlinarith [norm_nonneg (φ x)]

theorem norm_exp_le_of_ring_hom_lem_2 {V : ℕ} {a b : ℝ} (aux_sym_9141 : (V : ℝ) ≤ Real.exp a) {y : L} (φ : L →+* ℂ)
    (h : Real.exp (-b) ≤ ‖φ ((V : L) * y)‖) : Real.exp (-(b + a)) ≤ ‖φ y‖ := by
  rw [norm_eq_of_ring_hom_complex_lem_5] at h
  have h2 : Real.exp (-b) ≤ Real.exp a * ‖φ y‖ := h.trans (mul_le_mul_of_nonneg_right aux_sym_9141 (norm_nonneg _))
  rw [neg_add, Real.exp_add]
  calc Real.exp (-b) * Real.exp (-a) ≤ Real.exp a * ‖φ y‖ * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ‖φ y‖ := by rw [mul_comm (Real.exp a), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
end House

section Real

theorem exp_le_lem_234 {V : ℕ} (hV : 0 < V) {a : ℝ} (h : Real.log V ≤ a) : (V : ℝ) ≤ Real.exp a := by
  rw [← Real.exp_log (Nat.cast_pos.2 hV)]; exact Real.exp_le_exp.2 h

theorem exp_le_lem_211 {u v a b : ℝ} (hu : u ≤ Real.exp a) (aux_sym_6589 : Real.exp (-b) ≤ v) : u / v ≤ Real.exp (a + b) := by
  have aux_sym_10642 : 0 < v := (Real.exp_pos _).trans_le aux_sym_6589
  calc u / v ≤ Real.exp a / v := div_le_div_of_nonneg_right hu aux_sym_10642.le
    _ ≤ Real.exp a / Real.exp (-b) := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) aux_sym_6589
    _ = Real.exp (a + b) := by rw [← Real.exp_sub, sub_neg_eq_add]

theorem exp_le_lem_230 {u v a b : ℝ} (hu : Real.exp (-a) ≤ u) (aux_sym_10642 : 0 < v) (aux_sym_6589 : v ≤ Real.exp b) :
    Real.exp (-(a + b)) ≤ u / v := by
  calc Real.exp (-(a + b)) = Real.exp (-a) / Real.exp b := by rw [neg_add, Real.exp_add, Real.exp_neg b, div_eq_mul_inv]
    _ ≤ Real.exp (-a) / v := div_le_div_of_nonneg_left (Real.exp_pos _).le aux_sym_10642 aux_sym_6589
    _ ≤ u / v := div_le_div_of_nonneg_right hu aux_sym_10642.le

theorem log_le_lem_246 {a b : ℕ} {x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : Real.log a ≤ x) (h2 : Real.log b ≤ y) :
    Real.log ((a * b : ℕ) : ℝ) ≤ x + y := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 hb.ne')]; linarith

theorem log_sum_le_of_finset_lem_27 {ι : Type} (s : Finset ι) {f : ι → ℕ} {b : ι → ℝ} (hf : ∀ i, 0 < f i)
    (h : ∀ i, Real.log (f i) ≤ b i) : Real.log ((∏ i ∈ s, f i : ℕ) : ℝ) ≤ ∑ i ∈ s, b i := by
  rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.2 (hf i).ne')]
  exact Finset.sum_le_sum fun i _ => h i
end Real

end aux_sym_5167.aux_sym_10678.Loc.AuxNs6858

namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core AuxNs6858

theorem aux_lem_9643 : auxDef_508 := by
  intro h_step_35080 hNB h_step_690 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k g
  classical
  obtain ⟨aux_sym_4936, hX⟩ := h_step_35080 γ (σ ⊕ ν) 𝒜.W X k 𝒜.monic.1
  obtain ⟨aux_sym_1682, hD⟩ := h_step_35080 γ (σ ⊕ ν) 𝒜.W (C 𝒜.D) k 𝒜.monic.1
  obtain ⟨eB, hB⟩ := h_step_35080 γ (σ ⊕ ν) 𝒜.W (𝒜.be g) k 𝒜.monic.1
  choose aux_sym_7699 hY using fun j => h_step_35080 γ (σ ⊕ ν) 𝒜.W (𝒜.y g j) k 𝒜.monic.1
  choose aux_sym_3783 hR using fun i => h_step_35080 γ (σ ⊕ ν) (𝒜.aux_sym_7331 g i) X k (𝒜.monic.2 g i)
  choose eZ aux_sym_5944 using fun i => h_step_35080 γ (σ ⊕ ν) (𝒜.aux_sym_7331 g i) (𝒜.aux_sym_5578 g i) k (𝒜.monic.2 g i)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = aux_sym_4936 + aux_sym_1682 + eB + ∑ j, aux_sym_7699 j + ∑ i, aux_sym_3783 i + ∑ i, eZ i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) := ⟨_, rfl⟩
  refine ⟨e, ?_⟩
  intro J c t L _ _ _ ϑ aux_sym_2202
  obtain ⟨aux_sym_5952, hc, ht⟩ := aux_sym_2202.size
  obtain ⟨h_step_25758, hWs, h_step_19332, aux_sym_4395⟩ := aux_sym_2202.field
  obtain ⟨h_step_752, hD0, hsep⟩ := aux_sym_2202.aux_sym_8590
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact h_step_25758
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, h_step_55708, h_step_26878, h_step_39105⟩ := hX J c t aux_sym_5952 hc ht
  obtain ⟨aux_sym_5726, h_step_17563, h_step_40931, h_step_23407⟩ := hD J c t aux_sym_5952 hc ht
  obtain ⟨aux_sym_2010, h_step_3115, h_step_30934, h_step_12375⟩ := hB J c t aux_sym_5952 hc ht
  choose h_step_27968 h_step_28852 h_step_34650 h_step_5869 using fun j => hY j J c t aux_sym_5952 hc ht
  choose h_step_28409 h_step_49858 h_step_37275 h_step_41774 using fun i => hR i J c t aux_sym_5952 hc ht
  choose h_step_33237 h_step_24805 h_step_37962 h_step_38188 using fun i => aux_sym_5944 i J c t aux_sym_5952 hc ht
  have h_step_40507 : aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L) 𝒜.D = ((aux_sym_3563 c t 𝒜.D : ℚ) : L) := eq_of_mvpoly_lem_251 c t 𝒜.D
  have h_step_2204 : ((aux_sym_3563 c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (aux_sym_4936 * J) := by
    intro y hy
    have h := h_step_39105 L y hy
    rwa [show aux_sym_7206 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y (𝒜.aux_sym_7331 g i) = 0 →
      IsIntegral ℤ ((h_step_28409 i : L) * y) ∧ house ((h_step_28409 i : L) * y) ≤ Real.exp (aux_sym_3783 i * J) := by
    intro i y hy
    have h := h_step_41774 i L y hy
    rwa [show aux_sym_7206 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have aux_sym_10537 : IsIntegral ℤ ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ∧
      house ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ≤ Real.exp (aux_sym_1682 * J) := by
    have h := h_step_23407 L ϑ aux_sym_4395
    rwa [show aux_sym_7206 c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((aux_sym_3563 c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (eq_of_mvpoly_lem_251 c t 𝒜.D)] at h
  obtain ⟨aux_sym_1448, h_step_42658⟩ : ∃ P : L[X], P = 𝒜.W.map (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_5904, h_step_31127⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.aux_sym_7331 g i).map (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L)) := ⟨_, rfl⟩
  have h_step_21689 : aux_sym_1448.Monic := by rw [h_step_42658]; exact 𝒜.monic.1.map _
  have h_step_6084 : ∀ i, (aux_sym_5904 i).Monic := fun i => by rw [h_step_31127]; exact (𝒜.monic.2 g i).map _
  have h_step_31448 : aux_sym_1448.Splits := by rw [h_step_42658]; exact hWs
  have h_step_32433 : ∀ i, (aux_sym_5904 i).Splits := fun i => by rw [h_step_31127]; exact h_step_19332 g i
  have h_step_30857 : ∀ y, y ∈ aux_sym_1448.roots ↔ aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots h_step_21689.ne_zero, IsRoot.def, h_step_42658, eval_map]; rfl
  have h_step_13723 : ∀ i y, y ∈ (aux_sym_5904 i).roots ↔ aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y (𝒜.aux_sym_7331 g i) = 0 := by
    intro i y; rw [mem_roots (h_step_6084 i).ne_zero, IsRoot.def, h_step_31127, eval_map]; rfl
  have h_step_17298 : IsUnit (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L) 𝒜.D) := by rw [h_step_40507]; exact isUnit_iff_ne_zero.2 h_step_2204
  have h_step_21059 : aux_sym_1448.roots.Nodup := by
    refine of_poly_eval_lem_8 h_step_21689.ne_zero fun y hy => ?_
    have hy' : aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y 𝒜.W = 0 := (h_step_30857 y).1 ((mem_roots h_step_21689.ne_zero).2 hy)
    rw [h_step_42658, derivative_map, eval_map]
    exact ((h_step_752 L (aux_sym_9507.aux_sym_283 t L) y h_step_17298 hy').1).ne_zero
  have h_step_24573 : ∀ i, (aux_sym_5904 i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [alg_hom_eq_of_mvpoly_lem_14] at h
    rw [h_step_31127]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = aux_sym_1448.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨aux_sym_991, h_step_47734⟩ : ∃ s : ζ → Finset L, s = fun i => (aux_sym_5904 i).roots.toFinset := ⟨_, rfl⟩
  have h_step_11608 : ∀ y, y ∈ A ↔ aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, h_step_30857]
  have h_step_26774 : ∀ i y, y ∈ aux_sym_991 i ↔ aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) y (𝒜.aux_sym_7331 g i) = 0 := by
    intro i y; simp only [h_step_47734, Multiset.mem_toFinset, h_step_13723]
  have h_step_16873 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (poly_card_le_lem_5 aux_sym_1448).trans ?_
    rw [h_step_42658]; exact natDegree_map_le.trans aux_sym_2202.deg.1
  have h_step_50144 : ∀ i, Fintype.card (aux_sym_991 i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, h_step_47734]
    refine (poly_card_le_lem_5 (aux_sym_5904 i)).trans ?_
    rw [h_step_31127]; exact natDegree_map_le.trans (aux_sym_2202.deg.2 g i)
  have h_step_41687 : ∀ i (a : A), aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) (a : L) (𝒜.aux_sym_5344 g i) ∈ aux_sym_991 i := fun i a =>
    (h_step_26774 i _).2 ((h_step_752 L (aux_sym_9507.aux_sym_283 t L) a h_step_17298 ((h_step_11608 a).1 a.2)).2 g i)
  obtain ⟨S, h_step_21847, h_step_20983⟩ : ∃ S : (aux_decl_542 𝒜 g c t).AuxNs4126 (algebraMap ℚ L) A (fun i => aux_sym_991 i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, h_step_41687 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => alg_hom_eval_eq_of_mvpoly_lem_6 c t (𝒜.aux_sym_5344 g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((alg_hom_eq_of_mvpoly_lem_14 c t 𝒜.W).trans h_step_42658.symm).trans (by subst hA; exact prod_eq_of_poly_lem h_step_21689 h_step_31448 h_step_21059)
    · exact ((alg_hom_eq_of_mvpoly_lem_14 c t (𝒜.aux_sym_7331 g i)).trans (congrFun h_step_31127 i).symm).trans
        (by subst h_step_47734; exact prod_eq_of_poly_lem (h_step_6084 i) (h_step_32433 i) (h_step_24573 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have h_step_8519 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) h_step_35628
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_step_8519
  have h_step_43513 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) h_step_35628
  have h_step_47215 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [h_step_43513 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have h_step_28965 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (h_step_47215 a ha)
  have hYE : ∀ j, aux_sym_7699 j + aux_sym_1682 ≤ E := fun j => by
    have h : aux_sym_7699 j ≤ ∑ j, aux_sym_7699 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, aux_sym_3783 i ≤ E := fun i => by
    have h : aux_sym_3783 i ≤ ∑ i, aux_sym_3783 i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_step_25909 : ∀ i, eZ i + aux_sym_1682 ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_step_35558 : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((h_step_11608 _).1 p.1.2)
      have h2 := iX p.2 ((h_step_11608 _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have aux_sym_8036 : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_step_55708.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_step_5250 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine aux_le_lem_1985 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_le_lem_44 _ φ).trans h1.2)
          ((norm_le_lem_44 _ φ).trans h2.2)).trans (h_step_47215 aux_sym_4936 (by omega)))
      obtain ⟨N, aux_sym_6804, h_step_13391, h_step_25440, h_step_45768⟩ := hNB L δ _ H hfin hint aux_sym_8036 h_step_8519 h_step_5250
      exact ⟨N, aux_sym_6804, h_step_13391, fun _ => ⟨h_step_25440, h_step_45768⟩⟩
  choose aux_sym_7888 h_step_19160 h_step_16230 h_step_35558 using h_step_35558
  have h_step_42370 : ∀ i (p : aux_sym_991 i × aux_sym_991 i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((h_step_28409 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((h_step_28409 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((h_step_26774 i _).1 p.1.2)
      have h2 := iR i p.2 ((h_step_26774 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((h_step_28409 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have aux_sym_8036 : (h_step_28409 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (h_step_49858 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_step_5250 : house ((h_step_28409 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine aux_le_lem_1985 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_le_lem_44 _ φ).trans h1.2)
          ((norm_le_lem_44 _ φ).trans h2.2)).trans (h_step_47215 (aux_sym_3783 i) (hRE i)))
      obtain ⟨N, aux_sym_6804, h_step_13391, h_step_25440, h_step_45768⟩ := hNB L δ _ H hfin hint aux_sym_8036 h_step_8519 h_step_5250
      exact ⟨N, aux_sym_6804, h_step_13391, fun _ => ⟨h_step_25440, h_step_45768⟩⟩
  choose aux_sym_1491 h_step_26616 h_step_38776 h_step_42370 using h_step_42370
  obtain ⟨aux_sym_3402, h_step_23567, h_step_26094, h_step_7255, h_step_23799⟩ := hNB L δ _ H hfin aux_sym_10537.1
    (mul_ne_zero (Nat.cast_ne_zero.2 h_step_17563.ne') h_step_2204) h_step_8519 (aux_sym_10537.2.trans (h_step_28965 aux_sym_1682 (by omega)))
  have aux_sym_6562 := h_step_12375 L ϑ aux_sym_4395
  have h_step_50752 : aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g) ≠ 0 := fun h => aux_sym_2202.ne g (by
    show aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g) / aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L) 𝒜.D = 0
    rw [h, zero_div])
  have h_step_1750 : (aux_sym_5726 : ℝ) ≤ Real.exp (aux_sym_1682 * J) := exp_le_lem_234 h_step_17563 h_step_40931
  have h_step_26326 : (aux_sym_2010 : ℝ) ≤ Real.exp (eB * J) := exp_le_lem_234 h_step_3115 h_step_30934
  have h_step_37328 : ∀ φ : L →+* ℂ, ‖φ ((aux_sym_5726 : L) * ((aux_sym_2010 : L) * aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((aux_sym_1682 + eB : ℕ) * J) := by
    intro φ
    rw [norm_eq_of_ring_hom_complex_lem_5, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul h_step_1750 ((norm_le_lem_44 _ φ).trans aux_sym_6562.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨aux_sym_4453, h_step_33868, h_step_52152, h_step_3977, h_step_29686⟩ := hNB L δ _ H hfin ((isIntegral_natCast aux_sym_5726 : IsIntegral ℤ (aux_sym_5726 : L)).mul aux_sym_6562.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 h_step_17563.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_step_3115.ne') h_step_50752)) h_step_8519
    (aux_le_lem_1985 (Real.exp_pos _).le fun φ => (h_step_37328 φ).trans (h_step_28965 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) *
      (aux_sym_3402 * aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p) := ⟨_, rfl⟩
  have aux_sym_9633 : 0 < ∏ j, h_step_27968 j := Finset.prod_pos fun j _ => h_step_28852 j
  have aux_sym_4631 : 0 < ∏ i, h_step_28409 i := Finset.prod_pos fun i _ => h_step_49858 i
  have h_step_48014 : 0 < ∏ i, h_step_33237 i := Finset.prod_pos fun i _ => h_step_24805 i
  have aux_sym_2443 : 0 < ∏ p, aux_sym_7888 p := Finset.prod_pos fun p _ => h_step_19160 p
  have h_step_7064 : ∀ i, 0 < ∏ p, aux_sym_1491 i p := fun i => Finset.prod_pos fun p _ => h_step_26616 i p
  have h_step_49233 : 0 < ∏ i, ∏ p, aux_sym_1491 i p := Finset.prod_pos fun i _ => h_step_7064 i
  have p1 : 0 < VX * aux_sym_5726 := Nat.mul_pos h_step_55708 h_step_17563
  have p2 : 0 < VX * aux_sym_5726 * aux_sym_2010 := Nat.mul_pos p1 h_step_3115
  have aux_sym_838 : 0 < VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) := Nat.mul_pos p2 aux_sym_9633
  have aux_sym_2364 : 0 < VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) := Nat.mul_pos aux_sym_838 aux_sym_4631
  have aux_sym_7726 : 0 < VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) := Nat.mul_pos aux_sym_2364 h_step_48014
  have aux_sym_1323 : 0 < aux_sym_3402 * aux_sym_4453 := Nat.mul_pos h_step_23567 h_step_33868
  have aux_sym_1492 : 0 < aux_sym_3402 * aux_sym_4453 * (∏ p, aux_sym_7888 p) := Nat.mul_pos aux_sym_1323 aux_sym_2443
  have aux_sym_4257 : 0 < aux_sym_3402 * aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p := Nat.mul_pos aux_sym_1492 h_step_49233
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos aux_sym_7726 aux_sym_4257
  have dX : VX ∣ V := ⟨aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) *
      (aux_sym_3402 * aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p), by rw [hV]; ring⟩
  have h_step_10505 : aux_sym_2010 * aux_sym_3402 ∣ V := ⟨VX * aux_sym_5726 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) *
      (aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p), by rw [hV]; ring⟩
  have h_step_41458 : aux_sym_4453 ∣ V := ⟨VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) *
      (aux_sym_3402 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p), by rw [hV]; ring⟩
  have aux_sym_5730 : ∀ j, h_step_27968 j * aux_sym_3402 ∣ V := fun j => by
    obtain ⟨m, hm⟩ : h_step_27968 j ∣ ∏ j, h_step_27968 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * aux_sym_5726 * aux_sym_2010 * m * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) * (aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p),
      by rw [hV, hm]; ring⟩
  have aux_sym_2682 : ∀ i, h_step_28409 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_step_28409 i ∣ ∏ i, h_step_28409 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * m * (∏ i, h_step_33237 i) * (aux_sym_3402 * aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p),
      by rw [hV, hm]; ring⟩
  have aux_sym_5989 : ∀ i, h_step_33237 i * aux_sym_3402 ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_step_33237 i ∣ ∏ i, h_step_33237 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * m * (aux_sym_4453 * (∏ p, aux_sym_7888 p) * ∏ i, ∏ p, aux_sym_1491 i p),
      by rw [hV, hm]; ring⟩
  have h_step_53908 : ∀ p, aux_sym_7888 p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : aux_sym_7888 p ∣ ∏ p, aux_sym_7888 p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) * (aux_sym_3402 * aux_sym_4453 * m * ∏ i, ∏ p, aux_sym_1491 i p),
      by rw [hV, hm]; ring⟩
  have h_step_22755 : ∀ i p, aux_sym_1491 i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, aux_sym_1491 i p) ∣ ∏ i, ∏ p, aux_sym_1491 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : aux_sym_1491 i p ∣ ∏ p, aux_sym_1491 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * aux_sym_5726 * aux_sym_2010 * (∏ j, h_step_27968 j) * (∏ i, h_step_28409 i) * (∏ i, h_step_33237 i) * (aux_sym_3402 * aux_sym_4453 * (∏ p, aux_sym_7888 p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have aux_sym_4104 : ∑ i, ∑ _p : aux_sym_991 i × aux_sym_991 i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : aux_sym_991 i × aux_sym_991 i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (aux_sym_991 i) (h_step_50144 i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_52888 : (E : ℝ) * J = aux_sym_4936 * J + aux_sym_1682 * J + eB * J + ∑ j, (aux_sym_7699 j : ℝ) * J + ∑ i, (aux_sym_3783 i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have h_step_27681 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_le_lem_246 aux_sym_2364 h_step_48014 (log_le_lem_246 aux_sym_838 aux_sym_4631 (log_le_lem_246 p2 aux_sym_9633 (log_le_lem_246 p1 h_step_3115
      (log_le_lem_246 h_step_55708 h_step_17563 h_step_26878 h_step_40931) h_step_30934) (log_sum_le_of_finset_lem_27 Finset.univ h_step_28852 h_step_34650))
      (log_sum_le_of_finset_lem_27 Finset.univ h_step_49858 h_step_37275)) (log_sum_le_of_finset_lem_27 Finset.univ h_step_24805 h_step_37962)
    have aux_sym_1247 := log_le_lem_246 aux_sym_1492 h_step_49233 (log_le_lem_246 aux_sym_1323 aux_sym_2443 (log_le_lem_246 h_step_23567 h_step_33868 h_step_26094 h_step_52152)
      (log_sum_le_of_finset_lem_27 Finset.univ h_step_19160 h_step_16230))
      (log_sum_le_of_finset_lem_27 Finset.univ h_step_7064 fun i => log_sum_le_of_finset_lem_27 Finset.univ (h_step_26616 i) (h_step_38776 i))
    have l := log_le_lem_246 aux_sym_7726 aux_sym_4257 l1 aux_sym_1247
    rw [← hV] at l
    have hA2 := hsq A h_step_16873
    linarith
  have h_step_2215 : (e : ℝ) * J = E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    rw [he, hH]; push_cast; ring
  have h_step_36023 : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have h_step_7688 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    rw [h_step_2215]
    have := mul_le_mul_of_nonneg_right h_step_36023 hK0
    linarith [h_step_43513 a ha]
  have h_step_22353 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + aux_sym_1682 * J)) ≤ ‖τ ((aux_sym_3563 c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => norm_exp_le_of_ring_hom_lem_2 h_step_1750 τ (h_step_23799 τ)
  refine ⟨A, fun i => aux_sym_991 i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (h_step_11608 ϑ).2 aux_sym_4395⟩, V, h_step_21847 _, h_step_16873, h_step_50144, hV0, ?_, ?_, ?_⟩
  · rw [h_step_2215]; linarith [h_step_27681]
  · intro w q hw
    dsimp only [aux_decl_542, aux_sym_388]
    simp only [h_step_21847, h_step_20983, aeval_eq_of_mvpoly_lem_217]
    refine ⟨⟨fun a => ?_, fun a a' h_step_55599 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact h_step_690 L w q V _ hw hV0 (aux_lem_4313 dX (iX a ((h_step_11608 _).1 a.2)).1)
    · exact (aux_le_lem_2385 hw (h_step_19160 (a, a')) hV0 (h_step_53908 (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 h_step_55708.ne') (sub_ne_zero.2 fun h => h_step_55599 (Subtype.ext h)))
        (h_step_35558 (a, a') h_step_55599).1).trans (aux_le_lem_7965 (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact h_step_690 L w q V _ hw hV0 (aux_lem_4313 (aux_sym_2682 i) (iR i σ' ((h_step_26774 i _).1 σ'.2)).1)
    · exact (aux_le_lem_2385 hw (h_step_26616 i (σ', σ'')) hV0 (h_step_22755 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (h_step_49858 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (h_step_42370 i (σ', σ'') hσ).1).trans
        (aux_le_lem_7965 (isIntegral_natCast (h_step_28409 i) : IsIntegral ℤ (h_step_28409 i : L)) _)
    · exact h_step_690 L w q V _ hw hV0 (aux_lem_4313 h_step_10505
        (aux_lem_15099 h_step_17563 h_step_2204 (h_step_12375 L a ((h_step_11608 _).1 a.2)).1 h_step_7255))
    · exact h_step_690 L w q V _ hw hV0 (aux_lem_4313 (aux_sym_5730 j)
        (aux_lem_15099 h_step_17563 h_step_2204 (h_step_5869 j L a ((h_step_11608 _).1 a.2)).1 h_step_7255))
    · exact h_step_690 L w q V _ hw hV0 (aux_lem_4313 (aux_sym_5989 i)
        (aux_lem_15099 h_step_17563 h_step_2204 (h_step_38188 i L σ' ((h_step_26774 i _).1 σ'.2)).1 h_step_7255))
    · have h := aux_le_lem_2385 hw h_step_33868 hV0 h_step_41458
        (mul_ne_zero (Nat.cast_ne_zero.2 h_step_17563.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_step_3115.ne') h_step_50752)) h_step_3977
      have e1 : (aux_sym_5726 : L) * ((aux_sym_2010 : L) * aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g)) =
          ((aux_sym_2010 : L) * ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L))) *
            (aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff h_step_2204]; ring
      rw [e1] at h
      exact h.trans (aux_le_lem_7965 ((isIntegral_natCast aux_sym_2010 : IsIntegral ℤ (aux_sym_2010 : L)).mul aux_sym_10537.1) _)
  · intro τ
    dsimp only [aux_decl_542]
    simp only [h_step_21847, h_step_20983, aeval_eq_of_mvpoly_lem_217]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (norm_le_of_ring_hom_complex_lem_5 h_step_55708 (iX a ((h_step_11608 _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_step_7688 aux_sym_4936 (by omega))))
    · rw [map_div₀, norm_div]
      refine (exp_le_lem_211 (norm_le_of_ring_hom_complex_lem_5 h_step_3115 (h_step_12375 L a ((h_step_11608 _).1 a.2)).2 τ) (h_step_22353 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := h_step_7688 (eB + aux_sym_1682) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (exp_le_lem_211 (norm_le_of_ring_hom_complex_lem_5 (h_step_28852 j) (h_step_5869 j L a ((h_step_11608 _).1 a.2)).2 τ)
        (h_step_22353 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_step_7688 (aux_sym_7699 j + aux_sym_1682) (hYE j); push_cast at this; linarith
    · have aux_sym_8036 : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (norm_exp_le_of_ring_hom_lem_2 (exp_le_lem_234 h_step_55708 h_step_26878) τ ((h_step_35558 (a, a') aux_sym_8036).2 τ))
      have := h_step_7688 aux_sym_4936 (by omega); linarith
    · exact (norm_le_of_ring_hom_complex_lem_5 (h_step_49858 i) (iR i σ' ((h_step_26774 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_step_7688 (aux_sym_3783 i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (exp_le_lem_211 (norm_le_of_ring_hom_complex_lem_5 (h_step_24805 i) (h_step_38188 i L σ' ((h_step_26774 i _).1 σ'.2)).2 τ)
        (h_step_22353 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_step_7688 (eZ i + aux_sym_1682) (h_step_25909 i); push_cast at this; linarith
    · have aux_sym_8036 : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (norm_exp_le_of_ring_hom_lem_2 (exp_le_lem_234 (h_step_49858 i) (h_step_37275 i)) τ ((h_step_42370 i (σ', σ'') aux_sym_8036).2 τ))
      have := h_step_7688 (aux_sym_3783 i) (hRE i); linarith
    · have hden : (aux_sym_2010 : L) * ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_step_3115.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_step_17563.ne') h_step_2204)
      have aux_sym_10642 : 0 < ‖τ ((aux_sym_2010 : L) * ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have aux_sym_6589 : ‖τ ((aux_sym_2010 : L) * ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + aux_sym_1682 : ℕ) * J) := by
        rw [norm_eq_of_ring_hom_complex_lem_5, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul h_step_26326 ((norm_le_lem_44 _ τ).trans aux_sym_10537.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L) =
          (aux_sym_5726 : L) * ((aux_sym_2010 : L) * aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g)) /
            ((aux_sym_2010 : L) * ((aux_sym_5726 : L) * ((aux_sym_3563 c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff h_step_2204 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ (𝒜.be g) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_lem_230 (h_step_29686 τ) aux_sym_10642 aux_sym_6589)
      have := h_step_7688 (eB + aux_sym_1682) (by omega); push_cast at this ⊢; linarith

end aux_sym_5167.aux_sym_10678.Loc
