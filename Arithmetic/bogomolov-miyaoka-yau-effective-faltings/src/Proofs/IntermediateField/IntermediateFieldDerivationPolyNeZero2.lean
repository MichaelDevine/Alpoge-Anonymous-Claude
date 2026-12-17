module
public import Proofs.IntermediateField.IntermediateFieldDerivationTraceEq2
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField Polynomial
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

private theorem aux_ne_zero_lem_602 {x : F} (hx : auxDef_12956 k x) (h : F) :
    {P : aux_sym_360 k F | aux_sym_269 k x P h ≠ 0} ⊆
      Function.support (aux_sym_3308 k h) ∪ Function.support (aux_sym_10661 k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply aux_eq_zero_lem_1551 hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← aux_sym_360.aux_lem_29087, ← aux_eq_lem_1001, hnot.1]
  · rw [← aux_sym_360.aux_lem_29087]
    have e := aux_eq_lem_946 hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem aux_ne_zero_lem_503 {x : F} (hx : auxDef_12956 k x) (h : F) :
    {P : aux_sym_360 k F | aux_sym_269 k x P h ≠ 0}.Finite :=
  (Set.Finite.union (aux_sym_3308 k h).hasFiniteSupport (aux_sym_10661 k x).hasFiniteSupport).subset
    (aux_ne_zero_lem_602 hx h)

private theorem sum_lem_255 {x : F} (hx : auxDef_12956 k x) (g h : F) :
    ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (g + h) =
      ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P g + ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P h := by
  simp_rw [aux_eq_lem_8275 hx]
  exact finsum_add_distrib (aux_ne_zero_lem_503 hx g) (aux_ne_zero_lem_503 hx h)

private theorem alg_hom_sum_lem_5 {x : F} (hx : auxDef_12956 k x) (a : k) (h : F) :
    ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P h := by
  simp_rw [aux_eq_lem_9274 hx]
  exact (mul_finsum _ _).symm

private theorem sum_eq_zero_lem_41 {t : F} (ht : auxDef_12956 k t) (n : ℤ) :
    ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k t P (t ^ n) = 0 := by
  have aux_sym_9449 : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : aux_sym_360 k F, aux_sym_269 k t P (t ^ (-1 : ℤ)) = ((aux_sym_3308 k t P : ℤ) : k) := by
      intro P
      rw [aux_eq_lem_1001, ← aux_eq_lem_7321 ht P aux_sym_9449, aux_eq_lem_14274 ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (aux_sym_3308 k t).support), ← Int.cast_sum]
    · have := aux_lem_19154 (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.aux_sym_61 t) 0 with hlt | aux_sym_1561
  · rw [aux_eq_lem_992 ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.aux_sym_61 t
  · apply aux_eq_zero_lem_1551 ht
    rw [map_mul]
    refine mul_le_one' ?_ (aux_le_lem_2068 P ((aux_sym_360.aux_lem_29087 P t).1 aux_sym_1561))
    rw [← aux_sym_360.aux_lem_29087, aux_sym_360.aux_eq_lem_11419]
    exact hreg
  have hpos : 0 < P.aux_sym_61 t := by
    rcases aux_sym_1561.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') aux_sym_1561)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, alg_hom_eq_lem_407 ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem alg_hom_sum_eq_zero_lem_3 {x : F} (hx : auxDef_12956 k x) (c : k) (n : ℤ) :
    ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with h_step_26333
  have hdt : aux_sym_1376 k x t = 1 := by
    rw [h_step_26333, map_sub, aux_eq_lem_14274 hx, Derivation.map_algebraMap, sub_zero]
  have ht : auxDef_12956 k t := (aux_iff_lem_1412 hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : aux_sym_1376 k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [h_step_26333, sub_add_cancel]
    rw [this, map_add, aux_eq_lem_14274 ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : aux_sym_360 k F, aux_sym_269 k x P (t ^ n) = aux_sym_269 k t P (t ^ n) := fun P => by
    rw [aux_eq_lem_6433 ht hx P, hdx, mul_one]
  simp_rw [e]
  exact sum_eq_zero_lem_41 ht n

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem alg_hom_ne_zero_lem_45 {x : F} (hx : auxDef_12956 k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem aeval_sum_eq_zero_of_poly_lem {x : F} (hx : auxDef_12956 k x) (B : k[X]) :
    ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, sum_lem_255 hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, alg_hom_sum_lem_5 hx, alg_hom_sum_eq_zero_lem_3 hx, mul_zero]

private theorem poly_alg_hom_eq_zero_lem_3 {x : F} (hx : auxDef_12956 k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact aeval_sum_eq_zero_of_poly_lem hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have aux_sym_8036 := alg_hom_ne_zero_lem_45 hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, sum_lem_255 hx, ih, alg_hom_sum_lem_5 hx, alg_hom_sum_eq_zero_lem_3 hx,
      mul_zero, add_zero]

private theorem poly_aeval_eq_zero_lem_10 {x : F} (hx : auxDef_12956 k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      alg_hom_sum_lem_5 hx, aeval_sum_eq_zero_of_poly_lem hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases aux_sym_2439 : q.natDegree = 0
    · exact ih q (by omega) p
    have h_step_20504 : q ≠ 0 := by
      rintro rfl
      exact aux_sym_2439 natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => aux_sym_2439 (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, h_step_14299, h_step_22107⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h_step_20504 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos h_step_20504).2 hc
    have h_step_12408 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h_step_14299
      exact h_step_20504 h_step_14299
    have h_step_51560 : R.natDegree ≤ n := by
      have aux_sym_8921 := congrArg natDegree h_step_14299
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) h_step_12408, natDegree_pow,
        natDegree_X_sub_C] at aux_sym_8921
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 h_step_22107).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have aux_sym_8036 := pow_ne_zero (rootMultiplicity c q) (alg_hom_ne_zero_lem_45 hx c)
    have h_step_52994 : aeval x R ≠ 0 := fun e => hx.1 ⟨R, h_step_12408, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [h_step_14299]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ h_step_52994 aux_sym_8036, div_eq_div_iff (mul_ne_zero aux_sym_8036 h_step_52994) (mul_ne_zero h_step_52994 aux_sym_8036)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, sum_lem_255 hx, ih R h_step_51560, poly_alg_hom_eq_zero_lem_3 hx, add_zero]

private theorem aux_lem_29787 {x : F} (hx : auxDef_12956 k x) (g : k⟮x⟯) :
    let _ : aux_sym_6047 k k⟮x⟯ := aux_lem_20822 (k := k) hx
    ∑ᶠ b : aux_sym_360 k k⟮x⟯, aux_sym_269 k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : aux_sym_6047 k k⟮x⟯ := aux_lem_20822 (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact poly_aeval_eq_zero_lem_10 (intermediate_field_lem_6 hx) _ s le_rfl r

private theorem sum_eq_lem_19 {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem sum_eq_zero_lem_19 {x : F} (hx : auxDef_12956 k x) (h : F) :
    ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P h = 0 := by
  let _ : aux_sym_6047 k k⟮x⟯ := aux_lem_20822 (k := k) hx
  rw [sum_eq_lem_19 _ (intermediateFieldDef_25 x).aux_sym_81 (aux_ne_zero_lem_503 hx h)]
  refine (finsum_congr fun b => aux_lem_22467 hx h b).trans ?_
  exact aux_lem_29787 hx _

end AuxNs4718
