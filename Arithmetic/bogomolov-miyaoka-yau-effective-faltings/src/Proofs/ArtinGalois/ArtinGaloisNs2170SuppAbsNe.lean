module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart4
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField Polynomial
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

private theorem supp_abs_ne_zero_lem {x : F} (hx : IsDerivCoeffExistsPred2 k x) (h : F) :
    {P : CoreArithmeticNs226 k F | combinatoricsGraphDef_30 k x P h ≠ 0} ⊆
      Function.support (val_iff_lem_160 k h) ∪ Function.support (submoduleSuppDef k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply artin_galois_eq_zero_lem_690 hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← CoreArithmeticNs226.val_eq_zero_lem_16, ← supp_eq_lem_4, hnot.1]
  · rw [← CoreArithmeticNs226.val_eq_zero_lem_16]
    have e := artin_galois_ne_zero_lem_34 hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem abs_ne_zero_lem_150 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (h : F) :
    {P : CoreArithmeticNs226 k F | combinatoricsGraphDef_30 k x P h ≠ 0}.Finite :=
  (Set.Finite.union (val_iff_lem_160 k h).hasFiniteSupport (submoduleSuppDef k x).hasFiniteSupport).subset
    (supp_abs_ne_zero_lem hx h)

private theorem artin_galois_prop_of_sum_lem_74 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (g h : F) :
    ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (g + h) =
      ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P g + ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P h := by
  simp_rw [polynomial_rings_eq_lem_3710 hx]
  exact finsum_add_distrib (abs_ne_zero_lem_150 hx g) (abs_ne_zero_lem_150 hx h)

private theorem artin_galois_prop_of_sum_lem_30 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (a : k) (h : F) :
    ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P h := by
  simp_rw [artin_galois_mem_lem_782 hx]
  exact (mul_finsum _ _).symm

private theorem artin_galois_eq_zero_of_sum_lem_30 {t : F} (ht : IsDerivCoeffExistsPred2 k t) (n : ℤ) :
    ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k t P (t ^ n) = 0 := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k t P (t ^ (-1 : ℤ)) = ((val_iff_lem_160 k t P : ℤ) : k) := by
      intro P
      rw [supp_eq_lem_4, ← artin_galois_eq_lem_4556 ht P matrix_linear_exists_lem_1318, artin_galois_eq_lem_9070 ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (val_iff_lem_160 k t).support), ← Int.cast_sum]
    · have := deriv_deg_le_of_mvpoly_poly_lem (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.nat_deg_exists_lem t) 0 with hlt | IsSumExistsPred28
  · rw [artin_galois_eq_lem_580 ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.nat_deg_exists_lem t
  · apply artin_galois_eq_zero_lem_690 ht
    rw [map_mul]
    refine mul_le_one' ?_ (artin_galois_le_lem_686 P ((CoreArithmeticNs226.val_eq_zero_lem_16 P t).1 IsSumExistsPred28))
    rw [← CoreArithmeticNs226.val_eq_zero_lem_16, CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
    exact hreg
  have hpos : 0 < P.nat_deg_exists_lem t := by
    rcases IsSumExistsPred28.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') IsSumExistsPred28)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, artin_galois_eq_lem_10306 ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem artin_galois_eq_zero_of_sum_lem_32 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (c : k) (n : ℤ) :
    ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with h_step_hyp_29808
  have hdt : matrixLinearDef_196 k x t = 1 := by
    rw [h_step_hyp_29808, map_sub, artin_galois_eq_lem_9070 hx, Derivation.map_algebraMap, sub_zero]
  have ht : IsDerivCoeffExistsPred2 k t := (artin_galois_iff_lem_552 hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : matrixLinearDef_196 k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [h_step_hyp_29808, sub_add_cancel]
    rw [this, map_add, artin_galois_eq_lem_9070 ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (t ^ n) = combinatoricsGraphDef_30 k t P (t ^ n) := fun P => by
    rw [artin_galois_eq_lem_4010 ht hx P, hdx, mul_one]
  simp_rw [e]
  exact artin_galois_eq_zero_of_sum_lem_30 ht n

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem core_arithmetic_ne_zero_lem_706 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem artin_galois_eq_zero_of_sum_lem_22 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (B : k[X]) :
    ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, artin_galois_prop_of_sum_lem_74 hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, artin_galois_prop_of_sum_lem_30 hx, artin_galois_eq_zero_of_sum_lem_32 hx, mul_zero]

private theorem artin_galois_eq_zero_of_sum_lem_14 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact artin_galois_eq_zero_of_sum_lem_22 hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have coeff_ne_zero_of_val_lem := core_arithmetic_ne_zero_lem_706 hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, artin_galois_prop_of_sum_lem_74 hx, ih, artin_galois_prop_of_sum_lem_30 hx, artin_galois_eq_zero_of_sum_lem_32 hx,
      mul_zero, add_zero]

private theorem artin_galois_eq_zero_of_nat_deg_sum_lem_2 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      artin_galois_prop_of_sum_lem_30 hx, artin_galois_eq_zero_of_sum_lem_22 hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases polynomial_rings_eq_lem_1442 : q.natDegree = 0
    · exact ih q (by omega) p
    have h_step_hyp_23164 : q ≠ 0 := by
      rintro rfl
      exact polynomial_rings_eq_lem_1442 natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => polynomial_rings_eq_lem_1442 (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, h_step_hyp_16228, h_dvd_hyp_104⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h_step_hyp_23164 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos h_step_hyp_23164).2 hc
    have h_step_hyp_14068 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h_step_hyp_16228
      exact h_step_hyp_23164 h_step_hyp_16228
    have h_deg_hyp_20 : R.natDegree ≤ n := by
      have IsPolyCoeffNatDegLePred6 := congrArg natDegree h_step_hyp_16228
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) h_step_hyp_14068, natDegree_pow,
        natDegree_X_sub_C] at IsPolyCoeffNatDegLePred6
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 h_dvd_hyp_104).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have coeff_ne_zero_of_val_lem := pow_ne_zero (rootMultiplicity c q) (core_arithmetic_ne_zero_lem_706 hx c)
    have h_ne_zero_hyp_1972 : aeval x R ≠ 0 := fun e => hx.1 ⟨R, h_step_hyp_14068, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [h_step_hyp_16228]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ h_ne_zero_hyp_1972 coeff_ne_zero_of_val_lem, div_eq_div_iff (mul_ne_zero coeff_ne_zero_of_val_lem h_ne_zero_hyp_1972) (mul_ne_zero h_ne_zero_hyp_1972 coeff_ne_zero_of_val_lem)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, artin_galois_prop_of_sum_lem_74 hx, ih R h_deg_hyp_20, artin_galois_eq_zero_of_sum_lem_14 hx, add_zero]

private theorem artin_galois_prop_lem_2798 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (g : k⟮x⟯) :
    let _ : CoreArithmeticNs2252 k k⟮x⟯ := artin_galois_prop_lem_1954 (k := k) hx
    ∑ᶠ b : CoreArithmeticNs226 k k⟮x⟯, combinatoricsGraphDef_30 k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : CoreArithmeticNs2252 k k⟮x⟯ := artin_galois_prop_lem_1954 (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact artin_galois_eq_zero_of_nat_deg_sum_lem_2 (artin_galois_mem_lem_46 hx) _ s le_rfl r

private theorem sum_eq_of_supp_lem {α β M : Type} [AddCommMonoid M] (f : α → M)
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

theorem matrix_linear_prop_of_val_lem {x : F} (hx : IsDerivCoeffExistsPred2 k x) (h : F) :
    ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P h = 0 := by
  let _ : CoreArithmeticNs2252 k k⟮x⟯ := artin_galois_prop_lem_1954 (k := k) hx
  rw [sum_eq_of_supp_lem _ (artinGaloisDef_588 x).tensor_liouville_le_lem_2 (abs_ne_zero_lem_150 hx h)]
  refine (finsum_congr fun b => artin_galois_prop_lem_2100 hx h b).trans ?_
  exact artin_galois_prop_lem_2798 hx _

end ArtinGaloisNs2170
