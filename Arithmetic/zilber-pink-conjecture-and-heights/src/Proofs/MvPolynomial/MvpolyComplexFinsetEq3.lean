import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixIdeal20
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open MvPolynomial

private lemma eval_eq_lem_43 {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def mvpolyComplexFinsetDef_2 (T : Finset (aux_sym_6119 g M)) : MvPolynomial (aux_sym_6119 g M) ℂ := ∏ i ∈ T, X i

private lemma card_of_finset_lem_10 (T : Finset (aux_sym_6119 g M)) :
    (mvpolyComplexFinsetDef_2 T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (aux_sym_6119 g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [mvpolyComplexFinsetDef_2] using h

private lemma eval_eq_of_finset_lem_2 (T : Finset (aux_sym_6119 g M)) (τ : aux_sym_3628 g) :
    eval (aux_sym_9136 M τ) (mvpolyComplexFinsetDef_2 T) = aux_sym_4076 M T τ := by
  simp [mvpolyComplexFinsetDef_2, aux_sym_4076, map_prod]

private def finsetProdDef_13 (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)) (K : ℕ) (d : Option (aux_sym_6119 g M) →₀ ℕ) :
    MvPolynomial (aux_sym_6119 g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * mvpolyComplexFinsetDef_2 T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma of_finset_card_lem_19 (c₀ : aux_sym_6119 g M) {T : Finset (aux_sym_6119 g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (aux_sym_6119 g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (finsetProdDef_13 c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((card_of_finset_lem_10 T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (aux_sym_6119 g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [finsetProdDef_13]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma eval_prod_of_finset_lem (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)) {K : ℕ}
    {d : Option (aux_sym_6119 g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : complexDef_360 g}
    (h₀ : aux_sym_9136 M (sym v) c₀ ≠ 0) (hχ : aux_sym_4076 M T (sym v) ≠ 0) :
    eval (aux_sym_9136 M (sym v)) (finsetProdDef_13 c₀ T K d) =
      (aux_sym_9136 M (sym v) c₀ * aux_sym_4076 M T (sym v)) ^ K * ∏ j, complexFinsetOptionDef M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [finsetProdDef_13, map_mul, map_pow, map_prod, eval_X, eval_eq_of_finset_lem_2,
    Fintype.prod_option, complexFinsetOptionDef, Option.elim, aux_sym_177, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def mvpolyCoeffSumDef_13 (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)) (f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ) :
    MvPolynomial (aux_sym_6119 g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * finsetProdDef_13 c₀ T f.totalDegree d

private lemma mvpoly_sum_le_of_complex_lem_3 {f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ} {d : Option (aux_sym_6119 g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma mvpoly_of_complex_finset_lem (c₀ : aux_sym_6119 g M) {T : Finset (aux_sym_6119 g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ) :
    (mvpolyCoeffSumDef_13 c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (of_finset_card_lem_19 c₀ hT (mvpoly_sum_le_of_complex_lem_3 hd).1 (mvpoly_sum_le_of_complex_lem_3 hd).2).C_mul _

private lemma mvpoly_eval_of_complex_lem_12 (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M))
    (f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ) {v : complexDef_360 g}
    (h₀ : aux_sym_9136 M (sym v) c₀ ≠ 0) (hχ : aux_sym_4076 M T (sym v) ≠ 0) :
    eval (aux_sym_9136 M (sym v)) (mvpolyCoeffSumDef_13 c₀ T f) =
      (aux_sym_9136 M (sym v) c₀ * aux_sym_4076 M T (sym v)) ^ f.totalDegree * eval (complexFinsetOptionDef M c₀ T v) f := by
  rw [mvpolyCoeffSumDef_13, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, eval_prod_of_finset_lem c₀ T (mvpoly_sum_le_of_complex_lem_3 hd).1 (mvpoly_sum_le_of_complex_lem_3 hd).2 h₀ hχ]
  ring

theorem aux_lem_4796 : aux_sym_3149 := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (aux_sym_9136 M τ) (X c₀ * mvpolyComplexFinsetDef_2 T * mvpolyCoeffSumDef_13 c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (card_of_finset_lem_10 T)).mul
        (mvpoly_of_complex_finset_lem c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v aux_sym_6589 => ?_⟩
    simp only [map_mul, eval_X, eval_eq_of_finset_lem_2]
    by_cases h : aux_sym_9136 M (sym v) c₀ ≠ 0 ∧ aux_sym_4076 M T (sym v) ≠ 0
    · have hv' : v ∈ aux_sym_1797 M c₀ T := ⟨aux_sym_6589, h⟩
      rw [mvpoly_eval_of_complex_lem_12 c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ aux_sym_1797 M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v aux_sym_6589 => ?_⟩
    have h₀ : aux_sym_9136 M (sym v) c₀ ≠ 0 := aux_sym_6589.2.1
    have hx : complexFinsetOptionDef M c₀ T v ∘ some = (aux_sym_9136 M (sym v) c₀)⁻¹ • aux_sym_9136 M (sym v) := by
      funext c
      simp [complexFinsetOptionDef, aux_sym_177, div_eq_inv_mul]
    rw [eval_rename, hx, eval_eq_lem_43 hP]
    simp [h₀]

end aux_sym_9078.aux_sym_5475
