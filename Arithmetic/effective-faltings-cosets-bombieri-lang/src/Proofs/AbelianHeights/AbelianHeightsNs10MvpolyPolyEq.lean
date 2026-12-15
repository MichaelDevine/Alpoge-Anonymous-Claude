module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186
public import Proofs.WittSubspace.AbelianHeightsNs10WittSubspaceLe
public import Proofs.MatrixLinear.AbelianHeightsNs10MatrixLinearEq

@[expose] public section

noncomputable section

namespace Arithmetic2.V.WittSubspaceNs1084.AbelianHeightsNs10
open AbcStatement NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem mvpoly_poly_eq_lem_662 {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem artin_galois_eq_lem_826 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, matrix_linear_eq_lem_1494]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def abelianHeightsDef_62 : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  adjoin_x := artin_galois_eq_lem_826
  n := 1
  deriv_sum_eq_of_coeff_lem := matrixLinearDef_142
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [mvpoly_poly_eq_lem_662]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero matrix_linear_ne_zero_lem_420⟩

def abelianHeightsDef_790 : abelianHeightsDef_62.K := RatFunc.X

theorem abelian_heights_ne_zero_lem_238 : abelianHeightsDef_790 ≠ 0 := RatFunc.X_ne_zero

theorem abelian_heights_ne_zero_lem_192 : abelianHeightsDef_790 - 1 ≠ 0 := matrix_linear_ne_zero_lem_420

theorem deriv_eq_lem_614 : abelianHeightsDef_62.deriv_sum_eq_of_coeff_lem ⟨0, Nat.one_pos⟩ = matrixLinearDef_196 := matrix_linear_eq_lem_2090 _

theorem abelian_heights_eq_lem_418 : abelianHeightsDef_62.deriv_sum_eq_of_coeff_lem ⟨0, Nat.one_pos⟩ abelianHeightsDef_790 = (1 : abelianHeightsDef_62.K) := by
  rw [deriv_eq_lem_614]
  exact matrix_linear_eq_lem_11164

theorem abelian_heights_eq_lem_2568 :
    abelianHeightsDef_62.deriv_sum_eq_of_coeff_lem ⟨0, Nat.one_pos⟩ (abelianHeightsDef_790 - 1) = (1 : abelianHeightsDef_62.K) := by
  rw [map_sub, abelian_heights_eq_lem_418, Derivation.map_one_eq_zero, sub_zero]

def primeDef_102 : Fin 2 → abelianHeightsDef_62.K := ![(abelianHeightsDef_790 - 1)⁻¹, (abelianHeightsDef_790 * (abelianHeightsDef_790 - 1))⁻¹]

theorem abelian_heights_prop_of_prime_lem_14 (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)} {y : P.K}
    (hy : y ∈ P.artin_galois_eq_lem_7100 b) : P.ArtinGaloisRegularNs b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem mvpoly_poly_eq_lem_306 (b : Fin (abelianHeightsDef_62.M + 1)) (j : Fin abelianHeightsDef_62.r) :
    MvPolynomial.aeval (fun i => abelianHeightsDef_62.x i / abelianHeightsDef_62.x b) (abelianHeightsDef_62.g j) =
      1 / abelianHeightsDef_62.x b * (abelianHeightsDef_790 / abelianHeightsDef_62.x b) *
        (abelianHeightsDef_790 / abelianHeightsDef_62.x b - 1 / abelianHeightsDef_62.x b) :=
  mvpoly_poly_eq_lem_662 _

theorem abelian_heights_mem_lem_36 (b : Fin (abelianHeightsDef_62.M + 1)) :
    1 / abelianHeightsDef_62.x b ∈ abelianHeightsDef_62.artin_galois_eq_lem_7100 b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem abelian_heights_mem_lem_144 (b : Fin (abelianHeightsDef_62.M + 1)) :
    abelianHeightsDef_790 / abelianHeightsDef_62.x b ∈ abelianHeightsDef_62.artin_galois_eq_lem_7100 b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem abelian_heights_prop_of_prime_lem_34 (b : Fin (abelianHeightsDef_62.M + 1)) (q : PrimeSpectrum (abelianHeightsDef_62.artin_galois_eq_lem_7100 b)) :
    abelianHeightsDef_62.IsPrimeExistsPred4 b q abelianHeightsDef_790 := by
  have hb : abelianHeightsDef_62.x b ≠ 0 := abelianHeightsDef_62.x_ne b
  have hX : abelianHeightsDef_790 ≠ 0 := abelian_heights_ne_zero_lem_238
  have h0 := abelian_heights_mem_lem_36 b
  have h1 := abelian_heights_mem_lem_144 b
  refine ⟨hX, fun j => ⟨1, abelian_heights_prop_of_prime_lem_14 _ ?_, abelian_heights_prop_of_prime_lem_14 _ ?_⟩⟩ <;> rw [pow_one, mvpoly_poly_eq_lem_306]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem abelian_heights_prop_of_prime_lem_22 (b : Fin (abelianHeightsDef_62.M + 1)) (q : PrimeSpectrum (abelianHeightsDef_62.artin_galois_eq_lem_7100 b)) :
    abelianHeightsDef_62.IsPrimeExistsPred4 b q (abelianHeightsDef_790 - 1) := by
  have hb : abelianHeightsDef_62.x b ≠ 0 := abelianHeightsDef_62.x_ne b
  have hX : abelianHeightsDef_790 ≠ 0 := abelian_heights_ne_zero_lem_238
  have hX1 : abelianHeightsDef_790 - 1 ≠ 0 := abelian_heights_ne_zero_lem_192
  have h0 := abelian_heights_mem_lem_36 b
  have h1 := abelian_heights_mem_lem_144 b
  refine ⟨hX1, fun j => ⟨1, abelian_heights_prop_of_prime_lem_14 _ ?_, abelian_heights_prop_of_prime_lem_14 _ ?_⟩⟩ <;> rw [pow_one, mvpoly_poly_eq_lem_306]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem abelian_heights_eq_lem_1862 (v : Fin abelianHeightsDef_62.n → abelianHeightsDef_62.K) :
    abelianHeightsDef_62.matrixDetDef_90 v =
      abelianHeightsDef_62.deriv_sum_eq_of_coeff_lem ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem abelian_heights_ne_zero_lem_18 (i : Fin 2) : abelianHeightsDef_62.IsSumProdExistsPred2 1 0 (primeDef_102 i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![abelianHeightsDef_790 - 1, abelianHeightsDef_790] a, ?_, ?_, ?_⟩
  · intro a
    apply abelian_heights_prop_of_prime_lem_14
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [abelian_heights_prop_of_prime_lem_22 b q, abelian_heights_prop_of_prime_lem_34 b q]
  · have hX : abelianHeightsDef_790 ≠ 0 := abelian_heights_ne_zero_lem_238
    have hX1 : abelianHeightsDef_790 - 1 ≠ 0 := abelian_heights_ne_zero_lem_192
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, abelian_heights_eq_lem_1862,
      abelian_heights_eq_lem_1862]
    fin_cases i <;> simp [primeDef_102, abelian_heights_eq_lem_418, abelian_heights_eq_lem_2568]
    field_simp
    ring

def abelianHeightsDef_102 {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← matrix_linear_eq_lem_1494, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def abelianHeightsDef_36 {F : Type} [Field F] [Algebra ℚ F] (x : F) : abelianHeightsDef_102 x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← matrix_linear_eq_lem_1494, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem abelian_heights_eq_of_poly_lem_4 (U : abelianHeightsDef_62.PolynomialRingsNs1768 primeDef_102) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.matrix_linear_mem_lem_1556 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ abelianHeightsDef_102 x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(abelianHeightsDef_36 x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem val_lt_of_prime_spectrum_lem_10 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem prime_spectrum_val_abs_ne_lem_6 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
  · exact Or.inr (val_lt_of_prime_spectrum_lem_10 hx h)
  · exact Or.inl h

theorem sum_le_of_abs_lem_12 {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem abelian_heights_le_lem_918 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (abelianHeightsDef_62.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : abelianHeightsDef_62.IsPrimeSpectrumIdealNormIdealLtPred4 y ≤ logarithmicRadical x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((prime_spectrum_val_abs_ne_lem_6 hx0).union (prime_spectrum_val_abs_ne_lem_6 (sub_ne_zero.mpr hx1))).subset
      (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176)
  have hg : MvPolynomial.aeval y (abelianHeightsDef_62.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    mvpoly_poly_eq_lem_662 _
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4 logarithmicRadical
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine sum_le_of_abs_lem_12 hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v core_arithmetic_eq_lem_15176
  by_contra coeff_ne_zero_of_val_lem
  simp only [ne_eq, not_or, not_not] at coeff_ne_zero_of_val_lem
  have hyb : ∀ b : Fin (abelianHeightsDef_62.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : abelianHeightsDef_62.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, coeff_ne_zero_of_val_lem.1]
    · omega
  obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [coeff_ne_zero_of_val_lem.1, coeff_ne_zero_of_val_lem.2] at hb

end Arithmetic2.V.WittSubspaceNs1084.AbelianHeightsNs10

namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement NumberField Height Module AbelianHeightsNs10

theorem abelian_heights_eq_lem_670 : IsDiscrFinrankAbsExistsPred28 := by
  refine ⟨abelianHeightsDef_62, primeDef_102, abelian_heights_ne_zero_lem_18, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := abelian_heights_eq_of_poly_lem_4 U
  obtain ⟨B, hB⟩ := WittSubspaceStruct244 hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, h_step_hyp_52698⟩ := hφ F x hxh
  have h_step_hyp_8388 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : abelianHeightsDef_790 ≠ 0 := abelian_heights_ne_zero_lem_238
  have hX1 : abelianHeightsDef_790 - 1 ≠ 0 := abelian_heights_ne_zero_lem_192
  have h_ne_zero_hyp_34 : φ ⟨abelianHeightsDef_62.x 0, U.matrix_linear_mem_lem_1556 0⟩ = 1 := by
    have e : (⟨abelianHeightsDef_62.x 0, U.matrix_linear_mem_lem_1556 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨abelianHeightsDef_62.x 1, U.matrix_linear_mem_lem_1556 1⟩ = x := h_step_hyp_52698
  have core_arithmetic_eq_zero_lem_46 : φ ⟨primeDef_102 0, U.artin_galois_mem_lem_482 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨primeDef_102 0, U.artin_galois_mem_lem_482 0⟩ : U.A) * (⟨abelianHeightsDef_62.x 1, U.matrix_linear_mem_lem_1556 1⟩ - 1) = 1 :=
      Subtype.ext (show (abelianHeightsDef_790 - 1)⁻¹ * (abelianHeightsDef_790 - 1) = (1 : abelianHeightsDef_62.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨primeDef_102 1, U.artin_galois_mem_lem_482 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨primeDef_102 1, U.artin_galois_mem_lem_482 1⟩ : U.A) *
        (⟨abelianHeightsDef_62.x 1, U.matrix_linear_mem_lem_1556 1⟩ * (⟨abelianHeightsDef_62.x 1, U.matrix_linear_mem_lem_1556 1⟩ - 1)) = 1 :=
      Subtype.ext (show (abelianHeightsDef_790 * (abelianHeightsDef_790 - 1))⁻¹ * (abelianHeightsDef_790 * (abelianHeightsDef_790 - 1)) = (1 : abelianHeightsDef_62.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have matrix_linear_exists_lem_288 : (fun i => φ ⟨abelianHeightsDef_62.x i, U.matrix_linear_mem_lem_1556 i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [h_ne_zero_hyp_34, hφ1]
  have zmodDef_48 : (fun i => φ ⟨primeDef_102 i, U.artin_galois_mem_lem_482 i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨primeDef_102 0, U.artin_galois_mem_lem_482 0⟩ = (x * (x - 1))⁻¹ * x
      rw [core_arithmetic_eq_zero_lem_46]
      field_simp
    · show φ ⟨primeDef_102 1, U.artin_galois_mem_lem_482 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have h_step_hyp_36812 : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have val_fld_5668 : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 h_step_hyp_8388)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [h_step_hyp_36812, logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have h_log_height_hyp_48 : logHeight (fun i => φ ⟨abelianHeightsDef_62.x i, U.matrix_linear_mem_lem_1556 i⟩) = logHeight₁ x := by
    rw [matrix_linear_exists_lem_288]
    exact hL2
  have key := hU F hd φ
  rw [zmodDef_48, val_fld_5668, h_log_height_hyp_48] at key
  have hT := abelian_heights_le_lem_918 hx0 hx1 (fun i => φ ⟨abelianHeightsDef_62.x i, U.matrix_linear_mem_lem_1556 i⟩) h_ne_zero_hyp_34 hφ1
  have h_eq_hyp_7622 : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [h_eq_hyp_7622]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end Arithmetic2.V.WittSubspaceNs1084
