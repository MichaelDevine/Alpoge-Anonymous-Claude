module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyEq
public import Proofs.PolynomialRings.LogCotangentCoordsPolynomialRings636
public import Proofs.SchemesCurves.PolynomialRingsNs496MvpolyPolyStruct318

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial PolynomialRingsCoordsNs Arithmetic2.V.PolynomialRingsNs496

namespace ArtinGaloisNs2792
variable {t : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

variable (t) in
def mvpolyPolyDef_258 (a : Fin t) : (MvpolyPolyStruct318 t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (MvpolyPolyStruct318 t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem mvpoly_poly_eq_lem_302 (a : Fin t) :
    (mvpolyPolyDef_258 t a : MvpolyPolyStruct318 t) = algebraMap (MvPolynomial (Fin t) ℚ) (MvpolyPolyStruct318 t) (X a) := rfl

variable (t) in
def mvpolyPolyDef_1408 : Fin (t + t + 1) → MvpolyPolyStruct318 t := combinatorics_graph_eq_of_finrank_lem (mvpolyPolyDef_258 t)

variable (t) in
def mvpolyPolyProdDef_42 : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem prod_eq_lem_220 {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (mvpolyPolyProdDef_42 t l)) = (∏ i, (w i : L)) • combinatorics_graph_eq_of_finrank_lem w := by
  refine polynomial_rings_eq_lem_6752 ?_ (fun i => ?_) fun i => ?_
  · simp [mvpolyPolyProdDef_42, map_prod]
  · rw [Pi.smul_apply, polynomial_rings_eq_lem_1220, smul_eq_mul]
    simp [mvpolyPolyProdDef_42, polynomialRingsDef_636, map_prod, mul_comm]
  · rw [Pi.smul_apply, polynomial_rings_eq_lem_5932, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [mvpolyPolyProdDef_42, IsPolynomialRingsExistsPred260, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_92 {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (mvpolyPolyDef_1408 t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (combinatorics_graph_eq_of_finrank_lem w) q = 0 := by
  have hM : aeval (mvpolyPolyProdDef_42 t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (MvpolyPolyStruct318 t))).1 ?_
    have h1 := comp_aeval_apply (mvpolyPolyProdDef_42 t) (IsScalarTower.toAlgHom ℚ _ (MvpolyPolyStruct318 t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (MvpolyPolyStruct318 t) p =
        aeval (fun i => (mvpolyPolyDef_258 t i : MvpolyPolyStruct318 t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [prod_eq_lem_220, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, ← mvpolyPolyDef_1408, h, mul_zero]
  have h3 := comp_aeval_apply (mvpolyPolyProdDef_42 t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, prod_eq_lem_220, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem witt_subspace_mem_lem_476 (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (MvpolyPolyStruct318 t) p ∈
      IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_1408 t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨polynomialRingsDef_636 i, by simp [mvpolyPolyDef_1408, mvpoly_poly_eq_lem_302]⟩)

variable (t) in
theorem artin_galois_eq_lem_10544 : (forms ℚ t).IsMvpolyPolyEqZeroPred 0 (mvpolyPolyDef_1408 t) := by
  refine ⟨(polynomial_rings_iff_lem_542 (k := ℚ)).2 ⟨rfl, polynomial_rings_eq_zero_lem_320 _, polynomial_rings_exists_lem_276 _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (witt_subspace_mem_lem_476 p) (witt_subspace_mem_lem_476 q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (polynomial_rings_eq_lem_6872 P).artin_galois_ne_zero_lem_280 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
    rw [hu, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, artin_galois_eq_zero_of_mvpoly_poly_lem_92 hq h, mul_zero]

variable (t) in
def mvpolyPolyDef_436 (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (polynomialRingsDef_636 a) + X (IsPolynomialRingsExistsPred260 a) - X 0 - X 0

theorem artin_galois_eq_zero_lem_96 (a : Fin t) : (mvpolyPolyDef_436 t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem artin_galois_eq_lem_7594 {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (combinatorics_graph_eq_of_finrank_lem w) (mvpolyPolyDef_436 t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (combinatorics_graph_eq_of_finrank_lem w) (mvpolyPolyDef_436 t a) := by
    simp only [mvpolyPolyDef_436, map_add, map_sub, aeval_X, polynomial_rings_eq_lem_1220, polynomial_rings_eq_lem_5932, polynomial_rings_eq_zero_lem_320]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem artin_galois_eq_lem_1160 : (forms ℚ 2).MvpolyPolyStruct128 (MvpolyPolyStruct318 2) (mvpolyPolyDef_436 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (polynomial_rings_iff_lem_542 (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := polynomial_rings_eq_lem_168 he h0
  have hw := artin_galois_eq_lem_7594 hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : combinatorics_graph_eq_of_finrank_lem w l = 1 := by
      rcases abs_exists_lem_192 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem w))) :=
    (IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have polynomial_rings_eq_lem_3176 : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [polynomial_rings_eq_lem_3176]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (mvpolyPolyDef_258 2 i : MvpolyPolyStruct318 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (MvpolyPolyStruct318 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def artinGaloisDef_180 (a : Fin t) : Derivation ℚ (MvpolyPolyStruct318 t) (MvpolyPolyStruct318 t) :=
  (mvpolyPolyDef_258 t a : MvpolyPolyStruct318 t) • schemesCurvesDef_206 t a

theorem artin_galois_eq_lem_5828 (a : Fin t) : artinGaloisDef_180 t a (mvpolyPolyDef_258 t a) = mvpolyPolyDef_258 t a := by
  rw [artinGaloisDef_180, Derivation.smul_apply, mvpoly_poly_eq_lem_302, mvpoly_poly_eq_lem_2206, if_pos rfl, smul_eq_mul, mul_one]

theorem artin_galois_eq_lem_1018 (a : Fin t) :
    artinGaloisDef_180 t a (mvpolyPolyDef_258 t a : MvpolyPolyStruct318 t)⁻¹ = -(mvpolyPolyDef_258 t a : MvpolyPolyStruct318 t)⁻¹ := by
  have h0 := (mvpolyPolyDef_258 t a).ne_zero
  rw [Derivation.leibniz_inv, artin_galois_eq_lem_5828, smul_eq_mul]
  field_simp

theorem artin_galois_mem_lem_1170 (a a' : Fin t) :
    (forms ℚ t).value_2 a' 0 (mvpolyPolyDef_1408 t) (artinGaloisDef_180 t a) ∈ (algebraMap ℚ (MvpolyPolyStruct318 t)).range := by
  rw [mvpolyPolyDef_1408, artin_galois_eq_lem_8130, artinGaloisDef_180, Derivation.smul_apply]
  simp only [mvpoly_poly_eq_lem_302, mvpoly_poly_eq_lem_2206, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← mvpoly_poly_eq_lem_302, inv_mul_cancel₀ (mvpolyPolyDef_258 t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem val_exists_lem_146 {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have h_abs_hyp_36 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := h_abs_hyp_36 c₀ f (coeff_ne_zero_of_val_lem 0)
  have h1 := h_abs_hyp_36 c₁ (D f) (coeff_ne_zero_of_val_lem 1)
  have h2 := h_abs_hyp_36 c₂ (D (D f)) (coeff_ne_zero_of_val_lem 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem core_arithmetic_le_of_prime_lem_10 (O : ValuationSubring (MvpolyPolyStruct318 t)) (hO : ∀ c : ℚ, algebraMap ℚ (MvpolyPolyStruct318 t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = polynomialRingsDef_636 a ∨ b = IsPolynomialRingsExistsPred260 a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (artinGaloisDef_180 t a)).foldr (fun D g => D g)
      (aeval (fun l => mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t b) (mvpolyPolyDef_436 t a))) := by
  set P := (mvpolyPolyDef_258 t a : MvpolyPolyStruct318 t)
  have hP0 : P ≠ 0 := (mvpolyPolyDef_258 t a).ne_zero
  have hP : artinGaloisDef_180 t a P = P := artin_galois_eq_lem_5828 a
  have hQ : artinGaloisDef_180 t a P⁻¹ = -P⁻¹ := artin_galois_eq_lem_1018 a
  have hf : aeval (fun l => mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t b) (mvpolyPolyDef_436 t a) =
      P / mvpolyPolyDef_1408 t b + P⁻¹ / mvpolyPolyDef_1408 t b - 1 / mvpolyPolyDef_1408 t b - 1 / mvpolyPolyDef_1408 t b := by
    simp only [mvpolyPolyDef_436, map_add, map_sub, aeval_X, mvpolyPolyDef_1408, polynomial_rings_eq_lem_1220, polynomial_rings_eq_lem_5932, polynomial_rings_eq_zero_lem_320]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t 0) (mvpolyPolyDef_436 t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, mvpolyPolyDef_1408, polynomial_rings_eq_zero_lem_320, div_one, div_one, div_one]
    rw [hf']
    refine val_exists_lem_146 O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t (polynomialRingsDef_636 a)) (mvpolyPolyDef_436 t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, mvpolyPolyDef_1408, polynomial_rings_eq_lem_1220, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine val_exists_lem_146 O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => mvpolyPolyDef_1408 t l / mvpolyPolyDef_1408 t (IsPolynomialRingsExistsPred260 a)) (mvpolyPolyDef_436 t a) =
        P * P + 1 - P - P := by
      rw [hf, mvpolyPolyDef_1408, polynomial_rings_eq_lem_5932, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine val_exists_lem_146 O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem artin_galois_exists_lem_614 [NeZero t] : (forms ℚ t).IsMvpolyPolyValExistsPred4 0 (mvpolyPolyDef_1408 t) (mvpolyPolyDef_436 t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = polynomialRingsDef_636 a ∨ b = IsPolynomialRingsExistsPred260 a := by
    rcases abs_exists_lem_192 b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := core_arithmetic_le_of_prime_lem_10 O hO a hb
  exact ⟨a, List.replicate n (artinGaloisDef_180 t a), fun D hD a' => (List.eq_of_mem_replicate hD) ▸ artin_galois_mem_lem_1170 a a', hn⟩

end ArtinGaloisNs2792

open ArtinGaloisNs2792 in
theorem artin_galois_prop_lem_992 : ∃ ξ : Fin (2 + 2 + 1) → MvpolyPolyStruct318 2, (forms ℚ 2).IsMvpolyPolyEqZeroPred 0 ξ ∧
    (∀ a, (mvpolyPolyDef_436 2 a).IsHomogeneous 1) ∧ (forms ℚ 2).MvpolyPolyStruct128 (MvpolyPolyStruct318 2) (mvpolyPolyDef_436 2) ∧
    (forms ℚ 2).IsMvpolyPolyValExistsPred4 0 ξ (mvpolyPolyDef_436 2) :=
  ⟨mvpolyPolyDef_1408 2, artin_galois_eq_lem_10544 2, artin_galois_eq_zero_lem_96, artin_galois_eq_lem_1160, artin_galois_exists_lem_614⟩

end Corollaries.LogCotangent
