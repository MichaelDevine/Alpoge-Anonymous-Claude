import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714MatrixLinearStruct10
import Proofs.ArtinGalois.CoreArithmeticNs3310ArtinGalois1528
import Proofs.ArtinGalois.ArtinGaloisGenNsGenPolynomialRings142
import Proofs.PolynomialRings.PolynomialRingsNs576PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs116CoreArithmeticEqPart4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.G

open PolynomialRingsNs360 TensorLiouvilleNs66 MvPolynomial ArtinGaloisNs2896.MatrixLinearNs1980 TensorLiouvilleNs66.Z.CoreArithmeticNs3310
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

theorem IsValIffPred12 {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), ⇑D' = ⇑D ∧ (∀ u, u ∈ C ↔ D u = 0) ∧ IsAlgClosed C ∧
      ∀ u, IsAlgebraic C u → D u = 0 := by
  let C : IntermediateField ℚ ℂ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a * b) = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a + b) = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap (⟨_, k.algebraMap_mem r⟩ : k)
      inv_mem' := fun a (ha : D a = 0) => show D a⁻¹ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  let D' : Derivation C ℂ ℂ := Derivation.mk' ⟨⟨D, D.map_add⟩, fun c u => by
    show D ((c : ℂ) * u) = (c : ℂ) * D u
    rw [D.leibniz, show D c = 0 from c.2]; simp⟩ fun a b => D.leibniz a b
  have ha : ∀ u, IsAlgebraic C u → D u = 0 := fun u hu => by
    have h1 := D'.map_aeval (minpoly C u) u
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      ((minpoly.irreducible hu.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨C, D', rfl, fun _ => Iff.rfl, IsAlgClosed.of_exists_root _ fun p _ hp => ?_, ha⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (Polynomial.degree_pos_of_irreducible hp).ne'
  refine ⟨⟨z, ha z ⟨p, hp.ne_zero, hz⟩⟩, (algebraMap C ℂ).injective ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  exact hz

theorem card_le_lem_1190 (rat : MvpolyPolyAnalyticStruct4) {C : IntermediateField ℚ ℂ} (D : Derivation C ℂ ℂ) [IsAlgClosed C] (hC : ∀ u, D u = 0 → u ∈ C)
    {ι : Type} [Fintype ι] [Nonempty ι] (t P Q R : ι → ℂ) (h : ∀ i, D (t i) ≠ 0 ∧ IsArtinGaloisEqPred166 D (t i) (P i) (Q i) (R i))
    (hn : ∀ i k, i ≠ k → ∀ N, ¬ IsPolynomialRingsExistsPred266 N (mvpolyPolyDef_302 Q R i) (mvpolyPolyDef_302 Q R k)) :
    Fintype.card ι + 1 ≤ mvpolyPolyIdealDef_142 C t + mvpolyPolyIdealDef_142 C (mvpolyPolyDef_302 Q R) := by
  rcases TensorLiouvilleNs66.CoreArithmeticNs116.core_arithmetic_eq_lem_15910 C ℂ D (fun f hf => ⟨⟨f, hC f hf⟩, rfl⟩) ι t P Q R (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) with h1 | ⟨i, k, hik, h1, h2⟩
  · rw [← PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738, ← PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738] at h1
    exact_mod_cast h1
  obtain ⟨H, H0, CombinatoricsGraphNs186⟩ := TensorLiouvilleNs66.Z.ArtinGaloisGenNs.mvpoly_poly_ne_zero_lem_118 _ _ h1
  obtain ⟨G, MatrixLinearNs1222, CombinatoricsGraphNs1094⟩ := TensorLiouvilleNs66.Z.ArtinGaloisGenNs.mvpoly_poly_ne_zero_lem_118 _ _ h2
  have e : ∀ f : ι → ℂ, f ∘ ![i, k] = ![f i, f k] := fun f => funext fun j => by fin_cases j <;> rfl
  obtain ⟨N, -, hN⟩ := rat C D (t ∘ ![i, k]) (P ∘ ![i, k]) (Q ∘ ![i, k]) (R ∘ ![i, k]) H G (fun j => h _) H0 MatrixLinearNs1222
    (by rwa [e]) (by rw [← e] at CombinatoricsGraphNs1094; exact CombinatoricsGraphNs1094)
  exact (hn i k hik N hN).elim

theorem artin_galois_iff_lem_376 {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) {t P Q R : ℂ} (h : IsArtinGaloisEqPred166 D t P Q R) :
    D (1728 * Q ^ 3 / (Q ^ 3 - R ^ 2)) = 0 ↔ D t = 0 := by
  obtain ⟨h0, -, hQ, hR⟩ := h
  have hd := sub_ne_zero.2 h0
  have e := div_mul_cancel₀ (1728 * Q ^ 3) hd
  generalize 1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = x at e ⊢
  have c : D 1728 = 0 := by exact_mod_cast D.map_natCast 1728
  have e' := congrArg D (show x * (Q * Q * Q - R * R) = 1728 * (Q * Q * Q) by linear_combination e)
  simp only [D.leibniz, map_sub, smul_eq_mul, c, hQ, hR] at e'
  have key : D x * (Q ^ 3 - R ^ 2) = -20736 * Q ^ 2 * R * D t := by linear_combination e' - 12 * P * D t * e
  refine ⟨fun hx => by_contra fun ht => ?_, fun ht => (mul_eq_zero.1 (by rw [key, ht, mul_zero])).resolve_right hd⟩
  rw [hx, zero_mul] at key
  have q0 : Q ≠ 0 := fun q => by
    rw [q, map_zero] at hQ
    have : R = 0 := by have := (mul_eq_zero.1 hQ.symm).resolve_left ht; linear_combination (-1 / 4) * this
    exact h0 (by rw [q, this]; ring)
  have abelianHeightsDef_526 : R ≠ 0 := fun r => by
    rw [r, map_zero] at hR
    exact pow_ne_zero 2 q0 (by have := (mul_eq_zero.1 hR.symm).resolve_left ht; linear_combination (-1 / 6) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 q0)) abelianHeightsDef_526) ht key.symm

theorem artin_galois_mem_of_poly_coeff_lem_4 {C : IntermediateField ℚ ℂ} {S : Set ℂ} {p : Polynomial ℂ} {u : ℂ} (h0 : p ≠ 0)
    (hc : ∀ d, p.coeff d ∈ IsArtinGaloisIffPred24 C S) (hu : p.eval u = 0) : u ∈ IsArtinGaloisIffPred24 C S := by
  let L := algebraicClosure (IntermediateField.adjoin C S) ℂ
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L ℂ) p).2
    fun d => ⟨⟨_, mem_algebraicClosure_iff.2 (artin_galois_iff_lem_126.1 (hc d))⟩, rfl⟩)
  exact artin_galois_iff_lem_126.2 (IsAlgebraic.restrictScalars _ (S := L)
    ⟨q, fun h => h0 (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at hu⟩)

theorem card_exists_lem_120 {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T : Finset (Fin n)) :
    ∃ I ⊆ T, I.card = mvpolyPolyIdealDef_142 k (fun i : T => x i) ∧ AlgebraicIndependent k (fun i : I => x i) ∧
      ∀ a ∈ T, x a ∈ IsArtinGaloisIffPred24 k (x '' (I : Set (Fin n))) := by
  obtain ⟨I, h1, h2, h3⟩ := R.MatrixLinearStruct10 (k := k) fun i : T => x i
  have hm : ∀ i : I.map (Function.Embedding.subtype _), ∃ j : I, j.1.1 = i.1 := fun i =>
    (Finset.mem_map.1 i.2).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩
  choose f hf using hm
  refine ⟨I.map (Function.Embedding.subtype _), fun i hi => (Finset.mem_map.1 hi).elim fun j e => e.2 ▸ j.2,
    (Finset.card_map _).trans h1, ?_, fun a ha => artin_galois_le_lem_1554 ?_ (artin_galois_iff_lem_126.2 (h3 ⟨a, ha⟩))⟩
  · have := h2.comp f fun i i' e => Subtype.ext (by rw [← hf i, ← hf i', e])
    rwa [show (fun i : I => x i.1.1) ∘ f = fun i => x i.1 from funext fun i => congrArg x (hf i)] at this
  · rintro _ ⟨j, rfl⟩
    exact artin_galois_le_lem_2944 _ ⟨j.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ j.2), rfl⟩

theorem matrix_linear_prop_of_matrix_lem (rat : MvpolyPolyAnalyticStruct4) {n : ℕ} (linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ) (card_le_of_mvpoly_poly_lem_20 : Countable linear_recurrence_eq_lem_486) (hq : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_486)
    (D : Derivation linear_recurrence_eq_lem_486 ℂ ℂ) (t P Q R : Fin n → ℂ) (g : Fin n → Fin 2 → Fin 2 → ℂ) (s c : ℂ) (T CoreArithmeticNs782 : Finset (Fin n))
    (a : Fin n → Fin n) (H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ)) (a1 : ∀ i ∈ CoreArithmeticNs782, a i = i)
    (a2 : ∀ i, i ∉ CoreArithmeticNs782 → a i ∈ T) (coeff_ne_zero_of_val_lem : ∃ i, D (t i) ≠ 0) (hR : ∀ i, IsArtinGaloisEqPred166 D (t i) (P i) (Q i) (R i)) (c1 : c ∈ linear_recurrence_eq_lem_486)
    (c0 : c ≠ 0) (hH : ∀ i r r' d e, ((H i r r').coeff d).coeff e ∈ linear_recurrence_eq_lem_486)
    (hg : ∀ i r r', (H i r r').map (Polynomial.evalRingHom s) ≠ 0 ∧ (H i r r').evalEval s (g i r r') = 0)
    (hd : ∀ i, g i 0 0 * g i 1 1 - g i 0 1 * g i 1 0 ≠ 0) (hc : ∀ i ∈ CoreArithmeticNs782, g i 1 0 ≠ 0)
    (hm : ∀ i, g i 0 0 * (c * t (a i)) + g i 0 1 - c * t i * (g i 1 0 * (c * t (a i)) + g i 1 1) = 0) :
    ∃ (k : IntermediateField ℚ ℂ) (J T1 I : Finset (Fin n)), linear_recurrence_eq_lem_486 ≤ k ∧ MatrixLinearProductsNs k (mvpolyPolyDef_302 Q R) J T1 I ∧
      T1.card + ((J \ CoreArithmeticNs782).image a).card ≤ I.card + T.card := by
  classical
  obtain ⟨C, D', coreArithmeticDef_430, polynomialRingsDef_1172, ac, hC⟩ := IsValIffPred12 D
  have h_le_hyp_11936 : linear_recurrence_eq_lem_486 ≤ C := fun u hu => (polynomialRingsDef_1172 u).2 (D.map_algebraMap (⟨u, hu⟩ : linear_recurrence_eq_lem_486))
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : Finset (Fin n), ∀ i, i ∈ J ↔ D (t i) = 0 := ⟨Finset.univ.filter fun i => D (t i) = 0, by simp⟩
  have hx : ∀ i, D (mvpolyPolyDef_302 Q R i) = 0 ↔ i ∈ J := fun i => (artin_galois_iff_lem_376 D (hR i)).trans (matrix_eq_zero_lem_168 i).symm
  obtain ⟨T1, t1, t2, matrix_linear_le_lem_2088⟩ := TensorLiouvilleNs66.Z.ArtinGaloisGenNs.matrix_linear_prop_of_prime_lem_22 Jᶜ (fun i k => ∃ N, IsPolynomialRingsExistsPred266 N (mvpolyPolyDef_302 Q R i) (mvpolyPolyDef_302 Q R k))
    (fun i k ⟨N, h⟩ => ⟨N, PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ h⟩) fun i => ⟨1, artin_galois_eq_lem_7038 _⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496, -⟩ := matrix_linear_le_lem_2088 i0 (Finset.mem_compl.2 (mt (matrix_eq_zero_lem_168 i0).1 matrix_linear_eq_zero_lem_1390))
  have : Nonempty T1 := ⟨⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩⟩
  have h1 := card_le_lem_1190 rat D' (fun u hu => (polynomialRingsDef_1172 u).2 (coreArithmeticDef_430 ▸ hu)) (fun i : T1 => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
    (fun i => by rw [coreArithmeticDef_430]; exact ⟨mt (matrix_eq_zero_lem_168 i).2 (Finset.mem_compl.1 (t1 i.2)), hR i⟩)
    fun i k hik N hN => t2 i i.2 k k.2 (fun e => hik (Subtype.ext e)) ⟨N, hN⟩
  change _ ≤ _ + mvpolyPolyIdealDef_142 C fun i : T1 => mvpolyPolyDef_302 Q R i at h1
  generalize mvpolyPolyDef_302 Q R = x at *
  let k := IntermediateField.adjoin ℚ ((linear_recurrence_eq_lem_486 : Set ℂ) ∪ x '' (J : Set (Fin n)))
  have h_le_hyp_13814 : linear_recurrence_eq_lem_486 ≤ k := fun u hu => IntermediateField.subset_adjoin _ _ (Or.inl hu)
  have artinGaloisDef_1474 : ∀ i ∈ J, x i ∈ k := fun i hi => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi, rfl⟩)
  have polynomial_rings_eq_lem_5520 : k ≤ C := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (h | ⟨i, hi, rfl⟩)
    exacts [h_le_hyp_11936 h, (polynomialRingsDef_1172 _).2 ((hx i).2 hi)])
  have hmem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i) := fun i => ⟨fun h => isAlgebraic_algebraMap (⟨x i, artinGaloisDef_1474 i h⟩ : k),
    fun h => (hx i).1 (hC _ (artin_galois_prop_lem_2398 k C polynomial_rings_eq_lem_5520 h))⟩
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := card_exists_lem_120 k x T1
  have h2 : mvpolyPolyIdealDef_142 C (fun i : T1 => x i) ≤ I.card := by
    let : Algebra k C := (IntermediateField.inclusion polynomial_rings_eq_lem_5520).toAlgebra
    have : IsScalarTower k C ℂ := .of_algebraMap_eq fun _ => rfl
    have := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_6276 k C ℂ (Set.range fun i : T1 => x i)
    rw [← PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738, ← PolynomialRingsNs1492.MatrixLinearNs1854.artin_galois_eq_lem_4738, ← core_arithmetic_le_lem_2850] at this
    exact_mod_cast this
  have hsub : (J \ CoreArithmeticNs782).image a ⊆ T := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact a2 i (Finset.mem_sdiff.1 hi).2
  have h3 : mvpolyPolyIdealDef_142 C (fun i : T1 => t i) ≤ Fintype.card (Option ↥(T \ (J \ CoreArithmeticNs782).image a)) := by
    let gen : Option ↥(T \ (J \ CoreArithmeticNs782).image a) → ℂ := fun o => o.elim s fun b => t b
    have contDef_50 : ∀ o, gen o ∈ IsArtinGaloisIffPred24 C (Set.range gen) := fun o => artin_galois_le_lem_2944 _ ⟨o, rfl⟩
    have tensorPower : ∀ u, u ^ 2 ∈ IsArtinGaloisIffPred24 C (Set.range gen) → u ∈ IsArtinGaloisIffPred24 C (Set.range gen) := fun u => artin_galois_ne_zero_lem_396 two_pos
    have CoreArithmeticNs2082 : ∀ u ∈ C, u ∈ IsArtinGaloisIffPred24 C (Set.range gen) := fun u hu => (IsArtinGaloisIffPred24 C _).algebraMap_mem ⟨u, hu⟩
    have gg : ∀ i r r', g i r r' ∈ IsArtinGaloisIffPred24 C (Set.range gen) := fun i r r' => artin_galois_mem_of_poly_coeff_lem_4 (hg i r r').1 (fun d => by
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      exact sum_mem fun e _ => mul_mem (CoreArithmeticNs2082 _ (h_le_hyp_11936 (hH i r r' d e))) (pow_mem (contDef_50 none) _))
      ((Polynomial.map_evalRingHom_eval _ _ _).trans (hg i r r').2)
    refine card_le_lem_836 _ gen fun i => ?_
    generalize IsArtinGaloisIffPred24 C (Set.range gen) = L at *
    have artinGaloisDef_1328 := CoreArithmeticNs2082 c (h_le_hyp_11936 c1)
    have MatrixLinearSizeNs : ∀ u, c * u ∈ L → u ∈ L := fun u h => artin_galois_mem_lem_870 h artinGaloisDef_1328 c0 (mul_comm _ _)
    have hT : ∀ b ∈ T, c * t b ∈ L := fun b hb => by
      by_cases h : b ∈ (J \ CoreArithmeticNs782).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have z := mul_mem artinGaloisDef_1328 (CoreArithmeticNs2082 _ ((polynomialRingsDef_1172 _).2 ((matrix_eq_zero_lem_168 i).1 (Finset.mem_sdiff.1 hi).1)))
        refine artin_galois_mem_lem_870 (sub_mem (mul_mem z (gg i 1 1)) (gg i 0 1)) (sub_mem (gg i 0 0) (mul_mem z (gg i 1 0)))
          (fun h0 => hd i ?_) (by linear_combination hm i)
        linear_combination (g i 1 1 + g i 1 0 * (c * t (a i))) * h0 - g i 1 0 * hm i
      · exact mul_mem artinGaloisDef_1328 (contDef_50 (some ⟨b, Finset.mem_sdiff.2 ⟨hb, h⟩⟩))
    refine MatrixLinearSizeNs _ ?_
    obtain ⟨i, -⟩ := i
    have m := hm i
    by_cases hi : i ∈ CoreArithmeticNs782
    · rw [a1 i hi] at m
      have w := sub_mem (gg i 1 1) (gg i 0 0)
      have v := add_mem (gg i 1 0) (gg i 1 0)
      have := tensorPower (c * t i * (g i 1 0 + g i 1 0) + (g i 1 1 - g i 0 0)) (by
        convert add_mem (mul_mem w w) (mul_mem v (add_mem (gg i 0 1) (gg i 0 1))) using 1
        linear_combination (-4 * g i 1 0) * m)
      exact artin_galois_mem_lem_870 (sub_mem this w) v (fun h0 => hc i hi (by linear_combination (1 / 2) * h0)) (by ring)
    · have z := hT _ (a2 i hi)
      refine artin_galois_mem_lem_870 (add_mem (mul_mem (gg i 0 0) z) (gg i 0 1)) (add_mem (mul_mem (gg i 1 0) z) (gg i 1 1))
        (fun h0 => hd i ?_) (by linear_combination -m)
      linear_combination (g i 0 0 - g i 1 0 * (c * t i)) * h0 - g i 1 0 * m
  rw [Fintype.card_option, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at h3
  rw [Fintype.card_coe] at h1
  have h4 := Finset.card_le_card hsub
  refine ⟨k, J, T1, I, h_le_hyp_13814, ⟨ArtinGaloisNs1714.R.mvpoly_poly_card_iff_lem_2 ((Set.countable_coe_iff.1 card_le_of_mvpoly_poly_lem_20).union (J.finite_toSet.image x).countable),
    hq.trans h_le_hyp_13814, hmem, core_arithmetic_le_lem_4728, Finset.card_pos.1 (core_arithmetic_le_lem_2850 ▸ artin_galois_lt_lem_118 _ (i := ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩)
      (mt (hmem matrix_linear_eq_lem_4104).2 (Finset.mem_compl.1 (t1 polynomial_rings_eq_lem_496)))), core_arithmetic_le_lem_3670, fun i => ?_, fun i hi => matrix_linear_le_lem_2088 i (Finset.mem_compl.2 hi)⟩, by omega⟩
  by_cases hi : i ∈ J
  · exact ((hmem i).1 hi).tower_top _
  obtain ⟨b, hb, N, hN⟩ := matrix_linear_le_lem_2088 i (Finset.mem_compl.2 hi)
  exact artin_galois_iff_lem_126.1 (artin_galois_le_lem_1554 (Set.singleton_subset_iff.2 (core_arithmetic_le_lem_3792 b hb)) (artin_galois_iff_lem_126.2 (TensorLiouvilleNs66.Z.ArtinGaloisGenNs.artin_galois_prop_lem_822 k (hq.trans h_le_hyp_13814) _ _
    (TensorLiouvilleNs66.Z.PolynomialRingsNs576.abs_eq_lem_1466 N _ _ (PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ hN)))))

end ArtinGaloisNs1714.G
