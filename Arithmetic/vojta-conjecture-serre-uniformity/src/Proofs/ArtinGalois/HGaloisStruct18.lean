module
public import Proofs.MatrixLinear.HPrimeZmodExists
public import Proofs.ArtinGalois.FMatrixMatrix14
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.WittSubspace.CorollariesAbelianHeightsEq

@[expose] public section

open Corollaries UpperHalfPlane Matrix Module NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.H

theorem GaloisStruct18 {T : Set ℂ} (f : T.Finite) (h : ∀ z ∈ T, IsIntegral ℚ z) : ∃ (L : Type) (_ : Field L)
    (_ : NumberField L) (_ : IsGalois ℚ L) (ι : L →+* ℂ), ∀ z ∈ T, z ∈ ι.fieldRange := by
  lift T to Finset ℂ using f
  have := IntermediateField.adjoin_rootSet_isSplittingField (K := ℚ) (L := ℂ) (p := ∏ z ∈ T, minpoly ℚ z)
    (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ)) (∏ z ∈ T, minpoly ℚ z)
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ)) (∏ z ∈ T, minpoly ℚ z)
  exact ⟨IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ), _, {}, {}, algebraMap _ ℂ, fun z hz =>
    ⟨⟨z, IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨Finset.prod_ne_zero_iff.2 fun y k => minpoly.ne_zero (h y k),
      by rw [map_prod]; exact Finset.prod_eq_zero hz (minpoly.aeval _ _)⟩)⟩, rfl⟩⟩

theorem val_le_of_prime_spectrum_lem_36 (S : CoreArithmeticNs82) {P : MatrixLinearNs718} (h : IsIntegral ℚ P.c₄) {N : ℕ} (n : 1 < N) {a} (ha : a ≠ 0) : IsIntegral ℚ (P.x N a) := by
  have : P.x N a ∈ (integralClosure (Subring.closure ((integralClosure ℚ ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 fun V => (S V.1 N P n (V.2 (show IsIntegral ℚ _ by
      simpa using isIntegral_algebraMap (A := ℂ) (x := (6 * N : ℚ)⁻¹))) (V.2 h) a ha).1
  rw [Subring.closure_eq] at this
  exact isIntegral_trans (A := integralClosure ℚ ℂ) _ this

theorem artin_galois_eq_lem_4452 (N : ℕ) [NeZero N] : IsPrimitiveRoot (zmodDef_408 N) N := by
  have := ZMod.stdAddChar_coe (N := N) 1
  rw [Int.cast_one, Int.cast_one, mul_one] at this
  rw [zmodDef_408, this]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem artin_galois_eq_of_zmod_lem_4 {O : ValuationSubring ℂ} {N : ℕ} [NeZero N] (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) {k : ZMod N}
    (h : zmodDef_408 N ^ k.val - zmodDef_408 N ∈ O.nonunits) : k = 1 := by
  have r := artin_galois_eq_lem_4452 N
  have z := r.ne_zero (NeZero.ne N)
  have := Fact.mk n
  have := core_arithmetic_ne_zero_lem_206 (z := zmodDef_408 N ^ k.val / zmodDef_408 N) (n := N) (O := O) (by
    convert mul_mem o (natCast_mem O 6) using 1
    field_simp; simp) (NeZero.ne N) (by rw [div_pow, pow_right_comm, r.pow_eq_one]; simp) (by
    convert val_mem_lem_20 (a := (zmodDef_408 N)⁻¹) ((O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le
      (NeZero.ne N)).1 (by rw [← map_pow, r.inv.pow_eq_one, map_one])).le) h using 1
    field_simp)
  exact ZMod.val_injective N ((r.pow_inj (ZMod.val_lt k) n (by rwa [pow_one, ← div_eq_one_iff_eq z])).trans
    (ZMod.val_one N).symm)

theorem artinGaloisDef_50 {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (h2 : v 2 = 1) (h3 : v 3 = 1)
    {a b : L} (ha : v a ≤ 1) (e : a ^ 3 - 1728 = b ^ 2) : v b ≤ 1 ∧ ∃ c : Prop, ∀ a' b', a' ^ 3 - 1728 = b' ^ 2 →
      v (a' - a) < 1 → v (b' - b) < 1 → v (a' - a) ≤ v (if c then a' - a else b' - b) ∧
        v (b' - b) ≤ v (if c then a' - a else b' - b) := by
  have n : v 1728 = 1 := by rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num]; simp [h2, h3]
  have hb : v b ≤ 1 := (pow_le_one_iff two_ne_zero).1 (by
    rw [← map_pow, ← e]; exact v.map_sub_le (by rw [map_pow]; exact pow_le_one' ha _) n.le)
  refine ⟨hb, v b = 1, fun a' b' e' x y => ?_⟩
  have k := congrArg v (show (a' - a) * (3 * a ^ 2 + (a' - a) * (a' - a + 3 * a)) = (b' - b) * (2 * b + (b' - b)) by
    linear_combination e' - e)
  have s : v ((a' - a) * (a' - a + 3 * a)) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le x (v.map_add_le x.le (by simp [h3, ha]))
  rw [map_mul, map_mul] at k
  split_ifs with c
  · rw [v.map_add_eq_of_lt_left (x := 2 * b) (by simpa [h2, c]), map_mul, h2, c, mul_one, mul_one] at k
    exact ⟨le_rfl, k ▸ mul_le_of_le_one_right' (v.map_add_le (by simpa [h3] using pow_le_one' ha 2) s.le)⟩
  · have : v a = 1 := ha.antisymm (not_lt.1 fun l => n.not_lt (by
      rw [show (1728 : L) = a ^ 3 - b ^ 2 by linear_combination -e]
      exact v.map_sub_lt (by simpa using pow_lt_one' l three_ne_zero) (by simpa using pow_lt_one' (hb.lt_of_ne c) two_ne_zero)))
    rw [v.map_add_eq_of_lt_left (x := 3 * a ^ 2) (by simpa [h3, this] using s), map_mul, map_pow, h3, this,
      one_pow, mul_one, mul_one] at k
    exact ⟨k ▸ mul_le_of_le_one_right' (v.map_add_le (by simp [h2, hb]) y.le), le_rfl⟩

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x : L}

theorem matrix_linear_eq_lem_226 (h : x ≠ 0) : w.valuation L x = WithZero.exp (-valPrimeSpectrumDef_6 w x) := by
  rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log (by simpa)]
theorem val_eq_zero_lem_16 : 0 ≤ valPrimeSpectrumDef_6 w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, valPrimeSpectrumDef_6]
  rw [matrix_linear_eq_lem_226 h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
theorem val_lt_lem_2 (h : x ≠ 0) (k : w.valuation L x < 1) : 1 ≤ valPrimeSpectrumDef_6 w x := by
  rwa [matrix_linear_eq_lem_226 h, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at k
theorem val_eq_lem_368 (n : ℕ) : w.valuation L n ≤ 1 := by simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem sum_mem_of_prime_spectrum_supp_lem {α : Type} (s : Finset α) {b : α → HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ a ∈ s, (b a).support.Finite) :
    card_le_lem_14 (fun w => ∑ a ∈ s, b a w) = ∑ a ∈ s, card_le_lem_14 (b a) := by
  simp only [card_le_lem_14, Finset.sum_mul, ← Finset.sum_div]
  rw [finsum_sum_comm _ _ fun a k => (h a k).subset (Function.support_mul_subset_left _ _)]
theorem prime_spectrum_supp_eq_lem (c : ℝ) (b : HeightOneSpectrum (𝓞 L) → ℝ) : card_le_lem_14 (fun w => c * b w) = c * card_le_lem_14 b := by
  simp only [card_le_lem_14, mul_assoc, ← mul_finsum, mul_div_assoc]
theorem artin_galois_eq_of_prime_spectrum_supp_lem {a b : HeightOneSpectrum (𝓞 L) → ℝ} (h : a.support.Finite) (k : b.support.Finite) :
    card_le_lem_14 (fun w => a w + b w) = card_le_lem_14 a + card_le_lem_14 b := by
  simpa using sum_mem_of_prime_spectrum_supp_lem Finset.univ (b := ![a, b]) (by simp [h, k])

def CoreArithmeticNs96 {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (σ ρ : ℂ ≃+* ℂ) (P Q : MatrixLinearNs718) (φ B : matrixZmodDef_32 p)
    (X : MatrixLinearNs2774) : Prop :=
  (Q = P → ConvexMeasureFixedNs σ P.τ φ) ∧ (ConvexMeasureFixedNs (σ.trans ρ.symm) P.τ φ → (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆) → ∃ (g : SL(2, ℤ)) (R : MatrixLinearNs718),
    R.τ = g • P.τ ∧ R.c₄ = P.c₄ ∧ R.c₆ = P.c₆ ∧ (∀ a, a ≠ 0 → TensorLiouvilleNs68 ι w 1 (R.x p a) (Q.x p a)) ∧
      zmodZmodDef p g.1 ∈ ConvexMeasureNs1540 φ B X P.τ Q.τ)

theorem matrix_linear_eq_lem_192 (S : CoreArithmeticNs82) (C : ArtinGaloisNs4) (I : IsDetExistsPred22) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {P Q : MatrixLinearNs718} {φ B : matrixZmodDef_32 p} {X : MatrixLinearNs2774}
    (c : IsCardLePred12 p P.τ) (cm : WithoutComplexMultiplication P.τ) (pr : CoreArithmeticNs3616 X P.τ Q.τ → MatrixLinearNs120 X) {ι : L →+* ℂ} {O : ValuationSubring ℂ}
    (o : ∀ x, (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1))
    (g : w.valuation L (6 * p) = 1) (co : P.c₄ ∈ O) {q : ℕ} [Fact q.Prime] (core_arithmetic_exists_lem_182 : 2 < q) (witt_subspace_eq_lem_336 : w.valuation L q = 1)
    (hq : CoreArithmeticNs3616 X P.τ Q.τ → ¬(p : ℤ) ∣ X.det → X.det = 1 ∨ ¬IsSquare (X.det : ZMod q))
    (m : ∀ N ∈ ({p, p * q} : Set ℕ), ∀ [NeZero N], zmodDef_408 N ∈ ι.fieldRange ∧ ∀ a, a ≠ 0 → P.x N a ∈ ι.fieldRange)
    {s : L ≃ₐ[ℚ] L} (i : IsCoreArithmeticLePred428 w s) {σ ρ : ℂ ≃+* ℂ} (e : ∀ x, σ (ι x) = ι (s x)) (h : MatrixLinearNs100 ρ P Q p B)
    (h4 : σ P.c₄ = Q.c₄) (core_arithmetic_eq_lem_23628 : σ P.c₆ = Q.c₆) :
    CoreArithmeticNs96 ι w σ ρ P Q φ B X := by
  have p1 : 1 < p := by omega
  have n1 : 1 < p * q := one_lt_mul'' p1 (by omega)
  have matrix_linear_le_lem_2040 : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p)⁻¹).1.2 (by rw [map_inv₀, g, inv_one])
  have polynomial_rings_le_lem_1078 : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O := by
    simpa [map_ofNat, mul_assoc] using (o (6 * p * q)⁻¹).1.2 (by rw [map_inv₀, map_mul, g, witt_subspace_eq_lem_336, mul_one, inv_one])
  have k : ∀ z ∈ ι.fieldRange, z ∈ O → σ z - z ∈ O.nonunits ∧ σ (σ z) - z ∈ O.nonunits := by
    rintro _ ⟨y, rfl⟩ a
    have a1 := i y ((o y).1.1 a)
    have a2 := i (s y) (by simpa using Valuation.map_add_le _ a1.le ((o y).1.1 a))
    simp only [e, ← map_sub, (o _).2]
    exact ⟨a1, by simpa using Valuation.map_add_lt _ a2 a1⟩
  have r : ∀ N ∈ ({p, p * q} : Set ℕ), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → IsCoreArithmeticIffPred42 O σ P N ∧ IsCoreArithmeticIffPred42 O (σ.trans σ) P N ∧
      ∃ M, MatrixLinearNs100 σ P Q N M ∧ M.det = 1 := fun N a n o => by
    have : NeZero N := ⟨by omega⟩
    have t := fun v core_arithmetic_eq_lem_15176 => k _ ((m N a).2 v core_arithmetic_eq_lem_15176) (S O N P n o co v core_arithmetic_eq_lem_15176).1
    obtain ⟨M, b⟩ := ((C σ P).2 Q cm h4 core_arithmetic_eq_lem_23628).2 N n
    exact ⟨fun v core_arithmetic_eq_lem_15176 => (t v core_arithmetic_eq_lem_15176).1, fun v core_arithmetic_eq_lem_15176 => (t v core_arithmetic_eq_lem_15176).2, M,
      ⟨b.1, artin_galois_eq_of_zmod_lem_4 n o (b.2 ▸ (k _ (m N a).1 ((O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le
        (NeZero.ne N)).1 (by rw [← map_pow, (artin_galois_eq_lem_4452 N).pow_eq_one, map_one])).le)).1)⟩⟩
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, M, a1, a2⟩ := r p (by simp) p1 matrix_linear_le_lem_2040
  obtain ⟨-, core_arithmetic_le_lem_3670, M', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := r _ (by simp) n1 polynomial_rings_le_lem_1078
  refine ⟨?_, fun fx ne => ?_⟩
  · rintro rfl
    exact ⟨Q, Q, M, 1, rfl, rfl, a1, by rcases (statement_type_bridge S p1 matrix_linear_le_lem_2040 co rfl a1 core_arithmetic_le_lem_4728).2.1 rfl with t | t <;> simp [t]⟩
  obtain ⟨g, rfl⟩ := CoreArithmeticNs172.zmod_eq_of_det_lem_12 (by omega) a2
  obtain ⟨R, r1, r2⟩ := artin_galois_ne_zero_lem_280 g P
  have two : ∀ n : ℕ, 2 < n → (2 : ZMod n) ≠ 0 := fun n t z => absurd (Nat.le_of_dvd two_pos
    ((ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast z))) (by omega)
  refine ⟨g, R, r1, (r2 p p1).1.symm, (r2 p p1).2.1.symm, fun a ha => ?_, a2 ▸ one_ne_zero,
    core_arithmetic_prop_of_prime_lem_6 S cm fx (det_eq_lem_20 a1 (core_arithmetic_eq_lem_7344 h)), fun hX d => absDef_14 S C I Fact.out c cm (pr hX) hX d (two q core_arithmetic_exists_lem_182)
      (two p (by omega)) (hq hX d) polynomial_rings_le_lem_1078 matrix_linear_le_lem_2040 co a1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 ne⟩
  have u := abelian_heights_ne_zero_of_matrix_det_lem_4 (isUnit_nonsing_inv_det _ a1.2.2.1) ha
  have t1 := a1.2.2.2 _ u
  have t2 := (r2 p p1).2.2.2 _ u
  rw [mulVec_mulVec, mul_nonsing_inv _ a1.2.2.1, one_mulVec] at t1 t2
  obtain ⟨y, hy⟩ := (m p (by simp)).2 _ u
  refine ⟨y - s y, by rw [map_sub, ← e, hy, t1, ← t2]; rfl, ?_⟩
  have := i y ((o y).1.1 (hy ▸ (S O p P p1 matrix_linear_le_lem_2040 co _ u).1))
  rw [Valuation.map_sub_swap]
  by_cases z : s y - y = 0
  · simp [z]
  · rw [matrix_linear_eq_lem_226 z, WithZero.exp_le_exp, neg_le_neg_iff]; exact val_lt_lem_2 z this

end AbelianHeightsNs304.H
