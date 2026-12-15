import Mathlib
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.ArtinGalois.TensorLiouvilleNs180CoeffSumMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv ConvexMeasureSitesNs val_iff_lem_160)
open Top.ArtinGaloisNs3056
open Top (CoreArithmeticNs2402)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)


theorem linear_recurrence_eq_lem_498 {m : ℕ} {A : CoreArithmeticNs1920 m ℂ} {z : IsPolynomialRingsEqPred490 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem linear_recurrence_lt_lem_8 {p : ℕ} (v : ArtinGaloisNs2550 p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine artin_galois_lt_lem_38 v.sum_le_lem_288 ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem linear_recurrence_lt_lem_18 {p : ℕ} (v : ArtinGaloisNs2550 p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact artin_galois_lt_lem_38 v.sum_le_lem_288 ((v.fr _).2 t1) (linear_recurrence_lt_lem_8 v t1 s1 h1 p)

theorem linear_recurrence_eq_lem_732 {p : ℕ} (v : ArtinGaloisNs2550 p) {f : ℕ} (linear_recurrence_eq_lem_96 : 0 < f) : IsLinearRecurrenceEqZeroPred2 v f (v.σ ^ f) :=
  ⟨linear_recurrence_eq_lem_96, fun a _ ha => (linear_recurrence_lt_lem_18 v f a ha).1⟩


theorem linear_recurrence_eq_lem_530 {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : CoreArithmeticNs1920 m ℂ} {z : IsPolynomialRingsEqPred490 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem matrix_eq_lem_1784 {m : ℕ} (M : CoreArithmeticNs1920 m ℚ) (Q : ℚ[X]) : CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval M Q) = aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem M) Q := by
  have h : ∀ N : CoreArithmeticNs1920 m ℚ, CoreArithmeticNs3762.coeff_deg_sum_mem_lem N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem linear_recurrence_ne_zero_lem_36 {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) {b : ℂ} (hb : b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀) : ∃ z : IsPolynomialRingsEqPred490 m ℂ, z ≠ 0 ∧ CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem linear_recurrence_eq_lem_924 {n : ℕ} (L : MatrixMatrixSumStruct n) {R : Type} [CommRing R] (r : R) (v : IsPolynomialRingsEqPred490 n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem matrix_mem_lem_28 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply, Matrix.map_apply]

theorem linear_recurrence_eq_lem_254 (D : PolynomialRingsNs280) {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ matrixLinearDef_666 𝔱) {δ : CoreArithmeticNs1920 D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    submoduleMatrixMatrixDef_2 δ *ᵥ x = x := by
  have e : ∀ a, submoduleMatrixMatrixDef_2 δ *ᵥ matrix_linear_prop_of_prime_lem_26 a = matrix_linear_prop_of_prime_lem_26 (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' (𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℚ))) ≤ LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem linear_recurrence_le_lem_8 (D : PolynomialRingsNs280) {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : CoreArithmeticNs1734.LinearRecurrenceNs158 D 𝔱 x) : D.CombinatoricsGraphNs366 x := by
  have le : D.submoduleDef_14 x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def linearRecurrenceDef_82 (τ : LinearRecurrenceNs94) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (coeff_sum_mem_lem_80 τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem card_iff_lem_38 {k : CoreArithmeticNs2402} {τ : LinearRecurrenceNs94} : ConvexMeasureConeNs2 k τ ↔ k ≤ linearRecurrenceDef_82 τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem matrix_card_nat_deg_le_lem {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem linear_recurrence_mem_lem_122 {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) (σ : LinearRecurrenceNs94) : ConvexMeasureConeNs2 (IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) (σ ^ m.factorial) := by
  refine card_iff_lem_38.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := zmodZmodDef_8 σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact convex_measure_exists_lem_240 (matrix_card_nat_deg_le_lem δ₀) hS (by exact_mod_cast hb')


abbrev IsLinearRecurrenceIffPred12 {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem linear_recurrence_iff_lem_48 {m : ℕ} {δ₀ : CoreArithmeticNs1920 m ℚ} {b : ℂ} : b ∈ IsLinearRecurrenceIffPred12 δ₀ ↔ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def polySeparableProdDef {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ IsLinearRecurrenceIffPred12 δ₀, (Polynomial.X - C (aeval b Q))

theorem linear_recurrence_eq_zero_of_separable_lem {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ₀ Q)) (polySeparableProdDef δ₀ Q) = 0 := by
  set A := CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀
  set polynomial_rings_eq_of_matrix_lem_166 := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A polynomial_rings_eq_of_matrix_lem_166 = 0 := by
    rw [aeval_map_algebraMap, ← matrix_eq_lem_1784, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : polynomial_rings_eq_of_matrix_lem_166.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : polynomial_rings_eq_of_matrix_lem_166.roots.Nodup := nodup_roots (hs.map)
  have e : polynomial_rings_eq_of_matrix_lem_166 = ∏ b ∈ IsLinearRecurrenceIffPred12 δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits polynomial_rings_eq_of_matrix_lem_166).eq_prod_roots_of_monic mon
  have val_iff_lem_160 : polynomial_rings_eq_of_matrix_lem_166 ∣ (polySeparableProdDef δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, polySeparableProdDef, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := val_iff_lem_160
  rw [matrix_eq_lem_1784, ← aeval_map_algebraMap ℂ (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem det_ne_zero_of_separable_lem {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ₀ P)).det = 0 := by
    rw [show CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := linear_recurrence_eq_lem_530 (K := ℂ) (show CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (polySeparableProdDef δ₀ P)
  rw [linear_recurrence_eq_zero_of_separable_lem δ₀ hs P, zero_mulVec] at e2
  have matrix_linear_eq_lem_9940 : aeval (0 : ℂ) (polySeparableProdDef δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, polySeparableProdDef, eval_prod, Finset.prod_eq_zero_iff] at matrix_linear_eq_lem_9940
  obtain ⟨b, hb, matrix_linear_eq_lem_662⟩ := matrix_linear_eq_lem_9940
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at matrix_linear_eq_lem_662
  exact h b (linear_recurrence_iff_lem_48.1 hb) matrix_linear_eq_lem_662


theorem poly_eq_lem_196 {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) (Q : ℚ[X]) (σ : LinearRecurrenceNs94) : (polySeparableProdDef δ₀ Q).map (σ : ℂ →+* ℂ) = polySeparableProdDef δ₀ Q := by
  rw [polySeparableProdDef, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact linear_recurrence_iff_lem_48.2 (zmodZmodDef_8 σ (linear_recurrence_iff_lem_48.1 hb))
  · exact linear_recurrence_iff_lem_48.2 (zmodZmodDef_8 σ.symm (linear_recurrence_iff_lem_48.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [mvpoly_poly_supp_le_lem_98]

theorem linear_recurrence_eq_lem_728 {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem linear_recurrence_prop_of_separable_lem_12 {m : ℕ} (δ₀ : CoreArithmeticNs1920 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := polySeparableProdDef δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have abs_le_of_det_lem_2 : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (linear_recurrence_iff_lem_48.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have polynomial_rings_eq_lem_244 : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := combinatorics_graph_eq_of_matrix_sum_lem ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (poly_eq_lem_196 δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have mvpoly_poly_le_of_submodule_lem : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := linear_recurrence_eq_lem_728 (polynomial_rings_eq_lem_244 n) (abs_le_of_det_lem_2 n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, MatrixLinearNs2814⟩ := lifts_and_natDegree_eq_and_monic mvpoly_poly_le_of_submodule_lem mon
  refine ⟨H, MatrixLinearNs2814, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (CoreArithmeticNs3762.coeff_deg_sum_mem_lem : CoreArithmeticNs1920 m ℚ → CoreArithmeticNs1920 m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval (aeval δ₀ Q) H) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (matrix_eq_lem_1784 _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = CoreArithmeticNs3762.coeff_deg_sum_mem_lem 0 := by rw [linear_recurrence_eq_zero_of_separable_lem δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem linear_recurrence_eq_zero_of_prime_coprime_lem {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have core_arithmetic_eq_of_prime_lem_4 : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos core_arithmetic_eq_of_prime_lem_4
  have h_deriv_hyp_28 : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [h_deriv_hyp_28]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have val_iff_lem_160 : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (core_arithmetic_eq_of_prime_lem_4.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have h_eq_hyp_6936 : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero val_iff_lem_160 ne
    simp at this; omega
  rw [h_eq_hyp_6936, Int.cast_zero] at h_deriv_hyp_28
  exact (mul_eq_zero.1 h_deriv_hyp_28.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem linear_recurrence_eq_zero_of_prime_coprime_lem_2 {n p : ℕ} (hp : p.Prime) {X : CoreArithmeticNs1920 n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine linear_recurrence_eq_zero_of_prime_coprime_lem hp fun M M0 matrixDef_390 => ?_
  obtain ⟨j, A, e⟩ := h M M0 matrixDef_390
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [matrixMatrixDef_106] using this

theorem linear_recurrence_eq_lem_298 {n p M : ℕ} {X Y : CoreArithmeticNs1920 n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [matrixMatrixDef_106] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def IsLinearRecurrenceExistsPred46 {n : ℕ} (p : ℕ) (Y : CoreArithmeticNs1920 n ℚ) : Prop := ∃ j : ℕ, ∃ Z : CoreArithmeticNs1920 n ℤ, (p : ℚ) ^ j • Y = matrixMatrixDef_106 Z

theorem linear_recurrence_prop_lem_124 {n p M : ℕ} {X Y : CoreArithmeticNs1920 n ℚ} (hX : Eqv p M X 0) (hY : IsLinearRecurrenceExistsPred46 p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : CoreArithmeticNs1920 n ℤ, matrixMatrixDef_106 (B * C) = matrixMatrixDef_106 B * matrixMatrixDef_106 C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = matrixMatrixDef_106 Z * ((M : ℚ) • matrixMatrixDef_106 A) := by rw [eZ, eA]
      _ = (M : ℚ) • matrixMatrixDef_106 (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • matrixMatrixDef_106 A) * matrixMatrixDef_106 Z := by rw [eA, eZ]
      _ = (M : ℚ) • matrixMatrixDef_106 (A * Z) := by rw [hz, smul_mul_assoc]


theorem linear_recurrence_eq_lem_128 {n : ℕ} (L : MatrixMatrixSumStruct n) {R : Type} [CommRing R] (v w : IsPolynomialRingsEqPred490 n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem matrix_eq_lem_2528 {n : ℕ} (L : MatrixMatrixSumStruct n) (b : IsPolynomialRingsEqPred490 n ℤ) : ad L ℚ (submoduleDef_248 b) = matrixMatrixDef_106 (ad L ℤ b) := by
  ext i j
  simp only [ad, submoduleDef_248, matrixMatrixDef_106, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem linear_recurrence_eq_lem_464 {n : ℕ} (U : CoreArithmeticNs1920 n ℤ) (b : IsPolynomialRingsEqPred490 n ℤ) : matrixMatrixDef_106 U *ᵥ submoduleDef_248 b = submoduleDef_248 (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem matrix_exists_lem_308 {n : ℕ} (B C : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (B * C) = matrixMatrixDef_106 B * matrixMatrixDef_106 C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem prod_eq_lem_136 {n : ℕ} (a : IsPolynomialRingsEqPred490 n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : IsPolynomialRingsEqPred490 n ℤ, submoduleDef_248 a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [submoduleDef_248, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem matrix_eq_lem_2102 {n p M : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 M A B) : Eqv p M (matrixMatrixDef_106 A - matrixMatrixDef_106 B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [matrixMatrixDef_106, Matrix.sub_apply]
  exact_mod_cast this

theorem linear_recurrence_eq_lem_192 {n p M : ℕ} {X : CoreArithmeticNs1920 n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [matrixMatrixDef_106]

theorem linear_recurrence_eq_lem_472 {n p M : ℕ} {X Y : CoreArithmeticNs1920 n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact linear_recurrence_eq_lem_298 hX (linear_recurrence_eq_lem_192 hY)

theorem linear_recurrence_eq_lem_1008 {n p : ℕ} (U : CoreArithmeticNs1920 n ℤ) : IsLinearRecurrenceExistsPred46 p (matrixMatrixDef_106 U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem linear_recurrence_eq_lem_598 {n p : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {U : CoreArithmeticNs1920 n ℤ} (h : Eqv p 1 δ (matrixMatrixDef_106 U)) : IsLinearRecurrenceExistsPred46 p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [matrixMatrixDef_106]

theorem linear_recurrence_prop_lem_10 {n : ℕ} (L : MatrixMatrixSumStruct n) {p M : ℕ} {E : CoreArithmeticNs1920 n ℚ} (h : Eqv p M E 0) (b : IsPolynomialRingsEqPred490 n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ submoduleDef_248 b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← linear_recurrence_eq_lem_924, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, linear_recurrence_eq_lem_924, linear_recurrence_eq_lem_464, matrix_eq_lem_2528]

theorem linear_recurrence_eq_of_prime_coprime_lem {n p : ℕ} (hp : p.Prime) (L : MatrixMatrixSumStruct n) {δ : CoreArithmeticNs1920 n ℚ} {u : ℕ → CoreArithmeticNs1920 n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (matrixMatrixDef_106 (u M)))
    (hu : ∀ M, 0 < M → ∀ a : IsPolynomialRingsEqPred490 n ℤ, MatrixLinearNs774 M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have sum_prop_of_coeff_lem : IsLinearRecurrenceExistsPred46 p δ := linear_recurrence_eq_lem_598 (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : IsPolynomialRingsEqPred490 n ℤ, δ * ad L ℚ (submoduleDef_248 b) - ad L ℚ (δ *ᵥ submoduleDef_248 b) * δ = 0 := fun b => linear_recurrence_eq_zero_of_prime_coprime_lem_2 hp fun M M0 matrixDef_390 => by
    have hE : Eqv p M (δ - matrixMatrixDef_106 (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 matrixDef_390; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ submoduleDef_248 b) = ad L ℚ ((δ - matrixMatrixDef_106 (u M)) *ᵥ submoduleDef_248 b) + ad L ℚ (matrixMatrixDef_106 (u M) *ᵥ submoduleDef_248 b) := by
      rw [← linear_recurrence_eq_lem_128, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (submoduleDef_248 b) - ad L ℚ (δ *ᵥ submoduleDef_248 b) * δ =
        (matrixMatrixDef_106 (u M) * ad L ℚ (submoduleDef_248 b) - ad L ℚ (matrixMatrixDef_106 (u M) *ᵥ submoduleDef_248 b) * matrixMatrixDef_106 (u M)) + (δ - matrixMatrixDef_106 (u M)) * ad L ℚ (submoduleDef_248 b)
          - ad L ℚ (matrixMatrixDef_106 (u M) *ᵥ submoduleDef_248 b) * (δ - matrixMatrixDef_106 (u M)) - ad L ℚ ((δ - matrixMatrixDef_106 (u M)) *ᵥ submoduleDef_248 b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (matrixMatrixDef_106 (u M) * ad L ℚ (submoduleDef_248 b) - ad L ℚ (matrixMatrixDef_106 (u M) *ᵥ submoduleDef_248 b) * matrixMatrixDef_106 (u M)) 0 := by
      rw [matrix_eq_lem_2528, linear_recurrence_eq_lem_464, matrix_eq_lem_2528, ← matrix_exists_lem_308, ← matrix_exists_lem_308]
      exact matrix_eq_lem_2102 (hu M M0 b)
    refine linear_recurrence_eq_lem_472 (linear_recurrence_eq_lem_472 (linear_recurrence_eq_lem_298 t1 (linear_recurrence_prop_lem_124 hE ?_).2) (linear_recurrence_prop_lem_124 hE ?_).1)
      (linear_recurrence_prop_lem_124 (linear_recurrence_prop_lem_10 L hE b) sum_prop_of_coeff_lem).2
    · rw [matrix_eq_lem_2528]; exact linear_recurrence_eq_lem_1008 _
    · rw [linear_recurrence_eq_lem_464, matrix_eq_lem_2528]; exact linear_recurrence_eq_lem_1008 _
  intro a
  obtain ⟨N, MatrixLinearNs996, a', ha'⟩ := prod_eq_lem_136 a
  have := hb a'
  rw [ha', linear_recurrence_eq_lem_924, mulVec_smul, linear_recurrence_eq_lem_924, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'))

theorem linear_recurrence_eq_of_prime_coprime_lem_2 {n p : ℕ} (hp : p.Prime) {δ : CoreArithmeticNs1920 n ℚ} {u : ℕ → CoreArithmeticNs1920 n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (matrixMatrixDef_106 (u M))) (b : IsPolynomialRingsEqPred490 n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ submoduleDef_248 b = submoduleDef_248 b := by
  funext i
  refine sub_eq_zero.1 (linear_recurrence_eq_zero_of_prime_coprime_lem hp fun M M0 matrixDef_390 => ?_)
  obtain ⟨j, A, e⟩ := he M M0 matrixDef_390
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ submoduleDef_248 b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, linear_recurrence_eq_lem_464, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [submoduleDef_248] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem linear_recurrence_eq_zero_lem_80 (D : PolynomialRingsNs280) {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : LinearRecurrenceNs158 D 𝔱 x) {t : IsPolynomialRingsEqPred490 D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 t = 0 := by
  let f : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 t
      map_add' := fun y y' => by simp only [linear_recurrence_eq_lem_128, add_mulVec]
      map_smul' := fun r y => by simp only [linear_recurrence_eq_lem_924, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : IsPolynomialRingsEqPred490 D.n ℚ, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
  have : Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' (𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 s) *ᵥ matrix_linear_prop_of_prime_lem_26 t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem linear_recurrence_eq_lem_548 (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (mvpoly_poly_eq_lem_10 x) ^ 3 = -ad D.L ℂ (mvpoly_poly_eq_lem_10 x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [matrix_mem_lem_28, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def IsAbsLePred86 (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem linear_recurrence_eq_of_abs_lem (k : ℤ) (hk : |k| ≤ 1) : IsAbsLePred86 (k : ℂ) = k ∧ IsAbsLePred86 (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [IsAbsLePred86]

theorem abs_exists_lem_36 (s : ℂ) : |IsAbsLePred86 s| ≤ 1 := by
  unfold IsAbsLePred86; split_ifs <;> norm_num

theorem abs_eq_zero_lem_166 {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem linear_recurrence_eq_lem_436 {m : ℕ} {A : CoreArithmeticNs1920 m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : IsPolynomialRingsEqPred490 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem linear_recurrence_eq_lem_408 {m : ℕ} (δ : CoreArithmeticNs1920 m ℚ) : (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ).map (starRingEnd ℂ) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ := by
  ext i j; simp [CoreArithmeticNs3762.coeff_deg_sum_mem_lem]

theorem norm_eq_lem_228 (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) : (ad D.L ℂ (mvpoly_poly_eq_lem_10 x)).map (starRingEnd ℂ) = ad D.L ℂ (mvpoly_poly_eq_lem_10 x) := by
  rw [matrix_mem_lem_28]; ext i j; simp

theorem linear_recurrence_ne_zero_of_norm_lem {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem linear_recurrence_eq_lem_418 (D : PolynomialRingsNs280) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) {δ₀ : CoreArithmeticNs1920 D.n ℚ} {CoreArithmeticNs3006 : ℂ[X]}
    (hP : D.artinGaloisDef_152 x = aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀) CoreArithmeticNs3006) {z : IsPolynomialRingsEqPred490 D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (IsAbsLePred86 (Complex.I * eval b CoreArithmeticNs3006) : ℂ) • z ∧
      IsAbsLePred86 (Complex.I * eval (starRingEnd ℂ b) CoreArithmeticNs3006) = -IsAbsLePred86 (Complex.I * eval b CoreArithmeticNs3006) := by
  have ev : ∀ {w : IsPolynomialRingsEqPred490 D.n ℂ} {c : ℂ}, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ w = c • w → ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ w = eval c CoreArithmeticNs3006 • w := fun {w c} hw => by
    have := linear_recurrence_eq_lem_530 (K := ℂ) hw CoreArithmeticNs3006
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have matrix_linear_eq_lem_9940 : (eval b CoreArithmeticNs3006) ^ 3 = -eval b CoreArithmeticNs3006 := by
    have := linear_recurrence_eq_lem_530 (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, linear_recurrence_eq_lem_548 D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, core_arithmetic_eq_lem_17526, hc⟩ := abs_eq_zero_lem_166 matrix_linear_eq_lem_9940
  have surjDef_24 : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have matrix_linear_eq_lem_662 := ev (linear_recurrence_eq_lem_436 (linear_recurrence_eq_lem_408 δ₀) h)
  have matrix_linear_eq_lem_8308 := linear_recurrence_eq_lem_436 (norm_eq_lem_228 D x) e1
  have core_arithmetic_eq_lem_18972 : eval (starRingEnd ℂ b) CoreArithmeticNs3006 = -eval b CoreArithmeticNs3006 := by
    rw [← hc]; exact smul_left_injective ℂ surjDef_24 (matrix_linear_eq_lem_662.symm.trans matrix_linear_eq_lem_8308)
  refine ⟨?_, ?_⟩
  · rw [linear_recurrence_eq_lem_924, Matrix.smul_mulVec, e1, smul_smul, ← core_arithmetic_eq_lem_17526, (linear_recurrence_eq_of_abs_lem k hk).1]
  · rw [core_arithmetic_eq_lem_18972, mul_neg, ← core_arithmetic_eq_lem_17526, (linear_recurrence_eq_of_abs_lem k hk).1, (linear_recurrence_eq_of_abs_lem k hk).2]


theorem linear_recurrence_mem_lem_124 {m : ℕ} {δ₀ ψ : CoreArithmeticNs1920 m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : IsPolynomialRingsEqPred490 m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z) : CoreArithmeticNs3762.coeff_deg_sum_mem_lem ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ IsMvpolyPolyCoeffNeZeroPred ψ := by
  have e1 : CoreArithmeticNs3762.coeff_deg_sum_mem_lem ψ *ᵥ z = aeval b P • z := by rw [hψ, matrix_eq_lem_1784]; exact linear_recurrence_eq_lem_530 h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := linear_recurrence_eq_lem_530 e1 (minpoly ℚ ψ)
  rw [← matrix_eq_lem_1784, minpoly.aeval, show CoreArithmeticNs3762.coeff_deg_sum_mem_lem (0 : CoreArithmeticNs1920 m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem linear_recurrence_eq_lem_368 : IsArtinGaloisEqPred1008 := by
  classical
  intro _ matrix_linear_lt_lem_352 matrix_le_lem_16 sep h_step_hyp_21122 fin good h_step_hyp_55886 S ord D IsCoreArithmeticExistsPred526
  obtain ⟨k, h_eq_hyp_3286, h_step_hyp_30152⟩ := ord D IsCoreArithmeticExistsPred526
  haveI := h_eq_hyp_3286
  obtain ⟨CoreArithmeticNs3984, h_step_hyp_52152, h_le_hyp_9864⟩ := artin_galois_eq_lem_246 k
  refine ⟨CoreArithmeticNs3984 * D.n.factorial, (S.C D).ζ 3, mul_pos h_step_hyp_52152 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf IsMatrixLinearLePred76 artin_galois_eq_lem_782 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨card_le_lem_444, hIn, hkx⟩ := (good D (S.C D)).2 x (linear_recurrence_le_lem_8 D IsMatrixLinearLePred76)
  haveI : FiniteDimensional ℚ card_le_lem_444 := hIn.2.1
  have h_eq_hyp_368 := (S.C D).wf _ x x u artin_galois_eq_lem_782
  rcases Nat.eq_zero_or_pos f with rfl | linear_recurrence_eq_lem_96
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).SchemesCurvesNs244 (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x IsMatrixLinearLePred76.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [arithmeticAction], fun N _ i j => by simp⟩
    have h_le_hyp_5362 : (S.C D).SchemesCurvesNs244 (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at artin_galois_eq_lem_782; exact artin_galois_eq_lem_782
    obtain ⟨hf1, -⟩ := fin D (S.C D) card_le_lem_444 x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_le_hyp_5362
    obtain ⟨j, A, e⟩ := matrix_eq_lem_2102 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show matrixMatrixDef_106 (1 : CoreArithmeticNs1920 D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, matrix_linear_eq_of_mvpoly_poly_lem_444, CoreArithmeticNs3006, hPc⟩ := sep D 𝔱 x IsMatrixLinearLePred76
  obtain ⟨N, MatrixLinearNs996, hN⟩ := h_step_hyp_30152 𝔱 x δ₀ IsMatrixLinearLePred76 hsep
  obtain ⟨-, -, h_step_hyp_32686, -⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (linear_recurrence_eq_lem_254 D IsMatrixLinearLePred76.1.2.2 hsep.1.2.2)
  haveI : Finite (IsMvpolyPolyCoeffNeZeroPred δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : CoreArithmeticNs2402 := k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ⊔ card_le_lem_444
  have h_step_hyp_7588 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer LinearRecurrenceNs94 ((S.C D).ζ 3)) hζ f
  have h_step_hyp_52560 : ConvexMeasureConeNs2 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : CoreArithmeticNs3984 ∣ CoreArithmeticNs3984 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ CoreArithmeticNs3984 * D.n.factorial).trans cf
    have h1 : ConvexMeasureConeNs2 k τ := by
      show ConvexMeasureConeNs2 k (v.σ ^ f); rw [hs, pow_mul]; exact (abs_exists_lem k).pow_mem (h_le_hyp_9864 v.σ) s
    have h2 : ConvexMeasureConeNs2 (IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) τ := by
      show ConvexMeasureConeNs2 _ (v.σ ^ f); rw [hs', pow_mul]; exact (abs_exists_lem _).pow_mem (linear_recurrence_mem_lem_122 δ₀ v.σ) s'
    exact card_iff_lem_38.2 (sup_le (sup_le (card_iff_lem_38.1 h1) (card_iff_lem_38.1 h2)) (card_iff_lem_38.1 (hkx τ u h_step_hyp_7588 artin_galois_eq_lem_782)))
  let mk : LinearRecurrenceNs94 → ℕ → CoreArithmeticNs1920 D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).SchemesCurvesNs244 σ x x w then h.choose else 1
  have h_step_hyp_51912 : ∀ σ, ConvexMeasureConeNs2 k' σ → (S.C D).SchemesCurvesNs244 σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact artin_galois_eq_lem_782
    · have ex := (matrix_linear_lt_lem_352 D (S.C D) card_le_lem_444 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_step_hyp_25480 : ∀ σ, (S.C D).SchemesCurvesNs244 σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact artin_galois_eq_lem_782
    · by_cases ex : ∃ w, (S.C D).SchemesCurvesNs244 σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have h_step_hyp_11652 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => IsAbsLePred86 (Complex.I * eval b CoreArithmeticNs3006)
  obtain ⟨P, hPb, hPe⟩ := h_step_hyp_55886 D.n N δ₀ wt k' mk MatrixLinearNs996 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀))
        (IntermediateField.subset_adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) hb)), h_step_hyp_32686 b hb, abs_exists_lem_36 _, by
      obtain ⟨z, hz, hzb⟩ := linear_recurrence_ne_zero_lem_36 δ₀ hb
      show IsAbsLePred86 (Complex.I * eval b⁻¹ CoreArithmeticNs3006) = -IsAbsLePred86 (Complex.I * eval b CoreArithmeticNs3006)
      rw [linear_recurrence_ne_zero_of_norm_lem (h_step_hyp_32686 b hb)]; exact (linear_recurrence_eq_lem_418 D IsMatrixLinearLePred76.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, h_step_hyp_7802, hE⟩ := fin D (S.C D) card_le_lem_444 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (h_step_hyp_51912 _ ((abs_exists_lem k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (h_step_hyp_51912 σ' hσ') (h_step_hyp_51912 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (h_step_hyp_51912 σ hσ)).2.2.2.1 M' M hM hd, E, h_step_hyp_7802, fun σ hσ => ?_⟩
      rcases h_step_hyp_25480 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : ConvexMeasureConeNs2 k' w.σ := hw.polynomial_rings_exists_lem
      obtain ⟨ψ, hψ, h_norm_mem_hyp_6, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (h_step_hyp_51912 _ hfw)
      obtain ⟨P', hP'⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 ψ hψ
      obtain ⟨-, -, h_step_hyp_55556, -⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 ψ hψ.1.1 hψ.2.1 (linear_recurrence_eq_lem_254 D IsMatrixLinearLePred76.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_norm_mem_hyp_6 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := linear_recurrence_ne_zero_lem_36 δ₀ hb
      obtain ⟨e1, e2⟩ := linear_recurrence_mem_lem_124 hP' hz hzb
      exact ⟨h_step_hyp_55556 _ e2, hψs z _ _ hz (linear_recurrence_eq_lem_418 D IsMatrixLinearLePred76.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_step_hyp_52560 (linear_recurrence_eq_lem_732 v linear_recurrence_eq_lem_96)
  rw [h_step_hyp_11652] at hPe
  have hom := linear_recurrence_eq_of_prime_coprime_lem hp D.L hPe fun M M0 a => (h_eq_hyp_368.2.2.2.2 M M0 a).1
  have det := det_ne_zero_of_separable_lem δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', h_ne_zero_hyp_38, a', ha'⟩ := prod_eq_lem_136 a
    have mt : submoduleDef_248 a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := linear_recurrence_eq_of_prime_coprime_lem_2 hp hPe a' fun M i M0 => matrix_le_lem_16 D (S.C D) τ x u artin_galois_eq_lem_782 a' (linear_recurrence_eq_zero_lem_80 D IsMatrixLinearLePred76 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 h_ne_zero_hyp_38.ne') this
  obtain ⟨iso, -⟩ := h_step_hyp_21122 D x IsMatrixLinearLePred76.1.1 _ hom det (linear_recurrence_eq_lem_254 D IsMatrixLinearLePred76.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine linear_recurrence_prop_of_separable_lem_12 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end PureShimura.TensorLiouvilleNs180
