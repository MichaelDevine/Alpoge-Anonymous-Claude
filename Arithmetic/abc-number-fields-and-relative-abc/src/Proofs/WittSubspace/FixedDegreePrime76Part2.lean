import Proofs.WittSubspace.FixedDegreeWittSubspace746Part2
import Proofs.WittSubspace.FixedDegreeVanishingIdeal72Part2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs536

def primeDef_76 (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : CoreArithmeticNs16 S fun _ : Option ι => m + 1 :=
  C r * coeffDef_26 m none ^ p ^ m

lemma witt_subspace_eq_of_prime_lem_42 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * C a * coeffDef_26 m none) ^ p ^ m =
      primeDef_76 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have matrix_linear_eq_lem_7668 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_mem_hyp_3054 : ((δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow matrix_linear_eq_lem_7668]
  rw [mul_pow, mul_pow, h_mem_hyp_3054, primeDef_76, map_mul, map_pow, map_natCast]

lemma witt_subspace_eq_of_prime_lem_36 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * C a * coeffDef_26 m none) ^ p ^ m =
      1 + primeDef_76 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, witt_subspace_eq_of_prime_lem_42 hδ]

lemma sum_mem_of_prime_lem_48 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * C a * coeffDef_26 m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-primeDef_76 p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := CoreArithmeticNs16 S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, witt_subspace_eq_of_prime_lem_42 hδ]

lemma coeff_eq_of_witt_prime_lem_18 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (wittWittPrimeDef_2 p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + primeDef_76 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have h_coeff_hyp_12 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (wittWittPrimeDef_2 p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * coeffDef_26 m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [wittWittPrimeDef_2, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, coeff_eq_lem_426]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : CoreArithmeticNs16 S fun _ : Option ι => m + 1) := by
      rw [← map_mul, h_coeff_hyp_12, map_one]
    linear_combination (-(δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * coeffDef_26 m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, witt_subspace_eq_of_prime_lem_36 hδ]

lemma coeff_sum_mem_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (wittDef_90 p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * coeffDef_26 m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : CoreArithmeticNs16 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          coeffDef_26 m none)) ^ i) ^ (-e l).toNat) * (1 + coeffDef_26 m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [wittDef_90, wittSumWittDef, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, coeff_eq_lem_426]

lemma coeff_prod_eq_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (wittDef_90 p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + primeDef_76 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-primeDef_76 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + coeffDef_26 m (some l)) ^ (D * p ^ m) := by
  simp only [coeff_sum_mem_of_witt_prime_lem_2, ← Finset.prod_pow]
  rw [← witt_subspace_eq_of_prime_lem_36 hδ, ← sum_mem_of_prime_lem_48 hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem witt_subspace_prop_of_witt_prime_lem_22 (hSub : CoreArithmeticNs160) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : ArtinGaloisNs1088 p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, PolynomialRingsNs1582 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : ArtinGaloisNs1088 p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (idealDef_72 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (primeDef_76 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (idealDef_72 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          wittPrimeDef_24 p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := witt_subspace_prop_of_witt_coeff_lem_16 (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (wittWittPrimeDef_2 p m ι u δ) (primeDef_16 p m u'))
      fun l => WittVector.teichmuller p (primeDef_212 p m (B + 1) t l)) R =
      ev K _ (wittPrimeDef_18 p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [coeff_eq_of_witt_prime_lem_18 hδ u u₁ hu N, coeff_prod_eq_of_witt_prime_lem hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := primeDef_76 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with IsConvexMeasureExistsPred82
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (idealDef_72 p m Γ (Option ι) S B) with artin_galois_eq_lem_782
  have matrix_linear_eq_lem_7668 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_diff_hyp : constantCoeff (-Z) = 0 := by
    rw [map_neg, IsConvexMeasureExistsPred82, primeDef_76, map_mul, map_pow, coeffDef_26, constantCoeff_X, zero_pow matrix_linear_eq_lem_7668, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (witt_subspace_mem_of_prime_lem_14 hΓ h_diff_hyp B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  unfold wittPrimeDef_24
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + coeffDef_26 m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (wittPrimeDef_18 p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem witt_subspace_prop_of_witt_poly_lem_14 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : CoreArithmeticNs16 S fun _ : Option ι => m + 1) (J : CombinatoricsGraphNs4 fun _ : Option ι => m + 1)
    (matrix_eq_zero_lem_168 : index p m Γ J < (θ + 1) * p ^ m)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ wittSubmoduleWittDef_2 p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (primeDef_76 p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (a + b) := by
  classical
  set v0 := wittSubspaceDef_122 m (none : Option ι) with abs_sum_le_lem_246
  have hE : Polynomial.eval₂ (Int.castRingHom _) (primeDef_76 p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [primeDef_76, coeffDef_26, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, abs_sum_le_lem_246]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (primeDef_76 p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := val_fld_5846 p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have h_le_hyp_4674 : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := witt_subspace_eq_lem_2542 (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← h_le_hyp_4674] at hidx
    have matrix_linear_eq_lem_7668 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have h_step_hyp_32970 : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have h_eq_hyp_1262 : index p m Γ J' < θ * p ^ m := by omega
    have h_step_hyp_40776 := polynomial_rings_le_of_mvpoly_poly_lem_152 J' h_eq_hyp_1262
    have h_step_hyp_61770 : s * ((F.coeff j : S) * r ^ j) ∈ wittSubmoduleWittDef_2 p K (m + 1) w b := by
      have hF' := witt_subspace_mem_of_witt_prime_lem_6 val_fld_5846 (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j h_step_hyp_32970)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w a * wittSubmoduleWittDef_2 p K (m + 1) w b := Submodule.mul_mem_mul h_step_hyp_40776 h_step_hyp_61770
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem witt_subspace_prop_of_witt_prime_lem_16 {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : CoreArithmeticNs16 K fun _ : Option ι ⊕ ι => m + 1) (h_mem_hyp_4110 : R ∈ IsSubmoduleAbsLePred p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : ArtinGaloisNs1088 p ι S) (y : Option ι × κ → WittVector p S)
    (J : CombinatoricsGraphNs4 fun _ : Option ι => m + 1) (matrix_eq_zero_lem_168 : wittSubspaceDef_746 p J < (θ + 1) * p ^ m) :
    (wittPrimeDef_24 p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      wittSubmoduleWittDef_2 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set lin_indep_exists_lem : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with sumDef_588
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) lin_indep_exists_lem with hφ
  set U := wittSubspaceDef_910 p m K ι κ with hU
  have IsPolyCoeffNatDegLePred6 := witt_subspace_eq_of_prime_lem_102 (κ := κ) b δ D k θ hδ R h_mem_hyp_4110 J matrix_eq_zero_lem_168
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := ConvexMeasureNs106 fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (lin_indep_exists_lem v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, PolynomialRingsNs1582 (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (lin_indep_exists_lem v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, wittSubspaceDef_910, threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have matrix_linear_exists_lem_1318 : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (wittPrimeDef_24 p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      wittPrimeDef_24 p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold wittPrimeDef_24
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, coeffDef_26, map_X]
    · have h1 := WittSubspaceWeightsNs6.witt_subspace_eq_lem_746
          (MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 fun _ : Option ι => m + 1) φ)
        (wittPrimeDef_18 p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have mvpoly_poly_coeff_eq_lem_106 : (MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [mvpoly_poly_coeff_eq_lem_106, witt_mvpoly_eq_of_prime_lem_2, matrix_linear_exists_lem_1318] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact witt_subspace_eq_of_witt_prime_lem_6 m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem IsPolyCoeffNatDegLePred6

end WittSubspaceNs536

end Arithmetic2.FixedDegree
