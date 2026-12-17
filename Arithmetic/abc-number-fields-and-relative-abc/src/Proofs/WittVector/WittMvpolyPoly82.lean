import Proofs.WittVector.WittMvpolyRingHom43
import Proofs.WittVector.WittMvpolySubmodule101
import Proofs.General.AuxLeLemmas155

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs3263

def optionDef_41 (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : AuxStruct4 S fun _ : Option ι => m + 1 :=
  C r * auxDef_3106 m none ^ p ^ m

lemma option_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : AuxStruct4 S fun _ : Option ι => m + 1) * C a * auxDef_3106 m none) ^ p ^ m =
      optionDef_41 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have aux_sym_6094 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_step_39298 : ((δ : AuxStruct4 S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow aux_sym_6094]
  rw [mul_pow, mul_pow, h_step_39298, optionDef_41, map_mul, map_pow, map_natCast]

lemma option_of_prime_lem {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : AuxStruct4 S fun _ : Option ι => m + 1) * C a * auxDef_3106 m none) ^ p ^ m =
      1 + optionDef_41 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, option_of_prime_lem_2 hδ]

lemma finset_option_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : AuxStruct4 S fun _ : Option ι => m + 1) * C a * auxDef_3106 m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-optionDef_41 p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := AuxStruct4 S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, option_of_prime_lem_2 hδ]

lemma coeff_eq_of_witt_prime_lem_4 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (wittPrimeOptionDef_4 p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + optionDef_41 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have h_step_6040 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (wittPrimeOptionDef_4 p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : AuxStruct4 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * auxDef_3106 m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [wittPrimeOptionDef_4, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, coeff_lem_32]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : AuxStruct4 S fun _ : Option ι => m + 1) := by
      rw [← map_mul, h_step_6040, map_one]
    linear_combination (-(δ : AuxStruct4 S fun _ : Option ι => m + 1) * auxDef_3106 m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, option_of_prime_lem hδ]

lemma finset_coeff_eq_of_witt_lem {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : aux_sym_3628 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (wittOptionDef_3 p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : AuxStruct4 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * auxDef_3106 m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : AuxStruct4 S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          auxDef_3106 m none)) ^ i) ^ (-e l).toNat) * (1 + auxDef_3106 m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [wittOptionDef_3, wittFinsetSumDef_2, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, coeff_lem_32]

lemma finset_coeff_mem_of_witt_lem {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : aux_sym_3628 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (wittOptionDef_3 p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + optionDef_41 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-optionDef_41 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + auxDef_3106 m (some l)) ^ (D * p ^ m) := by
  simp only [finset_coeff_eq_of_witt_lem, ← Finset.prod_pow]
  rw [← option_of_prime_lem hδ, ← finset_option_mem_of_prime_lem hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem poly_ideal_mem_of_witt_lem (hSub : AuxNs312) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : aux_sym_3628 p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, AuxNs4661 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : aux_sym_3628 p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (idealDef_29 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (optionDef_41 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (idealDef_29 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          wittPrimeOptionDef_6 p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := witt_ideal_lem_2 (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (wittPrimeOptionDef_4 p m ι u δ) (wittPrimeOptionDef p m u'))
      fun l => WittVector.teichmuller p (primeFinsetCoeffDef p m (B + 1) t l)) R =
      ev K _ (wittPrimeOptionDef_3 p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [coeff_eq_of_witt_prime_lem_4 hδ u u₁ hu N, finset_coeff_mem_of_witt_lem hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := optionDef_41 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with aux_sym_5944
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (idealDef_29 p m Γ (Option ι) S B) with aux_sym_1068
  have aux_sym_6094 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_step_1054 : constantCoeff (-Z) = 0 := by
    rw [map_neg, aux_sym_5944, optionDef_41, map_mul, map_pow, auxDef_3106, constantCoeff_X, zero_pow aux_sym_6094, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (mem_of_prime_lem_40 hΓ h_step_1054 B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have aux_sym_398 : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [aux_sym_398]
  unfold wittPrimeOptionDef_6
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + auxDef_3106 m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (wittPrimeOptionDef_3 p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem poly_coeff_mem_of_witt_lem (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : AuxStruct4 S fun _ : Option ι => m + 1) (J : aux_sym_87 fun _ : Option ι => m + 1)
    (aux_sym_5952 : index p m Γ J < (θ + 1) * p ^ m)
    (aux_sym_8976 : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ submoduleDef_114 p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (optionDef_41 p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * submoduleDef_114 p K (m + 1) w (a + b) := by
  classical
  set v0 := auxDef_1191 m (none : Option ι) with aux_sym_10642
  have hE : Polynomial.eval₂ (Int.castRingHom _) (optionDef_41 p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [optionDef_41, auxDef_3106, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, aux_sym_10642]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (optionDef_41 p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have h_step_16957 : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := finsupp_eq_of_option_lem_4 (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← h_step_16957] at hidx
    have aux_sym_6094 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have h_step_29051 : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have h_step_7295 : index p m Γ J' < θ * p ^ m := by omega
    have h_step_36023 := aux_sym_8976 J' h_step_7295
    have h_step_54660 : s * ((F.coeff j : S) * r ^ j) ∈ submoduleDef_114 p K (m + 1) w b := by
      have hF' := mem_of_witt_prime_lem_5 aux_sym_9614 (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j h_step_29051)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * submoduleDef_114 p K (m + 1) w a * submoduleDef_114 p K (m + 1) w b := Submodule.mul_mem_mul h_step_36023 h_step_54660
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem coeff_option_mem_of_witt_lem {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : AuxStruct4 K fun _ : Option ι ⊕ ι => m + 1) (h_step_52766 : R ∈ submoduleDef_45 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : aux_sym_3628 p ι S) (y : Option ι × κ → WittVector p S)
    (J : aux_sym_87 fun _ : Option ι => m + 1) (aux_sym_5952 : finsuppDef_38 p J < (θ + 1) * p ^ m) :
    (wittPrimeOptionDef_6 p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      submoduleDef_114 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set aux_sym_425 : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with aux_sym_9871
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) aux_sym_425 with hφ
  set U := optionDef_128 p m K ι κ with hU
  have aux_sym_8921 := coeff_option_mem_of_prime_lem (κ := κ) b δ D k θ hδ R h_step_52766 J aux_sym_5952
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := aux_sym_384 fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (aux_sym_425 v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, AuxNs4661 (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (aux_sym_425 v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, optionDef_128, aux_sym_3790, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have aux_sym_9449 : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (wittPrimeOptionDef_6 p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      wittPrimeOptionDef_6 p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold wittPrimeOptionDef_6
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, auxDef_3106, map_X]
    · have h1 := AuxNs5303.aux_lem_7174
          (MvPolynomial.mapAlgHom (σ := aux_sym_384 fun _ : Option ι => m + 1) φ)
        (wittPrimeOptionDef_3 p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have aux_sym_5060 : (MvPolynomial.mapAlgHom (σ := aux_sym_384 fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [aux_sym_5060, witt_mvpoly_of_ring_hom_lem_2, aux_sym_9449] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact eq_of_witt_prime_lem_3 m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem aux_sym_8921

end AuxNs3263

end aux_sym_5167.AuxNs1036
