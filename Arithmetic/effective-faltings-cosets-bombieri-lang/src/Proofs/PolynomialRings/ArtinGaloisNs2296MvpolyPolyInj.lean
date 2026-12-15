module

public import Proofs.PolynomialRings.ArtinGaloisNs2296MvpolyPolyMvpoly

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open MvPolynomial

private theorem mvpoly_poly_inj_prop_lem_6 {σ : Type*} :
    Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
  MvPolynomial.map_injective _ Int.cast_injective

private theorem mvpoly_poly_eq_lem_1622 {σ : Type*} (q : MvPolynomial σ ℚ) :
    ∃ (N : ℕ) (q' : MvPolynomial σ ℤ), 0 < N ∧
      q'.map (Int.castRingHom ℚ) = C (N : ℚ) * q := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨a.den, monomial s a.num, a.den_pos, ?_⟩
    rw [map_monomial, C_mul_monomial, eq_intCast, ← Rat.mul_den_eq_num, mul_comm]
  | add p q hp hq =>
    obtain ⟨N₁, p', hN₁, hp'⟩ := hp
    obtain ⟨N₂, q', hN₂, hq'⟩ := hq
    refine ⟨N₁ * N₂, C (N₂ : ℤ) * p' + C (N₁ : ℤ) * q', Nat.mul_pos hN₁ hN₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, hp', hq', Nat.cast_mul]
    ring

private theorem prime_zmod_ne_zero_of_mvpoly_poly_lem {σ : Type*} {q : MvPolynomial σ ℤ} (hq : q ≠ 0) :
    ∃ (g : ℤ) (r : MvPolynomial σ ℤ), g ≠ 0 ∧ q = C g * r ∧
      ∀ p : ℕ, p.Prime → r.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  classical
  have hs : q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hq
  obtain ⟨f, hf, hf1⟩ := Finset.extract_gcd q.coeff hs
  have hgne : q.support.gcd q.coeff ≠ 0 := by
    obtain ⟨m, hm⟩ := hs
    intro h0
    exact (mem_support_iff.mp hm) (Finset.gcd_eq_zero_iff.mp h0 m hm)
  have hcoeff : ∀ m, (∑ k ∈ q.support, monomial k (f k)).coeff m =
      if m ∈ q.support then f m else 0 := by
    intro m
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨q.support.gcd q.coeff, ∑ k ∈ q.support, monomial k (f k), hgne, ?_, ?_⟩
  · ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · exact hf m hm
    · rw [mul_zero]
      exact notMem_support_iff.mp hm
  · intro p hp h0
    have hdvd : ∀ k ∈ q.support, (p : ℤ) ∣ f k := by
      intro k hk
      have := congrArg (fun x => x.coeff k) h0
      simpa [coeff_map, hcoeff, hk, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
    have h1 : (p : ℤ) ∣ 1 := hf1 ▸ Finset.dvd_gcd hdvd
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact hp.one_lt.ne' (by exact_mod_cast this)

private theorem polynomial_rings_dvd_of_mvpoly_poly_lem_40 {σ : Type*} {p : ℕ} (hp : p.Prime) {P Q : MvPolynomial σ ℤ}
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) (h : C (p : ℤ) ∣ P * Q) : C (p : ℤ) ∣ Q := by
  have := Fact.mk hp
  have key : ∀ R : MvPolynomial σ ℤ, C (p : ℤ) ∣ R ↔ R.map (Int.castRingHom (ZMod p)) = 0 :=
    fun R => C_dvd_iff_map_hom_eq_zero _ _
      (fun r => by rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]) R
  rw [key] at h ⊢
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hP

private theorem mvpoly_poly_dvd_lem_18 {σ : Type*} {P : MvPolynomial σ ℤ}
    (hP : ∀ p : ℕ, p.Prime → P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ∀ M : ℕ, 0 < M → ∀ Q R : MvPolynomial σ ℤ, C (M : ℤ) * Q = P * R → P ∣ Q := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM Q R h
  rcases eq_or_ne M 1 with rfl | h1
  · exact ⟨R, by simpa using h⟩
  obtain ⟨p, hp, M', rfl⟩ := Nat.exists_prime_and_dvd h1
  have hM' : 0 < M' := Nat.pos_of_mul_pos_left hM
  have hdvd : C (p : ℤ) ∣ P * R :=
    ⟨C (M' : ℤ) * Q, by rw [← h, Nat.cast_mul, C_mul, mul_assoc]⟩
  obtain ⟨R', rfl⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem_40 hp (hP p hp) hdvd
  have hp0 : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact_mod_cast hp.ne_zero
  refine ih M' ?_ hM' Q R' (mul_left_cancel₀ hp0 ?_)
  · nlinarith [hp.two_le]
  · rw [Nat.cast_mul, C_mul] at h
    linear_combination h

private theorem polynomial_rings_dvd_of_poly_inj_lem {σ : Type*} {P Q : MvPolynomial σ ℤ}
    (hP : ∀ p : ℕ, p.Prime → P.map (Int.castRingHom (ZMod p)) ≠ 0)
    (h : P.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ)) : P ∣ Q := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨N, r', hN, hr'⟩ := mvpoly_poly_eq_lem_1622 r
  refine mvpoly_poly_dvd_lem_18 hP N hN Q r' (mvpoly_poly_inj_prop_lem_6 ?_)
  simp only [map_mul, map_natCast, hr', hr]
  ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1028 {n : ℕ} {x : MvPolynomial (Fin n) ℚ}
    (h : IsUnit (rename Fin.succ x)) : IsUnit x := by
  simpa [killCompl_rename_app] using h.map (killCompl (R := ℚ) (Fin.succ_injective n))

private theorem poly_eq_of_mvpoly_lem_148 {R : Type*} [CommRing R] {n : ℕ}
    (c : MvPolynomial (Fin n) R) :
    finSuccEquiv R n (rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

theorem mvpoly_poly_eq_lem_1316 : IsMvpolyPolyExistsPred134 := by
  intro n F hF
  classical
  let : StrongNormalizationMonoid (MvPolynomial (Fin n) ℤ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid (MvPolynomial (Fin n) ℤ) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨c, hc⟩ : ∃ c, c = (finSuccEquiv ℤ n F).content := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, finSuccEquiv ℤ n F₁ = (finSuccEquiv ℤ n F).primPart :=
    ⟨_, (finSuccEquiv ℤ n).apply_symm_apply _⟩
  have hprim : (finSuccEquiv ℤ n F₁).IsPrimitive := hF₁ ▸ Polynomial.isPrimitive_primPart _
  have h_exists_hyp_268 : F = rename Fin.succ c * F₁ := by
    apply (finSuccEquiv ℤ n).injective
    rw [map_mul, poly_eq_of_mvpoly_lem_148, hF₁, hc]
    exact Polynomial.eq_C_content_mul_primPart _
  have mvpoly_poly_coeff_eq_lem_106 : F.map (Int.castRingHom ℚ) =
      rename Fin.succ (c.map (Int.castRingHom ℚ)) * F₁.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [h_exists_hyp_268]
    rw [map_mul, map_rename]
  have hsq := hF
  rw [mvpoly_poly_coeff_eq_lem_106] at hsq
  refine ⟨c, F₁, h_exists_hyp_268, ?_, hsq.of_mul_right, ?_, ?_⟩
  · intro x hx
    apply polynomial_rings_prop_of_mvpoly_poly_lem_1028
    apply hsq.of_mul_left
    have := map_dvd (rename (R := ℚ) Fin.succ) hx
    rwa [map_mul] at this
  · intro q hq
    have h0 := hq 0
    have h1 := hq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [map_rename] at h0
    exact hF q (by rw [mvpoly_poly_coeff_eq_lem_106]; exact mul_dvd_mul h0 h1)
  · intro q hq
    have h_finrank_ne_zero_hyp : F₁.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsq
      exact not_squarefree_zero hsq
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_dvd_iff] at hq
      exact h_finrank_ne_zero_hyp hq
    obtain ⟨N, q', hN, hq'⟩ := mvpoly_poly_eq_lem_1622 q
    have h_dvd_hyp_224 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have h_ne_zero_hyp_1986 : q' ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hq'
      exact hq'.elim h_dvd_hyp_224 polynomial_rings_eq_lem_1442
    obtain ⟨g, r, hg, rfl, hr⟩ := prime_zmod_ne_zero_of_mvpoly_poly_lem h_ne_zero_hyp_1986
    rw [map_mul, map_C, eq_intCast] at hq'
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg
    have h_dvd_hyp_178 : rename Fin.succ r ∣ F₁ := by
      apply polynomial_rings_dvd_of_poly_inj_lem
      · intro p hp h0
        rw [map_rename] at h0
        exact hr p hp (rename_injective _ (Fin.succ_injective n) (h0.trans (map_zero _).symm))
      · rw [map_rename]
        have : rename Fin.succ (r.map (Int.castRingHom ℚ)) ∣
            rename Fin.succ (C (g : ℚ) * r.map (Int.castRingHom ℚ)) :=
          map_dvd _ (dvd_mul_left _ _)
        rw [hq', map_mul, rename_C] at this
        exact ((Ne.isUnit h_dvd_hyp_224).map C).dvd_mul_left.mp (this.trans (mul_dvd_mul_left _ hq))
    have h_mem_hyp_258 := map_dvd (finSuccEquiv ℤ n) h_dvd_hyp_178
    rw [poly_eq_of_mvpoly_lem_148] at h_mem_hyp_258
    have h_le_hyp_10134 : IsUnit (r.map (Int.castRingHom ℚ)) := (hprim r h_mem_hyp_258).map _
    have hunit : IsUnit (C (N : ℚ) * q) := hq' ▸ ((Ne.isUnit hgq).map C).mul h_le_hyp_10134
    exact (IsUnit.mul_iff.mp hunit).2

end Corollaries.ArtinGaloisNs2296
