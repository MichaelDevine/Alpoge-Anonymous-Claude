module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] {W : WeierstrassCurve K}

private lemma abelian_heights_eq_lem_714 {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some x' y' h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
      simp [h]

private lemma prime_eq_zero_lem_56 (P : W.toAffine.Point) : (-P).xRep 0 = P.xRep 0 := by
  rw [Affine.Point.xRep_neg]

private lemma abelian_heights_eq_zero_of_prime_lem_10 {G : Type} [AddCommGroup G] {p k : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hk : k = 2 ∨ k = 3) {R : G} (hR : p • R = 0) (h_le_hyp_14672 : k • R = 0) : R = 0 := by
  by_contra h
  have := Fact.mk hp
  have ho : addOrderOf R = p := addOrderOf_eq_prime hR h
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h_le_hyp_14672
  rw [ho] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma abelian_heights_eq_zero_lem_100 {G : Type} [AddCommGroup G] {p n : ℕ} {P : G}
    (hP : p • P = 0) (h : p ∣ n) : n • P = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_of_nsmul_eq_zero hP).trans h)

private lemma abelian_heights_dvd_of_prime_lem_14 {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : a ^ 2 + b ^ 2 = p ∨ a ^ 2 - a * b + b ^ 2 = p) : ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ a := by
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have both : (p : ℤ) ∣ a → (p : ℤ) ∣ b → False := by
    rintro ⟨a', rfl⟩ ⟨b', rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (p : ℤ) * (p * N) = p * 1 := by
      rcases h with h | h
      · exact ⟨a' ^ 2 + b' ^ 2, by linear_combination h⟩
      · exact ⟨a' ^ 2 - a' * b' + b' ^ 2, by linear_combination h⟩
    have := Int.eq_one_of_mul_eq_one_right hp0 (mul_left_cancel₀ hp1 hN)
    exact hp.one_lt.ne' (by exact_mod_cast this)
  constructor
  · intro hb
    refine both (h_step_hyp_57490.dvd_of_dvd_pow (n := 2) ?_) hb
    rcases h with h | h
    · have : a ^ 2 = p - b ^ 2 := by linear_combination h
      rw [this]; exact dvd_sub dvd_rfl (dvd_pow hb two_ne_zero)
    · have : a ^ 2 = p + a * b - b ^ 2 := by linear_combination h
      rw [this]
      exact dvd_sub (dvd_add dvd_rfl (dvd_mul_of_dvd_right hb _)) (dvd_pow hb two_ne_zero)
  · intro ha
    refine both ha (h_step_hyp_57490.dvd_of_dvd_pow (n := 2) ?_)
    rcases h with h | h
    · have : b ^ 2 = p - a ^ 2 := by linear_combination h
      rw [this]; exact dvd_sub dvd_rfl (dvd_pow ha two_ne_zero)
    · have : b ^ 2 = p + a * b - a ^ 2 := by linear_combination h
      rw [this]
      exact dvd_sub (dvd_add dvd_rfl (dvd_mul_of_dvd_left ha _)) (dvd_pow ha two_ne_zero)

private lemma abelian_heights_lt_of_prime_lem_2 {p : ℕ} (hp : p.Prime) {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    ∃ l : ℕ, l < p ∧ (p : ℤ) ∣ a + b * l := by
  have := Fact.mk hp
  refine ⟨((-(a : ZMod p)) * (b : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have polynomial_rings_eq_lem_496 : (b : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

private lemma abelian_heights_eq_of_prime_lem_30 [CharZero K] {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (f : W.toAffine.Point →+ W.toAffine.Point) (hinj : ∀ P, P ≠ 0 → f P ≠ 0)
    (hf : ∀ P, P ≠ 0 → (f P).xRep 0 = -P.xRep 0)
    (hx0 : ∀ P : W.toAffine.Point, P ≠ 0 → P.xRep 0 = 0 → 2 • P = 0)
    {P : W.toAffine.Point} (hPp : p • P = 0) : f (f P) = -P := by
  by_cases hP : P = 0
  · simp [hP]
  have hx2 : ∀ R : W.toAffine.Point, p • R = 0 → R ≠ 0 → R.xRep 0 ≠ -R.xRep 0 := by
    intro R hR h_step_hyp_14068 h
    have : R.xRep 0 = 0 := by linear_combination h / 2
    exact h_step_hyp_14068 (abelian_heights_eq_zero_of_prime_lem_10 hp h5 (Or.inl rfl) hR (hx0 R h_step_hyp_14068 this))
  have hfP := hinj P hP
  have hx : (f (f P)).xRep 0 = P.xRep 0 := by rw [hf _ hfP, hf _ hP, neg_neg]
  rcases abelian_heights_eq_lem_714 (hinj _ hfP) hP hx with h | h
  · exfalso
    have hfR : f (f P + P) = f P + P := by rw [map_add, h, add_comm]
    have h_step_hyp_29856 : p • (f P + P) = 0 := by rw [smul_add, ← map_nsmul, hPp, map_zero, zero_add]
    by_cases hR : f P + P = 0
    · have hneg : f P = -P := eq_neg_of_add_eq_zero_left hR
      apply hx2 P hPp hP
      rw [← hf P hP, hneg, prime_eq_zero_lem_56]
    · apply hx2 _ h_step_hyp_29856 hR
      conv_lhs => rw [← hfR]
      exact hf _ hR
  · exact h

private lemma abelian_heights_eq_lem_812 {θ : K} (hθ : θ ^ 2 + θ + 1 = 0)
    (f : W.toAffine.Point →+ W.toAffine.Point) (hinj : ∀ P, P ≠ 0 → f P ≠ 0)
    (hf : ∀ P, P ≠ 0 → (f P).xRep 0 = θ * P.xRep 0) (P : W.toAffine.Point) :
    f (f (f P)) = P ∨ f (f (f P)) = -P := by
  by_cases hP : P = 0
  · left; simp [hP]
  have h1 := hinj P hP
  have h2 := hinj _ h1
  apply abelian_heights_eq_lem_714 (hinj _ h2) hP
  rw [hf _ h2, hf _ h1, hf _ hP]
  linear_combination (θ - 1) * P.xRep 0 * hθ

private lemma abelian_heights_eq_zero_of_prime_lem_2 {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (f : G →+ G) (matrix_linear_eq_lem_7668 : ∀ P : G, p • P = 0 → f (f (f P)) = P ∨ f (f (f P)) = -P) :
    (∀ P : G, p • P = 0 → f (f (f P)) = P) ∨ (∀ P : G, p • P = 0 → f (f (f P)) = -P) := by
  by_contra h
  push Not at h
  obtain ⟨⟨P₁, hP₁, h₁⟩, ⟨P₂, hP₂, h₂⟩⟩ := h
  have e₁ : f (f (f P₁)) = -P₁ := (matrix_linear_eq_lem_7668 P₁ hP₁).resolve_left h₁
  have e₂ : f (f (f P₂)) = P₂ := (matrix_linear_eq_lem_7668 P₂ hP₂).resolve_right h₂
  have h12 : p • (P₁ + P₂) = 0 := by rw [smul_add, hP₁, hP₂, add_zero]
  rcases matrix_linear_eq_lem_7668 _ h12 with h | h
  · simp only [map_add, e₁, e₂] at h
    have h2 : (2 : ℕ) • P₁ = 0 := by
      calc (2 : ℕ) • P₁ = (P₁ + P₂) - (-P₁ + P₂) := by abel
        _ = 0 := by rw [← h, sub_self]
    have := abelian_heights_eq_zero_of_prime_lem_10 hp h5 (Or.inl rfl) hP₁ h2
    exact h₁ (by rw [this]; simp)
  · simp only [map_add, e₁, e₂] at h
    have h2 : (2 : ℕ) • P₂ = 0 := by
      calc (2 : ℕ) • P₂ = (-P₁ + P₂) - -(P₁ + P₂) := by abel
        _ = 0 := by rw [h, sub_self]
    have := abelian_heights_eq_zero_of_prime_lem_10 hp h5 (Or.inl rfl) hP₂ h2
    exact h₂ (by rw [this]; simp)

private lemma abelian_heights_eq_zero_of_prime_lem_8 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {θ : K}
    (h_le_hyp_10488 : θ ≠ 1) (f : W.toAffine.Point →+ W.toAffine.Point)
    (hf : ∀ P, P ≠ 0 → (f P).xRep 0 = θ * P.xRep 0)
    (hx0 : ∀ P : W.toAffine.Point, P ≠ 0 → P.xRep 0 = 0 → 3 • P = 0)
    (h_step_hyp_44570 : ∀ P : W.toAffine.Point, p • P = 0 → f (f (f P)) = P)
    {P : W.toAffine.Point} (hPp : p • P = 0) : f (f P) + f P + P = 0 := by
  by_contra hR
  have hfp : ∀ Q : W.toAffine.Point, p • Q = 0 → p • f Q = 0 := fun Q hQ => by
    rw [← map_nsmul, hQ, map_zero]
  have hfR : f (f (f P) + f P + P) = f (f P) + f P + P := by
    simp only [map_add, h_step_hyp_44570 P hPp]; abel
  have h_step_hyp_29856 : p • (f (f P) + f P + P) = 0 := by
    rw [smul_add, smul_add, hfp _ (hfp _ hPp), hfp _ hPp, hPp, add_zero, add_zero]
  have hx : (f (f P) + f P + P).xRep 0 = 0 := by
    have h := hf _ hR
    rw [hfR] at h
    have : (θ - 1) * (f (f P) + f P + P).xRep 0 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h_le_hyp_10488)
  exact hR (abelian_heights_eq_zero_of_prime_lem_10 hp h5 (Or.inr rfl) h_step_hyp_29856 (hx0 _ hR hx))

theorem abelian_heights_prop_of_prime_lem_36 [CharZero K] {j₀ a b : ℤ} {p : ℕ} {θ : K} (hp : p.Prime) (h5 : 5 ≤ p)
    (hab : (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p))
    (e : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point ≃+ (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = abelianHeightsDef_506 j₀ θ (P.xRep 0))
    (hx0 : ∀ P : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point, P ≠ 0 → P.xRep 0 = 0 →
      (if j₀ = 1728 then 2 else 3) • P = 0)
    (P : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point) (hP : P ≠ 0) (hPp : p • P = 0) :
    ∃ (a' b' : ℤ) (l : ℕ) (Q : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point),
      IsAbelianHeightsEqZeroPred p j₀ a' b' l θ ∧ 0 < l ∧ l < p ∧ addOrderOf Q = p ∧
        (l • Q).xRep 0 = abelianHeightsDef_506 j₀ θ (Q.xRep 0) := by
  have := Fact.mk hp
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hinj : ∀ Q, Q ≠ 0 → e Q ≠ 0 := fun Q hQ h =>
    hQ (e.injective (h.trans (map_zero e).symm))
  rcases hab with ⟨hj, hθ, hab⟩ | ⟨hj, hθ, hab⟩
  · subst hj
    have hf : ∀ Q, Q ≠ 0 → (e.toAddMonoidHom Q).xRep 0 = -Q.xRep 0 := fun Q hQ => by
      simpa [abelianHeightsDef_506] using he Q hQ
    have h_ne_zero_hyp_2016 : ∀ Q : (abelianHeightsDef_358 1728 (0 : K)).toAffine.Point, Q ≠ 0 → Q.xRep 0 = 0 →
        2 • Q = 0 := fun Q hQ h => by
      simpa using hx0 Q hQ h
    obtain ⟨hnb, hna⟩ := abelian_heights_dvd_of_prime_lem_14 hp (Or.inl hab)
    obtain ⟨l, combinatorics_graph_ne_zero_lem_98, hdvd⟩ := abelian_heights_lt_of_prime_lem_2 hp hnb
    have h_ne_zero_hyp_608 : 0 < l := Nat.pos_of_ne_zero fun h => hna (by simpa [h] using hdvd)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      have h1 : (p : ℤ) ∣ b ^ 2 * ((l : ℤ) ^ 2 + 1) := by
        have : b ^ 2 * ((l : ℤ) ^ 2 + 1) = (a + b * l) * (b * l - a) + p := by
          rw [← hab]; ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hdvd _) dvd_rfl
      exact (h_step_hyp_57490.dvd_or_dvd h1).resolve_left fun h => hnb (h_step_hyp_57490.dvd_of_dvd_pow h)
    have h_le_hyp_5980 : p ∣ l * l + 1 :=
      Int.natCast_dvd_natCast.mp (by push_cast; convert polynomial_rings_mem_of_mvpoly_poly_lem_170 using 1; ring)
    have hll : (l * l) • P = -P :=
      eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact abelian_heights_eq_zero_lem_100 hPp h_le_hyp_5980)
    have hsq := abelian_heights_eq_of_prime_lem_30 hp h5 e.toAddMonoidHom hinj hf h_ne_zero_hyp_2016 hPp
    have hQp : p • (e P + l • P) = 0 := by
      rw [smul_add, ← map_nsmul, hPp, map_zero, zero_add, smul_comm, hPp, smul_zero]
    have h_step_hyp_368 : e (e P + l • P) = l • (e P + l • P) := by
      have h' : e (e P) = -P := hsq
      rw [map_add, map_nsmul, h', smul_add, smul_smul, hll]
      abel
    have hprime : IsAbelianHeightsEqZeroPred p 1728 a b l θ := ⟨Or.inl ⟨rfl, hθ, hab, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩, hdvd⟩
    by_cases hQ : e P + l • P = 0
    · refine ⟨a, b, l, P, hprime, h_ne_zero_hyp_608, combinatorics_graph_ne_zero_lem_98, addOrderOf_eq_prime hPp hP, ?_⟩
      have hneg : e P = -(l • P) := eq_neg_of_add_eq_zero_left hQ
      rw [← prime_eq_zero_lem_56 (l • P), ← hneg]
      exact he P hP
    · refine ⟨a, b, l, _, hprime, h_ne_zero_hyp_608, combinatorics_graph_ne_zero_lem_98, addOrderOf_eq_prime hQp hQ, ?_⟩
      rw [← h_step_hyp_368]
      exact he _ hQ
  · subst hj
    have h_le_hyp_10488 : θ ≠ 1 := by
      rintro rfl
      norm_num at hθ
    have hf : ∀ Q, Q ≠ 0 → (e.toAddMonoidHom Q).xRep 0 = θ * Q.xRep 0 := fun Q hQ => by
      simpa [abelianHeightsDef_506] using he Q hQ
    have h_ne_zero_hyp_2016 : ∀ Q : (abelianHeightsDef_358 0 (0 : K)).toAffine.Point, Q ≠ 0 → Q.xRep 0 = 0 →
        3 • Q = 0 := fun Q hQ h => by
      simpa using hx0 Q hQ h
    obtain ⟨f, hfinj, hfx, h_step_hyp_44570, hfe⟩ : ∃ f : (abelianHeightsDef_358 0 (0 : K)).toAffine.Point →+
        (abelianHeightsDef_358 0 (0 : K)).toAffine.Point, (∀ Q, Q ≠ 0 → f Q ≠ 0) ∧
        (∀ Q, Q ≠ 0 → (f Q).xRep 0 = θ * Q.xRep 0) ∧
        (∀ Q, p • Q = 0 → f (f (f Q)) = Q) ∧ ∀ Q, (f Q).xRep 0 = (e Q).xRep 0 := by
      rcases abelian_heights_eq_zero_of_prime_lem_2 hp h5 e.toAddMonoidHom
          (fun Q _ => abelian_heights_eq_lem_812 hθ _ hinj hf Q) with h | h
      · exact ⟨e.toAddMonoidHom, hinj, hf, h, fun Q => rfl⟩
      · refine ⟨-e.toAddMonoidHom, fun Q hQ => by simpa using hinj Q hQ,
          fun Q hQ => by simpa [prime_eq_zero_lem_56] using hf Q hQ, fun Q hQ => ?_,
          fun Q => by simp [prime_eq_zero_lem_56]⟩
        have := h Q hQ
        simp only [AddMonoidHom.neg_apply, map_neg, neg_neg, AddEquiv.coe_toAddMonoidHom] at this ⊢
        rw [this, neg_neg]
    obtain ⟨hnb, hna⟩ := abelian_heights_dvd_of_prime_lem_14 hp (Or.inr hab)
    obtain ⟨l, combinatorics_graph_ne_zero_lem_98, hdvd⟩ := abelian_heights_lt_of_prime_lem_2 hp hnb
    have h_ne_zero_hyp_608 : 0 < l := Nat.pos_of_ne_zero fun h => hna (by simpa [h] using hdvd)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      have h1 : (p : ℤ) ∣ b ^ 2 * ((l : ℤ) ^ 2 + l + 1) := by
        have : b ^ 2 * ((l : ℤ) ^ 2 + l + 1) = (a + b * l) * (b * l - a + b) + p := by
          rw [← hab]; ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_left hdvd _) dvd_rfl
      exact (h_step_hyp_57490.dvd_or_dvd h1).resolve_left fun h => hnb (h_step_hyp_57490.dvd_of_dvd_pow h)
    have h_le_hyp_5980 : p ∣ l * (1 + l) + 1 :=
      Int.natCast_dvd_natCast.mp (by push_cast; convert polynomial_rings_mem_of_mvpoly_poly_lem_170 using 1; ring)
    have hll : (l * (1 + l)) • P = -P :=
      eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact abelian_heights_eq_zero_lem_100 hPp h_le_hyp_5980)
    have hR := abelian_heights_eq_zero_of_prime_lem_8 hp h5 h_le_hyp_10488 f hfx h_ne_zero_hyp_2016 h_step_hyp_44570 hPp
    have hff : f (f P) = -f P - P := by
      rw [← sub_eq_zero, ← hR]; abel
    have hQp : p • (f P + (1 + l) • P) = 0 := by
      rw [smul_add, ← map_nsmul, hPp, map_zero, zero_add, smul_comm, hPp, smul_zero]
    have h_mem_hyp_2654 : f (f P + (1 + l) • P) = l • (f P + (1 + l) • P) := by
      rw [map_add, map_nsmul, hff, smul_add, smul_smul, hll, add_nsmul, one_nsmul]
      abel
    by_cases hQ : f P + (1 + l) • P = 0
    · have val_fld_1682 : l + 1 < p := by
        by_contra hle
        have h_step_hyp_58058 : (l : ℤ) = p - 1 := by omega
        have h1 : (p : ℤ) ∣ 1 := by
          have : (l : ℤ) ^ 2 + l + 1 = p * (p - 1) + 1 := by rw [h_step_hyp_58058]; ring
          rw [this] at polynomial_rings_mem_of_mvpoly_poly_lem_170
          exact (Int.dvd_add_right (dvd_mul_right _ _)).mp polynomial_rings_mem_of_mvpoly_poly_lem_170
        exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
      have hcast : ((p - 1 - l : ℕ) : ℤ) = p - 1 - l := by omega
      refine ⟨a - b, -b, p - 1 - l, P, ⟨Or.inr ⟨rfl, hθ, by linear_combination hab, ?_⟩, ?_⟩,
        by omega, by omega, addOrderOf_eq_prime hPp hP, ?_⟩
      · rw [hcast]
        have : ((p : ℤ) - 1 - l) ^ 2 + (p - 1 - l) + 1 =
            (l ^ 2 + l + 1) + p * (p - 2 * (1 + l) + 1) := by ring
        rw [this]; exact dvd_add polynomial_rings_mem_of_mvpoly_poly_lem_170 (dvd_mul_right _ _)
      · rw [hcast]
        have : a - b + -b * ((p : ℤ) - 1 - l) = (a + b * l) - p * b := by ring
        rw [this]; exact dvd_sub hdvd (dvd_mul_right _ _)
      · have hsum : (p - 1 - l) • P + (1 + l) • P = 0 := by
          rw [← add_nsmul, show p - 1 - l + (1 + l) = p by omega, hPp]
        have h1 : (p - 1 - l) • P = f P := by
          rw [eq_neg_of_add_eq_zero_left hsum, eq_neg_of_add_eq_zero_left hQ]
        rw [h1, hfe, he P hP]
    · refine ⟨a, b, l, _, ⟨Or.inr ⟨rfl, hθ, hab, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩, hdvd⟩, h_ne_zero_hyp_608, combinatorics_graph_ne_zero_lem_98,
        addOrderOf_eq_prime hQp hQ, ?_⟩
      rw [← h_mem_hyp_2654, hfx _ hQ]
      simp [abelianHeightsDef_506]

end Corollaries
