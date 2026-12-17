module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma eq_of_power_series_ring_hom_lem (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma of_weierstrass_power_series_lem_7 (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : weierstrassPowerSeriesDef_6 W P) : weierstrassPowerSeriesDef_6 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [eq_of_power_series_ring_hom_lem, h1], by simp [eq_of_power_series_ring_hom_lem, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma of_weierstrass_power_series_lem_4 (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : weierstrassPowerSeriesDef_9 W P Q S) :
    weierstrassPowerSeriesDef_9 (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, aux_sym_10106⟩ := h
  refine ⟨l.map f, n.map f, by simp [eq_of_power_series_ring_hom_lem, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) aux_sym_10106

private lemma of_weierstrass_power_series_lem_15 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : weierstrassPowerSeriesDef_6 W P) :
    weierstrassPowerSeriesDef_6 W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma power_series_lem_8 (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma of_weierstrass_power_series_lem_3 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : weierstrassPowerSeriesDef_4 W P φ) :
    weierstrassPowerSeriesDef_4 W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : weierstrassPowerSeriesDef_11 W (expand q hq P.1, expand q hq P.2) = expand q hq (weierstrassPowerSeriesDef_11 W P) := by
    simp [weierstrassPowerSeriesDef_11, expand_C, map_ofNat]
  rw [hu, power_series_lem_8, power_series_lem_8, ← h2, map_mul]
  ring

end Maps

section AuxNs1888

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def AuxNs4127 (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, weierstrassPowerSeriesDef_8 W P φ ∧
    AuxNs352 (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma aux_lem_19173 : AuxNs4127 W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma AuxNs4127.aux_sym_4326 (hT : weierstrassPowerSeriesDef_3) (hL : weierstrassPowerSeriesDef_7) (hE : weierstrassPowerSeriesAlgHomDef_2)
    (hC : weierstrassPowerSeriesAlgHomDef) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : AuxNs4127 W p ι φ R) (h₂ : AuxNs4127 W p ι ψ S) :
    AuxNs4127 W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, h_step_22712⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have h_step_5398 := of_weierstrass_power_series_lem_7 (Int.castRingHom ℚ) hT'
  have aux_sym_5417 := hL ℚ _ _ _ _ φ ψ (of_weierstrass_power_series_lem_7 _ hP) (of_weierstrass_power_series_lem_7 _ hQ) h_step_5398
    (of_weierstrass_power_series_lem_4 _ hcol) hφ hψ
  have h_step_35489 := of_weierstrass_power_series_lem_7 (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ h_step_35489).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (of_weierstrass_power_series_lem_7 _ hP) (of_weierstrass_power_series_lem_7 _ hQ)
    h_step_35489 (of_weierstrass_power_series_lem_4 _ hcol) hPR h_step_22712 hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', aux_sym_5417⟩, hU' ▸ hU⟩

private lemma AuxNs4127.aux_sym_191 (hT : weierstrassPowerSeriesDef_3) (hL : weierstrassPowerSeriesDef_7) (hE : weierstrassPowerSeriesAlgHomDef_2)
    (hC : weierstrassPowerSeriesAlgHomDef) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : AuxNs4127 W p ι φ R) : AuxNs4127 W p ι (-φ) (-R) := by
  simpa using h.aux_sym_4326 hT hL hE hC hι (aux_lem_19173 W p ι)

private lemma AuxNs4127.add (hT : weierstrassPowerSeriesDef_3) (hL : weierstrassPowerSeriesDef_7) (hE : weierstrassPowerSeriesAlgHomDef_2)
    (hC : weierstrassPowerSeriesAlgHomDef) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : AuxNs4127 W p ι φ R) (h₂ : AuxNs4127 W p ι ψ S) :
    AuxNs4127 W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.aux_sym_4326 hT hL hE hC hι h₂).aux_sym_191 hT hL hE hC hι)

private lemma AuxNs4127.aux_sym_128 (hT : weierstrassPowerSeriesDef_3) (hL : weierstrassPowerSeriesDef_7) (hE : weierstrassPowerSeriesAlgHomDef_2)
    (hC : weierstrassPowerSeriesAlgHomDef) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : AuxNs4127 W p ι φ R) (m : ℤ) : AuxNs4127 W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using aux_lem_19173 W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.aux_sym_191 hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma AuxNs4127.aux_decl_412 (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : AuxNs4127 W p ι φ R) :
    AuxNs4127 W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨of_weierstrass_power_series_lem_15 p hp hP, ?_⟩, ?_⟩
  · simpa using of_weierstrass_power_series_lem_3 p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma AuxNs4127.deep (hD : weierstrassPowerSeriesPrimeDef) {ψ : ℚ⟦X⟧} (h : AuxNs4127 W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma power_series_prime_of_alg_hom_lem (hT : weierstrassPowerSeriesDef_3) (hL : weierstrassPowerSeriesDef_7)
    (hE : weierstrassPowerSeriesAlgHomDef_2) (hC : weierstrassPowerSeriesAlgHomDef) (hG : weierstrassAlgHomZmodDef_11) (hB : weierstrassAlgHomZmodDef_10)
    (hD : weierstrassPowerSeriesPrimeDef) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : weierstrassPowerSeriesDef_8 W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-aux_sym_1277 W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      aux_sym_3242 W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have h_step_13890 := of_weierstrass_power_series_lem_7 (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ h_step_13890).1
  have h0 : AuxNs4127 W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.aux_decl_412 F hF
  have h2 := h1.aux_decl_412 F hF
  have hc : AuxNs4127 W p ι _ (weierstrassAlgHomZmodDef_9 (W.map (Int.castRingHom (ZMod p))) F p
      (-aux_sym_1277 W p) (aux_sym_3242 W p) R) :=
    ((h0.aux_sym_128 hT hL hE hC hι p).add hT hL hE hC hι
      (h1.aux_sym_128 hT hL hE hC hι (-aux_sym_1277 W p))).add hT hL hE hC hι
      (h2.aux_sym_128 hT hL hE hC hι (aux_sym_3242 W p))
  have hz : weierstrassAlgHomZmodDef_9 (W.map (Int.castRingHom (ZMod p))) F p (-aux_sym_1277 W p)
      (aux_sym_3242 W p) R = 0 := by
    by_cases h_step_21078 : (p : ℤ) ∣ W.Δ
    · simpa [aux_sym_3242, h_step_21078] using (hB W p h_step_21078).2 K F hF R
    · have hε : aux_sym_3242 W p = 1 := by simp [aux_sym_3242, h_step_21078]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [weierstrassAlgHomZmodDef_9]
      have aux_sym_6778 := (hE (ZMod p) K _ ι hι _ h_step_13890).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p h_step_21078).2 K F hF x y hxy aux_sym_6778
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize weierstrassAlgHomZmodDef_9 _ F p (-aux_sym_1277 W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (of_weierstrass_power_series_lem_7 _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end AuxNs1888

private lemma coeff_lem_13 (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-aux_sym_1277 W p) • PowerSeries.expand p hp φ +
      aux_sym_3242 W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then aux_sym_1277 W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then aux_sym_3242 W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem aux_lem_28287 : auxDef_8832 := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := power_series_prime_of_alg_hom_lem hT hL hE hC hG hB hD hι F hF hP n
  rwa [coeff_lem_13] at this

end AuxNs3019
