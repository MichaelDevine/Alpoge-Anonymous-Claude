module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma abelian_heights_eq_lem_988 (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma abelian_heights_prop_lem_286 (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : IsAbelianHeightsEqZeroPred10 W P) : IsAbelianHeightsEqZeroPred10 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [abelian_heights_eq_lem_988, h1], by simp [abelian_heights_eq_lem_988, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma abelian_heights_prop_lem_170 (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : IsAbelianHeightsExistsPred234 W P Q S) :
    IsAbelianHeightsExistsPred234 (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h
  refine ⟨l.map f, n.map f, by simp [abelian_heights_eq_lem_988, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) core_arithmetic_eq_lem_23628

private lemma abelian_heights_prop_lem_670 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : IsAbelianHeightsEqZeroPred10 W P) :
    IsAbelianHeightsEqZeroPred10 W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma deriv_eq_lem_542 (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma abelian_heights_prop_lem_144 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : IsDerivEqZeroPred4 W P φ) :
    IsDerivEqZeroPred4 W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : abelianHeightsDef_640 W (expand q hq P.1, expand q hq P.2) = expand q hq (abelianHeightsDef_640 W P) := by
    simp [abelianHeightsDef_640, expand_C, map_ofNat]
  rw [hu, deriv_eq_lem_542, deriv_eq_lem_542, ← h2, map_mul]
  ring

end Maps

section ConvexMeasureNs564

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def AbelianHeightsMapsNs (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, IsAbelianHeightsEqPred682 W P φ ∧
    PolynomialRingsRepresentsNs (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma inj_zmod_eq_lem_10 : AbelianHeightsMapsNs W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma AbelianHeightsMapsNs.matrix_det_eq_lem_112 (hT : AbelianHeightsStruct56) (hL : AbelianHeightsStruct136) (hE : InjStruct56)
    (hC : InjStruct54) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : AbelianHeightsMapsNs W p ι φ R) (h₂ : AbelianHeightsMapsNs W p ι ψ S) :
    AbelianHeightsMapsNs W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, h_lt_hyp_898⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have h_step_hyp_6192 := abelian_heights_prop_lem_286 (Int.castRingHom ℚ) hT'
  have diff_on_diff_exists_lem_8 := hL ℚ _ _ _ _ φ ψ (abelian_heights_prop_lem_286 _ hP) (abelian_heights_prop_lem_286 _ hQ) h_step_hyp_6192
    (abelian_heights_prop_lem_170 _ hcol) hφ hψ
  have h_mem_hyp_2734 := abelian_heights_prop_lem_286 (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ h_mem_hyp_2734).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (abelian_heights_prop_lem_286 _ hP) (abelian_heights_prop_lem_286 _ hQ)
    h_mem_hyp_2734 (abelian_heights_prop_lem_170 _ hcol) hPR h_lt_hyp_898 hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', diff_on_diff_exists_lem_8⟩, hU' ▸ hU⟩

private lemma AbelianHeightsMapsNs.mvpoly_poly_eq_lem_14 (hT : AbelianHeightsStruct56) (hL : AbelianHeightsStruct136) (hE : InjStruct56)
    (hC : InjStruct54) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : AbelianHeightsMapsNs W p ι φ R) : AbelianHeightsMapsNs W p ι (-φ) (-R) := by
  simpa using h.matrix_det_eq_lem_112 hT hL hE hC hι (inj_zmod_eq_lem_10 W p ι)

private lemma AbelianHeightsMapsNs.add (hT : AbelianHeightsStruct56) (hL : AbelianHeightsStruct136) (hE : InjStruct56)
    (hC : InjStruct54) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : AbelianHeightsMapsNs W p ι φ R) (h₂ : AbelianHeightsMapsNs W p ι ψ S) :
    AbelianHeightsMapsNs W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.matrix_det_eq_lem_112 hT hL hE hC hι h₂).mvpoly_poly_eq_lem_14 hT hL hE hC hι)

private lemma AbelianHeightsMapsNs.combinatorics_graph_prop_lem (hT : AbelianHeightsStruct56) (hL : AbelianHeightsStruct136) (hE : InjStruct56)
    (hC : InjStruct54) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : AbelianHeightsMapsNs W p ι φ R) (m : ℤ) : AbelianHeightsMapsNs W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using inj_zmod_eq_lem_10 W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.mvpoly_poly_eq_lem_14 hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma AbelianHeightsMapsNs.sum_exists_lem_8 (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : AbelianHeightsMapsNs W p ι φ R) :
    AbelianHeightsMapsNs W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨abelian_heights_prop_lem_670 p hp hP, ?_⟩, ?_⟩
  · simpa using abelian_heights_prop_lem_144 p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma AbelianHeightsMapsNs.deep (hD : IsPrimeCoeffDvdPred) {ψ : ℚ⟦X⟧} (h : AbelianHeightsMapsNs W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma prime_coeff_dvd_of_inj_zmod_lem (hT : AbelianHeightsStruct56) (hL : AbelianHeightsStruct136)
    (hE : InjStruct56) (hC : InjStruct54) (hG : IsPrimeZmodLePred10) (hB : IsPrimeZmodEqZeroPred2)
    (hD : IsPrimeCoeffDvdPred) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : IsAbelianHeightsEqPred682 W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-cardZmodDef W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      abelianHeightsDef_278 W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have h_mem_hyp_1110 := abelian_heights_prop_lem_286 (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ h_mem_hyp_1110).1
  have h0 : AbelianHeightsMapsNs W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.sum_exists_lem_8 F hF
  have h2 := h1.sum_exists_lem_8 F hF
  have hc : AbelianHeightsMapsNs W p ι _ (primeZmodDef_34 (W.map (Int.castRingHom (ZMod p))) F p
      (-cardZmodDef W p) (abelianHeightsDef_278 W p) R) :=
    ((h0.combinatorics_graph_prop_lem hT hL hE hC hι p).add hT hL hE hC hι
      (h1.combinatorics_graph_prop_lem hT hL hE hC hι (-cardZmodDef W p))).add hT hL hE hC hι
      (h2.combinatorics_graph_prop_lem hT hL hE hC hι (abelianHeightsDef_278 W p))
  have hz : primeZmodDef_34 (W.map (Int.castRingHom (ZMod p))) F p (-cardZmodDef W p)
      (abelianHeightsDef_278 W p) R = 0 := by
    by_cases h_step_hyp_23802 : (p : ℤ) ∣ W.Δ
    · simpa [abelianHeightsDef_278, h_step_hyp_23802] using (hB W p h_step_hyp_23802).2 K F hF R
    · have hε : abelianHeightsDef_278 W p = 1 := by simp [abelianHeightsDef_278, h_step_hyp_23802]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [primeZmodDef_34]
      have matrix_linear_mem_lem_1702 := (hE (ZMod p) K _ ι hι _ h_mem_hyp_1110).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p h_step_hyp_23802).2 K F hF x y hxy matrix_linear_mem_lem_1702
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize primeZmodDef_34 _ F p (-cardZmodDef W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (abelian_heights_prop_lem_286 _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end ConvexMeasureNs564

private lemma coeff_prop_of_sum_lem_2 (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-cardZmodDef W p) • PowerSeries.expand p hp φ +
      abelianHeightsDef_278 W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then cardZmodDef W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then abelianHeightsDef_278 W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem abelian_heights_eq_lem_2740 : IsAbelianHeightsEqPred744 := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := prime_coeff_dvd_of_inj_zmod_lem hT hL hE hC hG hB hD hι F hF hP n
  rwa [coeff_prop_of_sum_lem_2] at this

end Corollaries
