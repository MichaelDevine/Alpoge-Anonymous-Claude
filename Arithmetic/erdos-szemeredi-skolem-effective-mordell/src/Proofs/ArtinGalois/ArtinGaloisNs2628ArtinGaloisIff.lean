import Proofs.CoreArithmetic.CoreArithmeticUnitPart7

namespace ArtinGaloisNs2628

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 IntermediateField

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L]

open ArtinGaloisNs2322 in
theorem artin_galois_iff_of_finrank_ncard_lem {C : Type} [AddCommGroup C] (w : CoreArithmeticNs92 K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset AlgebraicNumbers, ∀ γ : CoreArithmeticNs92 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : CoreArithmeticNs92 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  obtain ⟨G, -, h2, h3, h4⟩ := core_arithmetic_iff_of_ncard_abs_lem w hf hc
  have h1 : IsArtinGaloisExistsPred498 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (artinGaloisDef_258 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, artin_galois_eq_lem_10526 h1,
      Subgroup.index_map_of_injective _ (inj_eq_lem_360 K), artin_galois_eq_lem_4354, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (artinGaloisDef_258 K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (artinGaloisDef_258 K γ)).symm.trans ?_
  rw [artin_galois_eq_lem_10526 h1, Subgroup.mem_map_iff_mem (inj_eq_lem_360 K)]

theorem artin_galois_mem_of_finrank_lem {ζ : AlgebraicNumbers} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : CoreArithmeticNs92 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : AlgebraicNumbers →+* AlgebraicNumbers).eqLocusField (RingHom.id AlgebraicNumbers)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

theorem abelian_heights_exists_lem_34 (z : CoreArithmeticNs1252 X π W φ l) (le : K ≤ L) (f : ∀ γ : CoreArithmeticNs92 L, SchemesCurvesNs922 ε π φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : CoreArithmeticNs92 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A), ¬ p ∣ N → N • P = 0 → ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • P = P) → ∀ N, ¬ p ∣ N → core_arithmetic_prop_lem_394 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, finrankDef_12, law⟩ := z.schemes_curves_eq_lem_2
  let w : CoreArithmeticNs92 L →* AddMonoid.End (SchemesCurvesNs36.CoreArithmeticNs1034 A) :=
    (DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le)
  let ρ : ι → PolynomialRingsStruct384 n →+ SchemesCurvesNs36.CoreArithmeticNs1034 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N MatrixLinearNs996
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n := z.low
  have up : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_12698 w ρ (PolynomialRingsNs410.MatrixLinearNs2444 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, val_iff_lem_160⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := 2) l z.iso.ne
  have fx : ∀ γ : CoreArithmeticNs92 L, (∀ (j : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A), 2 ^ j • P = 0 → ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • P = P) →
      ∀ j, core_arithmetic_prop_lem_394 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem_2 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := val_iff_lem_160
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have IsIntegralExistsPred : MatrixLinearOneNs2 ε θ Φ := by
    refine core_arithmetic_prop_lem_2664 finrankDef_12 ⟨fun γ N MatrixLinearNs996 => ?_, fun N MatrixLinearNs996 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N MatrixLinearNs996
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : MatrixLinearNs1568 n N × ι => CoreArithmeticNs1650.SchemesCurvesNs450.schemes_curves_mem_lem_188 (ρ x.2 (polynomialRingsDef_1072 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := PolynomialRingsNs410.PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 MatrixLinearNs996 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.abs_lt_lem_418.polynomial_rings_eq_zero_of_inj_lem_4.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, IsIntegralExistsPred, finrankDef_12⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n) = x • (p ^ s • a : PolynomialRingsStruct384 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ArtinGaloisNs2628
