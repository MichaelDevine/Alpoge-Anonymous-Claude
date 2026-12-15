module

public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Polynomial IntermediateField
open Corollaries.Curves Corollaries.WittSubspaceNs402

variable {F : Type} [Field F]

private lemma val_eq_of_prime_spectrum_lem_48 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F E c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have h3 : O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) := h3.symm
    _ ≤ O.valuation (algebraMap F E c) * 1 := by gcongr
    _ = O.valuation (algebraMap F E c) := mul_one _

private lemma artin_galois_eq_of_val_lem_2 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (val_eq_of_prime_spectrum_lem_48 hO (sub_ne_zero.2 hab))

private lemma witt_subspace_eq_lem_2454 (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma artin_galois_prop_of_deriv_prod_lem [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : PolyDerivStruct2)
    (hlift : IsArtinGaloisExistsPred92) (h_step_hyp_57620 : ValStruct6) {G : F[X][X]} {t y : K}
    (hG : IsModel G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (norm_le_lem_480 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (h_step_hyp_57614 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ points_2 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, h_step_hyp_10300, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have h_ne_zero_hyp_570 : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, h_step_hyp_10300,
      witt_subspace_eq_lem_2454]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, h_step_hyp_57614]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr norm_le_lem_480 h_ne_zero_hyp_570 hP hq
  obtain ⟨hconst, O, h_step_hyp_45618, hO⟩ := h_step_hyp_57620 F E ψ
  refine ⟨hconst, O, h_step_hyp_45618, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, h_step_hyp_10300])

private lemma prod_eq_lem_424 {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    mvpolyPolyDef_778 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [mvpolyPolyDef_778, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma prod_prop_lem_16 {b : ℕ} (p : Fin b → F × F) :
    DegreeLe (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma artin_galois_prop_of_finrank_irred_lem {n d U : ℕ} (hsmooth : PolyDerivStruct2) (hlift : IsArtinGaloisExistsPred92)
    (h_step_hyp_57620 : ValStruct6) (h_mem_hyp_2074 : IsSubmoduleNatDegLePred) (h_step_hyp_43076 : IsWittSubspaceNeZeroPred12)
    (h_le_hyp_15274 : IsArtinGaloisLePred124) (h_step_hyp_15272 : FinrankNcardStruct4 (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : IsModel G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : DegreeLe G n)
    {p : Fin (4 * n + 1) → F × F} (hp : ArtinGaloisValuationNs2 G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (norm_le_lem_480 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ points_2 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, h_step_hyp_57614⟩
    exact artin_galois_prop_of_deriv_prod_lem hsmooth hlift h_step_hyp_57620 hG p hr norm_le_lem_480 hz hz' hq h_step_hyp_57614
  obtain ⟨matrix_linear_mem_lem_1702, mvpoly_poly_submodule_exists_lem_6⟩ := h_mem_hyp_2074 F K E G t y _ r n hG hn.1 hr norm_le_lem_480
  have h_mem_hyp_2010 : MatrixLinearNs232 F E :=
    ⟨⟨_, matrix_linear_mem_lem_1702, Module.finite_def.2 (mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have IsSumExistsPred28 := h_step_hyp_43076 n F K E G t y r p hG hirr h2 hn.1 hp h_mem_hyp_2010 hr norm_le_lem_480
  have hle : genus F E ≤ 4 * (4 * n + 1) ^ 3 :=
    h_le_hyp_15274 (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (prod_prop_lem_16 p) hr
      (by rw [prod_eq_lem_424]; exact norm_le_lem_480)
  choose! O h_step_hyp_45618 h_step_hyp_50426 h_card_eq_hyp_80 using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => h_step_hyp_45618 z hz) fun z hz w hw h => ?_).trans
    (h_step_hyp_15272 F hd E h_mem_hyp_2010 IsSumExistsPred28 hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ h_step_hyp_50426 w hw
  have core_arithmetic_exists_lem_718 : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ h_card_eq_hyp_80 w hw
  exact Prod.ext (artin_galois_eq_of_val_lem_2 (h_step_hyp_45618 z hz).1 (h_step_hyp_50426 z hz) hw1)
    (artin_galois_eq_of_val_lem_2 (h_step_hyp_45618 z hz).1 (h_card_eq_hyp_80 z hz) core_arithmetic_exists_lem_718)

theorem artin_galois_eq_lem_4720 : IsArtinGaloisEqPred488 := by
  intro h_step_hyp_7706 hsmooth hlift h_step_hyp_57620 h_mem_hyp_2074 h_step_hyp_43076 h_le_hyp_15274 n d U h_step_hyp_15272 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := h_step_hyp_7706 F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact artin_galois_prop_of_finrank_irred_lem hsmooth hlift h_step_hyp_57620 h_mem_hyp_2074 h_step_hyp_43076 h_le_hyp_15274 h_step_hyp_15272 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end Corollaries.AbelianHeightsNs378
