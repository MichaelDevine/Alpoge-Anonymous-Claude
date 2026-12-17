module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Polynomial IntermediateField
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440

variable {F : Type} [Field F]

private lemma alg_hom_eq_lem_271 {E : Type} [Field E] [Algebra F E]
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

private lemma eq_of_alg_hom_lem_5 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (alg_hom_eq_lem_271 hO (sub_ne_zero.2 hab))

private lemma laurent_alg_hom_eq_lem_22 (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma alg_hom_lt_of_poly_prod_lem [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : polyPowerSeriesLaurentDef)
    (hlift : powerSeriesLaurentAlgHomDef_2) (h_step_50990 : powerSeriesLaurentAlgHomDef) {G : F[X][X]} {t y : K}
    (hG : AuxNs6188 G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (aux_sym_4352 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (h_step_50983 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ aux_decl_252 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, h_step_9063, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have h_step_16012 : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, h_step_9063,
      laurent_alg_hom_eq_lem_22]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, h_step_50983]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr aux_sym_4352 h_step_16012 hP hq
  obtain ⟨hconst, O, h_step_40270, hO⟩ := h_step_50990 F E ψ
  refine ⟨hconst, O, h_step_40270, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, h_step_9063])

private lemma alg_hom_prod_lem {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    auxDef_7241 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [auxDef_7241, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma prod_lem_50 {b : ℕ} (p : Fin b → F × F) :
    auxDef_682 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma prod_ne_zero_of_number_field_poly_lem {n d U : ℕ} (hsmooth : polyPowerSeriesLaurentDef) (hlift : powerSeriesLaurentAlgHomDef_2)
    (h_step_50990 : powerSeriesLaurentAlgHomDef) (h_step_26873 : polySubmoduleAlgHomDef_2) (h_step_38034 : algHomDef_54)
    (h_step_55511 : polyAlgHomDef_14) (h_step_13494 : numberFieldFinrankDef_66 (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : AuxNs6188 G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : auxDef_682 G n)
    {p : Fin (4 * n + 1) → F × F} (hp : AuxNs3128 G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (aux_sym_4352 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ aux_decl_252 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, h_step_50983⟩
    exact alg_hom_lt_of_poly_prod_lem hsmooth hlift h_step_50990 hG p hr aux_sym_4352 hz hz' hq h_step_50983
  obtain ⟨aux_sym_6778, aux_sym_2720⟩ := h_step_26873 F K E G t y _ r n hG hn.1 hr aux_sym_4352
  have h_step_25907 : AuxNs699 F E :=
    ⟨⟨_, aux_sym_6778, Module.finite_def.2 (aux_sym_2720 ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have aux_sym_1561 := h_step_38034 n F K E G t y r p hG hirr h2 hn.1 hp h_step_25907 hr aux_sym_4352
  have hle : aux_sym_2928 F E ≤ 4 * (4 * n + 1) ^ 3 :=
    h_step_55511 (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (prod_lem_50 p) hr
      (by rw [alg_hom_prod_lem]; exact aux_sym_4352)
  choose! O h_step_40270 h_step_44625 h_step_50158 using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => h_step_40270 z hz) fun z hz w hw h => ?_).trans
    (h_step_13494 F hd E h_step_25907 aux_sym_1561 hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ h_step_44625 w hw
  have aux_sym_5848 : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ h_step_50158 w hw
  exact Prod.ext (eq_of_alg_hom_lem_5 (h_step_40270 z hz).1 (h_step_44625 z hz) hw1)
    (eq_of_alg_hom_lem_5 (h_step_40270 z hz).1 (h_step_50158 z hz) aux_sym_5848)

theorem aux_lem_15333 : auxDef_3110 := by
  intro h_step_6774 hsmooth hlift h_step_50990 h_step_26873 h_step_38034 h_step_55511 n d U h_step_13494 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := h_step_6774 F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact prod_ne_zero_of_number_field_poly_lem hsmooth hlift h_step_50990 h_step_26873 h_step_38034 h_step_55511 h_step_13494 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end AuxNs3019.AuxNs4487
