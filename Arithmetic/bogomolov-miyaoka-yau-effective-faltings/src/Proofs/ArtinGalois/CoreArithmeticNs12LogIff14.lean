import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2350

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_iff_lem_14 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y ↔ y ≤ x := by
  unfold matrixLinearDef_900
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem artin_galois_ne_zero_lem_14 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : x = y :=
  le_antisymm ((log_iff_lem_14 hy hx).1 h.ge) ((log_iff_lem_14 hx hy).1 h.le)

theorem abs_eq_lem_950 {x : ℝ≥0} (hx : 0 < x) : matrixLinearDef_900 (max 1 x) = min 0 (matrixLinearDef_900 x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [matrix_linear_eq_zero_lem_146] using (log_iff_lem_14 hx one_pos).2 h
  · rw [max_eq_left h, matrix_linear_eq_zero_lem_146, min_eq_left]
    simpa [matrix_linear_eq_zero_lem_146] using (log_iff_lem_14 one_pos hx).2 h

theorem artin_galois_eq_lem_6012 {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') :
    b.tensor_liouville_prop_lem_2 N = b'.tensor_liouville_prop_lem_2 N := by
  unfold ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem artin_galois_mem_lem_612 (N : CoreArithmeticNs172 L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem artin_galois_le_of_submodule_lem_8 (N : CoreArithmeticNs172 L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem artin_galois_eq_lem_1980 (_h : CoreArithmeticValuesNs L t) :
    IntermediateField.adjoin L {(⟨t, artin_galois_mem_lem_612 CoreArithmeticNs172.IsWittSubspaceLePred2⟩ : (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1 →ₐ[L] Ω :=
    { toRingHom := (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have mvpoly_poly_coeff_eq_lem_106 := IntermediateField.adjoin_map L
    {(⟨t, artin_galois_mem_lem_612 CoreArithmeticNs172.IsWittSubspaceLePred2⟩ : (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1)} ι
  rw [Set.image_singleton] at mvpoly_poly_coeff_eq_lem_106
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, artin_galois_mem_lem_612 CoreArithmeticNs172.IsWittSubspaceLePred2⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← mvpoly_poly_coeff_eq_lem_106, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem prime_spectrum_ideal_norm_exists_of_galois_lem_2 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) :
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) ∧
      integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) = -1 := by
  have IsExpNormAbsExistsPred2 := matrix_linear_eq_lem_7804.artin_galois_eq_lem_4804 h
  have CoreArithmeticNs2082 := matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := IsExpNormAbsExistsPred2.card_le_lem_860 CoreArithmeticNs172.IsWittSubspaceLePred2
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1 := ⟨t, artin_galois_mem_lem_612 _⟩ with h_step_hyp_14658
  have matrix_linear_exists_lem_1318 : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : Place L (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1 →₀ ℝ :=
    (core_arithmetic_eq_lem_300 L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 CoreArithmeticNs172.IsWittSubspaceLePred2 := by
    funext b
    have hu := (IsExpNormAbsExistsPred2.deriv_norm_eventually_lem CoreArithmeticNs172.IsWittSubspaceLePred2 b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : matrixLinearDef_900 (b.1 t) = (π b).nat_deg_exists_lem t0 * b.tensor_liouville_prop_lem_2 CoreArithmeticNs172.IsWittSubspaceLePred2 := hlg b t0
    rw [abs_eq_lem_950 hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, supp_eq_lem CoreArithmeticNs2082.val_fld_6160 matrix_linear_exists_lem_1318, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (CoreArithmeticNs2082.artinGaloisDef_748 L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (artin_galois_eq_lem_1980 h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((core_arithmetic_eq_lem_300 L t0).artinGaloisDef_748 : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold SchemesCurvesNs8.artinGaloisDef_748
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((core_arithmetic_eq_lem_300 L t0) P) = -max 0 (-(core_arithmetic_eq_lem_300 L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem discr_finrank_log_le_lem_4 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (φ : ArtinGaloisDefsNs6 L t → ℝ≥0)
    (hφ : ∀ b : ArtinGaloisDefsNs6 L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : ConvexMeasureNs18 fun b => matrixLinearDef_900 (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : ArtinGaloisDefsNs6 L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have IsExpNormAbsExistsPred2 := matrix_linear_eq_lem_7804.artin_galois_eq_lem_4804 h
  have CoreArithmeticNs2082 := matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨⟨MatrixLinearNs996, val_fld_4070⟩, a0, ha0, h_ne_zero_hyp_1368⟩ := hS
  replace val_fld_4070 : ∀ b b', ArtinGaloisDefsNs6.CombinatoricsGraphNs772 MatrixLinearNs996 b b' → matrixLinearDef_900 (φ b) = matrixLinearDef_900 (φ b') := val_fld_4070
  replace h_ne_zero_hyp_1368 : ∀ b : ArtinGaloisDefsNs6 L t, b.1 a0 = 1 → matrixLinearDef_900 (φ b) = 0 := h_ne_zero_hyp_1368
  obtain ⟨s0, hs0⟩ := IsExpNormAbsExistsPred2.finite MatrixLinearNs996 (fun b => matrixLinearDef_900 (φ b) = 0) ⟨a0, ha0, h_ne_zero_hyp_1368⟩
  choose c hc0 hc using hφ
  obtain ⟨N, h_le_hyp_3754, h_supp_mem_hyp_60, h_step_hyp_55230⟩ := IsExpNormAbsExistsPred2.level MatrixLinearNs996 (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := h_step_hyp_55230
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have h_lt_hyp_1222 : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : ArtinGaloisDefsNs6 L t, ∃ n : ℤ, matrixLinearDef_900 (φ b) = n * b.tensor_liouville_prop_lem_2 N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', h_step_hyp_50286⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := IsExpNormAbsExistsPred2.conj MatrixLinearNs996 b b' h_step_hyp_50286
      have hc' : c b' ∈ N.1 := h_supp_mem_hyp_60 _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [val_fld_4070 b b' h_step_hyp_50286, hc b', hγ (c b'), hn]
  obtain ⟨h_exp_le_hyp_16, π, hπ, h_step_hyp_5392, hlg, -, -⟩ := IsExpNormAbsExistsPred2.card_le_lem_860 N
  let _ := h_exp_le_hyp_16
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set core_arithmetic_eq_lem_25240 : N.1 := ⟨t, artin_galois_mem_lem_612 N⟩ with h_step_hyp_28346
  have h_eq_hyp_1834 : core_arithmetic_eq_lem_25240 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, core_arithmetic_eq_lem_25240 ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := CoreArithmeticNs2082.artinGaloisDef_748 L N.1 core_arithmetic_eq_lem_25240 hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {core_arithmetic_eq_lem_25240}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {core_arithmetic_eq_lem_25240}) (M := N.1)
    omega
  let Pinf : SchemesCurvesNs8 L N.1 := (core_arithmetic_eq_lem_300 L core_arithmetic_eq_lem_25240).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.deg_ne_lem = finrank (IntermediateField.adjoin L {core_arithmetic_eq_lem_25240}) N.1 := by
    rw [← hpd]
    unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
    rw [Finsupp.sum_mapRange_index (by simp)]
  have h_step_hyp_5184 : ∀ P, Pinf P = max 0 (-(P.nat_deg_exists_lem core_arithmetic_eq_lem_25240)) := fun P => by
    simp [Pinf, supp_eq_lem CoreArithmeticNs2082.val_fld_6160 h_eq_hyp_1834]
  choose IsConvexMeasureLtPred50 h_le_hyp_8214 using hπ
  choose IsPrimeCardLePred h_le_hyp_10786 using fun P => hint (IsConvexMeasureLtPred50 P)
  obtain ⟨s, hs⟩ := IsExpNormAbsExistsPred2.finite N (fun b => matrixLinearDef_900 (φ b) = 0) ⟨a0, ha0, h_ne_zero_hyp_1368⟩
  have hsupp : (Function.support fun P => -IsPrimeCardLePred P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (IsConvexMeasureLtPred50 P) with h0 | ⟨b', hb', polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
    · exfalso
      have e := h_le_hyp_10786 P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N (IsConvexMeasureLtPred50 P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (h_step_hyp_5392 _ _).2 polynomial_rings_eq_of_mvpoly_poly_lem_560, h_le_hyp_8214]⟩)
  let PolynomialRingsNs1206 : SchemesCurvesNs8 L N.1 := SchemesCurvesNs8.wittCoeffWittDef fun P => -IsPrimeCardLePred P
  have h_step_hyp_4904 : ∀ P, PolynomialRingsNs1206 P = -IsPrimeCardLePred P := SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hsupp
  have zmodDef_48 : ∀ b, matrixLinearDef_900 (φ b) = IsPrimeCardLePred (π b) * b.tensor_liouville_prop_lem_2 N := by
    intro b
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N (IsConvexMeasureLtPred50 (π b)) b := (h_step_hyp_5392 _ _).1 (h_le_hyp_8214 _)
    rw [← artin_galois_eq_lem_6012 polynomial_rings_eq_of_mvpoly_poly_lem_560, ← h_le_hyp_10786, val_fld_4070 _ _ fun a ha => polynomial_rings_eq_of_mvpoly_poly_lem_560 a (h_le_hyp_3754 ha)]
  refine ⟨(2 * (genus L N.1 : ℤ) - PolynomialRingsNs1206.deg_ne_lem).toNat, fun k hk => ?_⟩
  let D : SchemesCurvesNs8 L N.1 := PolynomialRingsNs1206 + (k : ℤ) • Pinf
  have IsPolyCoeffNatDegLePred6 : 2 * (genus L N.1 : ℤ) ≤ D.deg_ne_lem := by
    have e : D.deg_ne_lem = PolynomialRingsNs1206.deg_ne_lem + k * Pinf.deg_ne_lem := by
      rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708]
    have h1 := Int.self_le_toNat (2 * (genus L N.1 : ℤ) - PolynomialRingsNs1206.deg_ne_lem)
    have h2 : ((2 * (genus L N.1 : ℤ) - PolynomialRingsNs1206.deg_ne_lem).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, matrixLinearDef_900 (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.tensor_liouville_prop_lem_2 N := by
    intro b
    have hu := (IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : matrixLinearDef_900 (b.1 t) = (π b).nat_deg_exists_lem core_arithmetic_eq_lem_25240 * b.tensor_liouville_prop_lem_2 N := hlg b core_arithmetic_eq_lem_25240
    rw [artin_galois_le_lem_1172 (h_lt_hyp_1222 b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      card_eq_lem_550, abs_eq_lem_950 hpos, e1, zmodDef_48 b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h_step_hyp_4904, h_step_hyp_5184]
    rcases le_total 0 ((π b).nat_deg_exists_lem core_arithmetic_eq_lem_25240) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := CoreArithmeticNs2082.val_fld_3990 L N.1 D
  obtain ⟨S, h_step_hyp_60506⟩ := (Submodule.fg_iff_finiteDimensional (matrixDef_200 L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (h_lt_hyp_1222 b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have h_lt_hyp_154 : a ∈ matrixDef_200 L D := h_step_hyp_60506 ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have IsSumExistsPred28 := ((CoreArithmeticNs2082.val_fld_2362 L N.1 D a).1 h_lt_hyp_154 (π b)).resolve_left hz
      have h_card_lt_hyp_24 : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (log_iff_lem_14 hT h_card_lt_hyp_24).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast IsSumExistsPred28) hu.le
  · have hnb := CoreArithmeticNs2082.val_fld_6142 L N.1 D (π b) IsPolyCoeffNatDegLePred6
    have hle : matrixDef_200 L (D - Finsupp.single (π b) 1) ≤ matrixDef_200 L D := artin_galois_le_lem_3462 CoreArithmeticNs2082.val_fld_2362 fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ matrixDef_200 L D ≤ matrixDef_200 L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, h_nat_deg_hyp_6, matrix_eq_lem_224⟩ := SetLike.not_le_iff_exists.1 hnot
    have artin_galois_exists_lem_314 : f ∈ Submodule.span L (S : Set N.1) := h_step_hyp_60506 ▸ h_nat_deg_hyp_6
    rw [CoreArithmeticNs2082.val_fld_2362] at h_nat_deg_hyp_6 matrix_eq_lem_224
    push Not at matrix_eq_lem_224
    obtain ⟨Q, hQ⟩ := matrix_eq_lem_224
    have hQP : Q = π b := by
      by_contra coeff_ne_zero_of_val_lem
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : SchemesCurvesNs8 L N.1) Q = D Q := by
        simp [Ne.symm coeff_ne_zero_of_val_lem]
      rw [e]
      exact h_nat_deg_hyp_6 Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : SchemesCurvesNs8 L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold Place.suppSumProdDef at hQ
    push Not at hQ
    obtain ⟨core_arithmetic_eq_zero_lem_46, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).nat_deg_exists_lem f := (h_nat_deg_hyp_6 (π b)).resolve_left core_arithmetic_eq_zero_lem_46
    have h_lt_hyp_68 : (π b).nat_deg_exists_lem f = -(D (π b)) := by omega
    have h_finrank_le_hyp_114 : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => core_arithmetic_eq_zero_lem_46 (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      artin_galois_ne_zero_lem_14 h_finrank_le_hyp_114 hT (by rw [hlg b f, hD b, h_lt_hyp_68]; push_cast; ring)
    rw [← hbf]
    exact artin_galois_le_of_submodule_lem_8 N b.1 hbc S artin_galois_exists_lem_314

end ArtinGaloisNs2350

theorem ArtinGaloisNs2350 : IsMatrixLinearEqPred1572 := by
  intro matrix_linear_eq_lem_7804 L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := ArtinGaloisNs2350.prime_spectrum_ideal_norm_exists_of_galois_lem_2 matrix_linear_eq_lem_7804 h
  exact ⟨h1, h2, fun φ hφ hS => ArtinGaloisNs2350.discr_finrank_log_le_lem_4 matrix_linear_eq_lem_7804 h φ hφ hS⟩

end Arithmetic2.Parshin.CoreArithmeticNs12
