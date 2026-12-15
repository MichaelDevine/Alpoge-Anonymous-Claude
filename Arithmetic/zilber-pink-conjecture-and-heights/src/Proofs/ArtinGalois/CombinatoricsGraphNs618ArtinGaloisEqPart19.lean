module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3194

theorem artin_galois_eq_lem_2918 {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : zmodDef_370 b q s = zmodDef_370 b q t) : ι s = ι t := by
  have h0 : zmodDef_370 b q (s - t) = 0 := by
    rw [← ideal_iff_lem_4, map_sub, ideal_iff_lem_4, ideal_iff_lem_4, h, sub_self]
  rw [combinatorics_graph_eq_lem_5302] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem artin_galois_dvd_lem_16 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) {N : ℕ} (h : K.SchemesCurvesNs40 N) :
    artinGaloisDef_310 p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.exp_eventually_lem_18
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.prop_fld_1224])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_mem_hyp_3552 : (100 : ℝ) ≤ g.β * val_fld_3224 := by nlinarith [K.prop_fld_1224]
  have h_le_hyp_11280 : (100 : ℝ) ^ 3 ≤ (g.β * val_fld_3224) ^ 3 := pow_le_pow_left₀ (by norm_num) h_mem_hyp_3552 3
  obtain ⟨k, hk⟩ := K.prop_fld_772
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    have := K.val_fld_6442
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have h_dvd_hyp_72 : artinGaloisDef_310 p ∣ K.Γ := hk ▸ dvd_pow_self _ core_arithmetic_exists_lem_758
  exact h_dvd_hyp_72.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem artin_galois_mem_lem_310 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) {N : ℕ} (h : K.SchemesCurvesNs40 N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := artin_galois_dvd_lem_16 K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (prime_mem_lem_20 p.1.ι)

end ArtinGaloisNs3194

open ArtinGaloisNs3194 in
theorem artin_galois_prop_lem_64 {c cF : ℕ} {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (h_step_hyp_57970 : ∀ α, K.SchemesCurvesNs40 (N α)) (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (h_step_hyp_33622 : ℕ) [NeZero h_step_hyp_33622]
    (X : towerBound → convexMeasureDef_696 w.D (N α₀)) (Y : towerBound → convexMeasureDef_696 w.D h_step_hyp_33622) (h_log_hyp_246 : K.SchemesCurvesNs40 h_step_hyp_33622)
    (hU : MatrixLinearNs1134 (fun o => ((fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (h_coeff_eq_hyp_48 : CoreArithmeticNs428 α₀ = w.zmodDef_188 1 X (fun o => u * w.artinGaloisDef_1058 1 Y o)) :
    MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o) ∧
      Indep (artinGaloisDef_854 p (CoreArithmeticNs428 α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => CoreArithmeticNs428 α o)) := by
  set W : towerBound → ((α : {α // α ≠ α₀}) → convexMeasureDef_696 w.D (N α)) := fun o α => CoreArithmeticNs428 α o
  set b := w.matrix_linear_eq_of_mvpoly_poly_lem 1
  have hW := (convex_measure_iff_lem_102.1 hU).1
  have h_step_hyp_32160 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 W Y)) := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have h_step_hyp_17796 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y (mvpoly_poly_eq_lem_28 X W)) := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨h_det_hyp_82, -, h_step_hyp_38152⟩ := convex_measure_iff_lem_102.1 h_step_hyp_32160
  obtain ⟨h_mem_hyp_1758, -, h_le_hyp_6506⟩ := convex_measure_iff_lem_102.1 h_step_hyp_17796
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨h_step_hyp_10218, h_eq_hyp_4546⟩ := Indep.wittSubspaceDef_454 h_det_hyp_82 h_step_hyp_38152
      (fun z => Equiv.addRight (zmodDef_370 b (N α₀) (u * core_arithmetic_iff_lem_206 b z.2)))
    have h_le_hyp_4022 : CoreArithmeticNs428 α₀ = fun ω => (Equiv.addRight (zmodDef_370 b (N α₀) (u * core_arithmetic_iff_lem_206 b (Y ω)))) (X ω) := by
      rw [h_coeff_eq_hyp_48]; rfl
    rw [← h_le_hyp_4022] at h_step_hyp_10218 h_eq_hyp_4546
    have coreArithmeticDef_2040 : Indep (CoreArithmeticNs428 α₀) W := Indep.mono h_eq_hyp_4546 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)
    have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (CoreArithmeticNs428 α₀) W) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_10218, hW, coreArithmeticDef_2040⟩
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP (Equiv.piSplitAt α₀ (fun α => convexMeasureDef_696 w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have h_mem_hyp_1020 : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := prime_mem_lem_20 p.1.ι
    have coeff_ne_zero_of_val_lem : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h_mem_hyp_1020
      exact p.1.P.2.ne_zero h_mem_hyp_1020
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal coeff_ne_zero_of_val_lem
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have det_exists_lem_30 : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have h_eq_hyp_6958 := det_exists_lem_30 (artin_galois_mem_lem_310 K h_log_hyp_246)
    have h_step_hyp_51088 : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have matrix_linear_le_lem_250 : ∀ y y' : convexMeasureDef_696 w.D h_step_hyp_33622, ρ u * ρ (core_arithmetic_iff_lem_206 b (y + y')) = ρ u * ρ (core_arithmetic_iff_lem_206 b y) + ρ u * ρ (core_arithmetic_iff_lem_206 b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact artin_galois_eq_lem_2918 b ρ h_eq_hyp_6958 (by rw [zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198, zmod_eq_lem_198])
    let f : convexMeasureDef_696 w.D h_step_hyp_33622 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (core_arithmetic_iff_lem_206 b y)) matrix_linear_le_lem_250
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ h_step_hyp_51088)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨zmodDef_370 b h_step_hyp_33622 t, ?_⟩
      show ρ u * ρ (core_arithmetic_iff_lem_206 b (zmodDef_370 b h_step_hyp_33622 t)) = r
      rw [← hs]
      show ρ u * ρ (core_arithmetic_iff_lem_206 b (zmodDef_370 b h_step_hyp_33622 t)) = ρ u * ρ t
      rw [artin_galois_eq_lem_2918 b ρ h_eq_hyp_6958 (zmod_eq_lem_198 b (zmodDef_370 b h_step_hyp_33622 t))]
    have h_step_hyp_57612 : MatrixLinearNs1134 (fun o => f (Y o)) := MatrixLinearNs1134.comp h_mem_hyp_1758 (convex_measure_prop_of_surj_lem_8 f hf)
    have h_lt_hyp_2190 : Indep (fun o => f (Y o)) (mvpoly_poly_eq_lem_28 X W) :=
      Indep.mono h_le_hyp_6506 (fun ω ω' h => by simp only [h]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    obtain ⟨-, h_step_hyp_14122⟩ := Indep.wittSubspaceDef_454 h_step_hyp_57612 h_lt_hyp_2190 (fun z => Equiv.addLeft (ρ (core_arithmetic_iff_lem_206 b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* PrimeZmodPrimeStruct p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have val_fld_4070 := artin_galois_mem_lem_310 K (h_step_hyp_57970 α₀)
    have polynomial_rings_eq_lem_148 : ∀ ω, artinGaloisDef_854 p (CoreArithmeticNs428 α₀) ω = ῑ ((Equiv.addLeft (ρ (core_arithmetic_iff_lem_206 b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : artinGaloisDef_854 p (CoreArithmeticNs428 α₀) ω = p.1.ι (core_arithmetic_iff_lem_206 b (X ω + zmodDef_370 b (N α₀) (u * core_arithmetic_iff_lem_206 b (Y ω)))) := by
        simp only [artinGaloisDef_854, h_coeff_eq_hyp_48]; rfl
      rw [h1, artin_galois_eq_lem_2918 b p.1.ι val_fld_4070 (s := core_arithmetic_iff_lem_206 b (X ω + zmodDef_370 b (N α₀) (u * core_arithmetic_iff_lem_206 b (Y ω))))
        (t := core_arithmetic_iff_lem_206 b (X ω) + u * core_arithmetic_iff_lem_206 b (Y ω)) (by rw [zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198])]
      show _ = ῑ (ρ (core_arithmetic_iff_lem_206 b (X ω)) + ρ u * ρ (core_arithmetic_iff_lem_206 b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono h_step_hyp_14122 (fun ω ω' h => by rw [polynomial_rings_eq_lem_148 ω, polynomial_rings_eq_lem_148 ω', h]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402
