import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.PolynomialRingsNs2292Shift
import Proofs.CoreArithmetic.PolynomialRingsNs2292CoreArithmetic1322

noncomputable section

open Polynomial Arithmetic2.V

namespace Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292

theorem polynomial_rings_eq_of_deriv_lem_8 {K : Type} [Field K] (f : (PowerSeries K)[X]) (hf : f.Monic) (a₀ : K)
    (h₀ : (f.map PowerSeries.constantCoeff).eval a₀ = 0)
    (h₁ : (f.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0) :
    ∃ a : PowerSeries K, f.IsRoot a ∧ PowerSeries.constantCoeff a = a₀ := by
  have key : ∀ g : (PowerSeries K)[X],
      PowerSeries.constantCoeff (g.eval (PowerSeries.C a₀)) = (g.map PowerSeries.constantCoeff).eval a₀ := by
    intro g
    rw [eval_map, ← PowerSeries.constantCoeff_C a₀, eval₂_hom, PowerSeries.constantCoeff_C]
  obtain ⟨a, ha, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f hf
    (PowerSeries.C a₀) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, h₀]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, key, ← derivative_map]
      exact h₁.isUnit)
  refine ⟨a, ha, ?_⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hmem
  exact hmem

theorem polynomial_rings_eq_lem_4206 {K E : Type} [Field K] [Field E] (z : CoreArithmeticNs62 K E) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

theorem mvpoly_poly_mem_lem_326 {K E : Type} [Field K] [Field E] [CharZero E] {k : ℕ} (z : CoreArithmeticNs62 K E)
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (t₀ : Fin k → ℚ)
    (hψ : ∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E))
    (Q : (MvPolynomial (Fin k) ℚ)[X]) {ρ : K} (hρ : ρ ∈ z.A) :
    (Q.map ψ).eval ρ ∈ z.A ∧ z.val ((Q.map ψ).eval ρ) = aeval (z.val ρ) (Q.map (MvPolynomial.eval t₀)) := by
  let norm_le_fld_4 : MvPolynomial (Fin k) ℚ →+* z.A := ψ.codRestrict z.A fun p => (hψ p).1
  have hφ : z.φ.comp norm_le_fld_4 = (algebraMap ℚ E).comp (MvPolynomial.eval t₀) := by
    refine RingHom.ext fun p => ?_
    have := (hψ p).2
    rw [polynomial_rings_eq_lem_4206 z (hψ _).1] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, eq_ratCast (algebraMap ℚ E)]
    exact this
  have e1 : (Q.map ψ).eval ρ = ((Q.map norm_le_fld_4).eval ⟨ρ, hρ⟩ : z.A) := by
    rw [eval_map, eval_map, ← Subring.coe_subtype, hom_eval₂]
    rfl
  refine ⟨e1 ▸ SetLike.coe_mem _, ?_⟩
  rw [e1, polynomial_rings_eq_lem_4206 z (SetLike.coe_mem _), polynomial_rings_eq_lem_4206 z hρ, aeval_def, eval₂_map, eval_map, Subtype.coe_eta,
    hom_eval₂, hφ]

def mvpolyPolyDef_276 {k : ℕ} (a : ℚ) : MvPolynomial (Fin (k + 1)) ℚ →+* MvPolynomial (Fin k) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_622 {K : Type} [Field K] [CharZero K] {k : ℕ}
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    PowerSeries.constantCoeff.comp (shift ψ a) = ψ.comp (mvpolyPolyDef_276 a) := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, mvpoly_poly_eq_lem_2276, PowerSeries.constantCoeff_C, mvpolyPolyDef_276, MvPolynomial.eval₂Hom_C]
    exact eq_ratCast (algebraMap ℚ K) q ▸ (eq_ratCast (ψ.comp MvPolynomial.C) q).symm
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, mvpoly_poly_eq_lem_2544, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, mvpolyPolyDef_276, MvPolynomial.eval₂Hom_X', Fin.cons_zero]
      exact eq_ratCast (algebraMap ℚ K) _ ▸ (eq_ratCast (ψ.comp MvPolynomial.C) _).symm
    · simp [mvpolyPolyDef_276]

private theorem mvpoly_poly_eq_lem_1980 {k : ℕ} (t₀ : Fin (k + 1) → ℚ) :
    (MvPolynomial.eval (t₀ ∘ Fin.succ)).comp (mvpolyPolyDef_276 (t₀ 0)) = MvPolynomial.eval t₀ := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp [mvpolyPolyDef_276]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [mvpolyPolyDef_276]
    · simp [mvpolyPolyDef_276]

theorem tower (E : Type) [Field E] [CharZero E] : ∀ (k : ℕ) (t₀ : Fin k → ℚ),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (z : CoreArithmeticNs62 K E) (ψ : MvPolynomial (Fin k) ℚ →+* K),
      CoreArithmeticNs1794 z ∧ Function.Injective ψ ∧ (∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E)) ∧
      ∀ (Q : (MvPolynomial (Fin k) ℚ)[X]) (val_fld_6330 : E), Q.Monic → aeval val_fld_6330 (Q.map (MvPolynomial.eval t₀)) = 0 →
        aeval val_fld_6330 (Q.map (MvPolynomial.eval t₀)).derivative ≠ 0 →
          ∃ ρ ∈ z.A, (Q.map ψ).IsRoot ρ ∧ z.val ρ = val_fld_6330
  | 0, t₀ => by
    let z : CoreArithmeticNs62 E E := ⟨⊤, (⊤ : Subring E).subtype⟩
    have core_arithmetic_eq_lem_15176 : ∀ y, z.val y = y := fun y => by simp [CoreArithmeticNs62.val, z]
    refine ⟨E, inferInstance, inferInstance, z, (algebraMap ℚ E).comp (MvPolynomial.eval t₀),
      fun a => Or.inl (Subring.mem_top a), ?_, fun p => ⟨Subring.mem_top _, by simp [core_arithmetic_eq_lem_15176, eq_ratCast]⟩, ?_⟩
    · intro p q h
      have h' : MvPolynomial.eval t₀ p = MvPolynomial.eval t₀ q := (algebraMap ℚ E).injective h
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at h' ⊢
      simp only [MvPolynomial.eval_C] at h'
      rw [h']
    · intro Q val_fld_6330 _ h₀ _
      refine ⟨val_fld_6330, Subring.mem_top _, ?_, core_arithmetic_eq_lem_15176 val_fld_6330⟩
      rw [IsRoot, ← map_map, eval_map, ← aeval_def, h₀]
  | k + 1, t₀ => by
    obtain ⟨K, _, _, z, ψ, hz, h_inj_hyp_124, hψ, norm_eq_lem_444⟩ := tower E k (t₀ ∘ Fin.succ)
    obtain ⟨z', hz', hlift⟩ := core_arithmetic_mem_lem_1112 z hz
    have hcs := polynomial_rings_eq_of_mvpoly_poly_lem_622 ψ (t₀ 0)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := mvpoly_poly_eq_lem_1980 t₀
    have hcc : ∀ p, PowerSeries.constantCoeff (shift ψ (t₀ 0) p) = ψ (mvpolyPolyDef_276 (t₀ 0) p) :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* K => f p) hcs
    have h_step_hyp_38134 : ∀ p, MvPolynomial.eval (t₀ ∘ Fin.succ) (mvpolyPolyDef_276 (t₀ 0) p) = MvPolynomial.eval t₀ p :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* ℚ => f p) matrix_linear_eq_of_mvpoly_poly_lem_12
    have : CharZero (LaurentSeries K) :=
      charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
    refine ⟨LaurentSeries K, inferInstance, this, z', (HahnSeries.ofPowerSeries ℤ K).comp (shift ψ (t₀ 0)), hz',
      (HahnSeries.ofPowerSeries_injective).comp (inj_prop_of_mvpoly_poly_lem_10 ψ h_inj_hyp_124 _), fun p => ?_, ?_⟩
    · have hm : PowerSeries.constantCoeff (shift ψ (t₀ 0) p) ∈ z.A := (hcc p).symm ▸ (hψ _).1
      refine ⟨(hlift _ hm).1, ?_⟩
      rw [RingHom.comp_apply, (hlift _ hm).2, hcc, (hψ _).2, h_step_hyp_38134]
    · intro Q val_fld_6330 hQ h₀ h₁
      have mvpoly_poly_coeff_eq_lem_106 : (Q.map (mvpolyPolyDef_276 (t₀ 0))).map (MvPolynomial.eval (t₀ ∘ Fin.succ)) = Q.map (MvPolynomial.eval t₀) := by
        rw [map_map, matrix_linear_eq_of_mvpoly_poly_lem_12]
      obtain ⟨ρ', h_step_hyp_44330, h_le_hyp_10960, h_step_hyp_3574⟩ := norm_eq_lem_444 (Q.map (mvpolyPolyDef_276 (t₀ 0))) val_fld_6330 (hQ.map _) (by rwa [mvpoly_poly_coeff_eq_lem_106]) (by rwa [mvpoly_poly_coeff_eq_lem_106])
      have hf : (Q.map (shift ψ (t₀ 0))).map PowerSeries.constantCoeff = (Q.map (mvpolyPolyDef_276 (t₀ 0))).map ψ := by
        rw [map_map, map_map, hcs]
      have hd := mvpoly_poly_mem_lem_326 z ψ (t₀ ∘ Fin.succ) hψ (Q.map (mvpolyPolyDef_276 (t₀ 0))).derivative h_step_hyp_44330
      simp only [← derivative_map] at hd
      rw [h_step_hyp_3574, mvpoly_poly_coeff_eq_lem_106] at hd
      obtain ⟨a, ha, ha0⟩ := polynomial_rings_eq_of_deriv_lem_8 (Q.map (shift ψ (t₀ 0))) (hQ.map _) ρ'
        (by rw [hf]; exact h_le_hyp_10960) (by
          rw [hf]
          intro h0
          rw [h0] at hd
          exact h₁ (hd.2.symm.trans (by rw [polynomial_rings_eq_lem_4206 z (Subring.zero_mem _)]; exact map_zero z.φ)))
      have hm : PowerSeries.constantCoeff a ∈ z.A := ha0 ▸ h_step_hyp_44330
      refine ⟨(a : LaurentSeries K), (hlift a hm).1, ?_, by rw [(hlift a hm).2, ha0, h_step_hyp_3574]⟩
      rw [IsRoot, ← map_map, eval_map, eval₂_hom]
      rw [IsRoot] at ha
      rw [ha, map_zero]

end Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292
