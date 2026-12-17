import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq2
import Proofs.PowerSeries.PowerSeriesLaurentRingHom

noncomputable section

open Polynomial aux_sym_5167.V

namespace aux_sym_5167.AuxNs5216.AuxNs6766

theorem power_series_lem_12 {K : Type} [Field K] (f : (PowerSeries K)[X]) (hf : f.Monic) (a₀ : K)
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

theorem aux_sym_6400 {K E : Type} [Field K] [Field E] (z : AuxStruct13 K E) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

theorem mvpoly_aeval_eq_of_ring_hom_lem_13 {K E : Type} [Field K] [Field E] [CharZero E] {k : ℕ} (z : AuxStruct13 K E)
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (t₀ : Fin k → ℚ)
    (hψ : ∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E))
    (Q : (MvPolynomial (Fin k) ℚ)[X]) {ρ : K} (hρ : ρ ∈ z.A) :
    (Q.map ψ).eval ρ ∈ z.A ∧ z.val ((Q.map ψ).eval ρ) = aeval (z.val ρ) (Q.map (MvPolynomial.eval t₀)) := by
  let aux_sym_1807 : MvPolynomial (Fin k) ℚ →+* z.A := ψ.codRestrict z.A fun p => (hψ p).1
  have hφ : z.φ.comp aux_sym_1807 = (algebraMap ℚ E).comp (MvPolynomial.eval t₀) := by
    refine RingHom.ext fun p => ?_
    have := (hψ p).2
    rw [aux_sym_6400 z (hψ _).1] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, eq_ratCast (algebraMap ℚ E)]
    exact this
  have e1 : (Q.map ψ).eval ρ = ((Q.map aux_sym_1807).eval ⟨ρ, hρ⟩ : z.A) := by
    rw [eval_map, eval_map, ← Subring.coe_subtype, hom_eval₂]
    rfl
  refine ⟨e1 ▸ SetLike.coe_mem _, ?_⟩
  rw [e1, aux_sym_6400 z (SetLike.coe_mem _), aux_sym_6400 z hρ, aeval_def, eval₂_map, eval_map, Subtype.coe_eta,
    hom_eval₂, hφ]

def aux_sym_2069 {k : ℕ} (a : ℚ) : MvPolynomial (Fin (k + 1)) ℚ →+* MvPolynomial (Fin k) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X)

private theorem power_series_eq_of_mvpoly_ring_hom_lem {K : Type} [Field K] [CharZero K] {k : ℕ}
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    PowerSeries.constantCoeff.comp (shift ψ a) = ψ.comp (aux_sym_2069 a) := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, power_series_eq_lem_26, PowerSeries.constantCoeff_C, aux_sym_2069, MvPolynomial.eval₂Hom_C]
    exact eq_ratCast (algebraMap ℚ K) q ▸ (eq_ratCast (ψ.comp MvPolynomial.C) q).symm
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, mvpoly_power_series_eq_of_ring_hom_lem_2, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, aux_sym_2069, MvPolynomial.eval₂Hom_X', Fin.cons_zero]
      exact eq_ratCast (algebraMap ℚ K) _ ▸ (eq_ratCast (ψ.comp MvPolynomial.C) _).symm
    · simp [aux_sym_2069]

private theorem mvpoly_eval_eq_lem_34 {k : ℕ} (t₀ : Fin (k + 1) → ℚ) :
    (MvPolynomial.eval (t₀ ∘ Fin.succ)).comp (aux_sym_2069 (t₀ 0)) = MvPolynomial.eval t₀ := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp [aux_sym_2069]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [aux_sym_2069]
    · simp [aux_sym_2069]

theorem aux_sym_8097 (E : Type) [Field E] [CharZero E] : ∀ (k : ℕ) (t₀ : Fin k → ℚ),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (z : AuxStruct13 K E) (ψ : MvPolynomial (Fin k) ℚ →+* K),
      AuxNs3083 z ∧ Function.Injective ψ ∧ (∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E)) ∧
      ∀ (Q : (MvPolynomial (Fin k) ℚ)[X]) (aux_sym_10320 : E), Q.Monic → aeval aux_sym_10320 (Q.map (MvPolynomial.eval t₀)) = 0 →
        aeval aux_sym_10320 (Q.map (MvPolynomial.eval t₀)).derivative ≠ 0 →
          ∃ ρ ∈ z.A, (Q.map ψ).IsRoot ρ ∧ z.val ρ = aux_sym_10320
  | 0, t₀ => by
    let z : AuxStruct13 E E := ⟨⊤, (⊤ : Subring E).subtype⟩
    have aux_sym_6589 : ∀ y, z.val y = y := fun y => by simp [AuxStruct13.val, z]
    refine ⟨E, inferInstance, inferInstance, z, (algebraMap ℚ E).comp (MvPolynomial.eval t₀),
      fun a => Or.inl (Subring.mem_top a), ?_, fun p => ⟨Subring.mem_top _, by simp [aux_sym_6589, eq_ratCast]⟩, ?_⟩
    · intro p q h
      have h' : MvPolynomial.eval t₀ p = MvPolynomial.eval t₀ q := (algebraMap ℚ E).injective h
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at h' ⊢
      simp only [MvPolynomial.eval_C] at h'
      rw [h']
    · intro Q aux_sym_10320 _ h₀ _
      refine ⟨aux_sym_10320, Subring.mem_top _, ?_, aux_sym_6589 aux_sym_10320⟩
      rw [IsRoot, ← map_map, eval_map, ← aeval_def, h₀]
  | k + 1, t₀ => by
    obtain ⟨K, _, _, z, ψ, hz, h_step_20690, hψ, aux_sym_10558⟩ := aux_sym_8097 E k (t₀ ∘ Fin.succ)
    obtain ⟨z', hz', hlift⟩ := power_series_laurent_eq_lem_10 z hz
    have hcs := power_series_eq_of_mvpoly_ring_hom_lem ψ (t₀ 0)
    have aux_sym_398 := mvpoly_eval_eq_lem_34 t₀
    have hcc : ∀ p, PowerSeries.constantCoeff (shift ψ (t₀ 0) p) = ψ (aux_sym_2069 (t₀ 0) p) :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* K => f p) hcs
    have h_step_33668 : ∀ p, MvPolynomial.eval (t₀ ∘ Fin.succ) (aux_sym_2069 (t₀ 0) p) = MvPolynomial.eval t₀ p :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* ℚ => f p) aux_sym_398
    have : CharZero (LaurentSeries K) :=
      charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
    refine ⟨LaurentSeries K, inferInstance, this, z', (HahnSeries.ofPowerSeries ℤ K).comp (shift ψ (t₀ 0)), hz',
      (HahnSeries.ofPowerSeries_injective).comp (aux_injective_lem_318 ψ h_step_20690 _), fun p => ?_, ?_⟩
    · have hm : PowerSeries.constantCoeff (shift ψ (t₀ 0) p) ∈ z.A := (hcc p).symm ▸ (hψ _).1
      refine ⟨(hlift _ hm).1, ?_⟩
      rw [RingHom.comp_apply, (hlift _ hm).2, hcc, (hψ _).2, h_step_33668]
    · intro Q aux_sym_10320 hQ h₀ h₁
      have aux_sym_5060 : (Q.map (aux_sym_2069 (t₀ 0))).map (MvPolynomial.eval (t₀ ∘ Fin.succ)) = Q.map (MvPolynomial.eval t₀) := by
        rw [map_map, aux_sym_398]
      obtain ⟨ρ', h_step_39167, h_step_39170, h_step_3139⟩ := aux_sym_10558 (Q.map (aux_sym_2069 (t₀ 0))) aux_sym_10320 (hQ.map _) (by rwa [aux_sym_5060]) (by rwa [aux_sym_5060])
      have hf : (Q.map (shift ψ (t₀ 0))).map PowerSeries.constantCoeff = (Q.map (aux_sym_2069 (t₀ 0))).map ψ := by
        rw [map_map, map_map, hcs]
      have hd := mvpoly_aeval_eq_of_ring_hom_lem_13 z ψ (t₀ ∘ Fin.succ) hψ (Q.map (aux_sym_2069 (t₀ 0))).derivative h_step_39167
      simp only [← derivative_map] at hd
      rw [h_step_3139, aux_sym_5060] at hd
      obtain ⟨a, ha, ha0⟩ := power_series_lem_12 (Q.map (shift ψ (t₀ 0))) (hQ.map _) ρ'
        (by rw [hf]; exact h_step_39170) (by
          rw [hf]
          intro h0
          rw [h0] at hd
          exact h₁ (hd.2.symm.trans (by rw [aux_sym_6400 z (Subring.zero_mem _)]; exact map_zero z.φ)))
      have hm : PowerSeries.constantCoeff a ∈ z.A := ha0 ▸ h_step_39167
      refine ⟨(a : LaurentSeries K), (hlift a hm).1, ?_, by rw [(hlift a hm).2, ha0, h_step_3139]⟩
      rw [IsRoot, ← map_map, eval_map, eval₂_hom]
      rw [IsRoot] at ha
      rw [ha, map_zero]

end aux_sym_5167.AuxNs5216.AuxNs6766
