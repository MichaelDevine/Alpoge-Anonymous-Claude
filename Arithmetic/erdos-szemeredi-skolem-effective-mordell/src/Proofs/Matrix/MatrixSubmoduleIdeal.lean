module
public import Proofs.MvPolynomial.MvpolyMatrixDet93
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Filter Asymptotics Topology

variable {g : ℕ}

private theorem of_matrix_complex_lem_102 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : aux_sym_10374 g M) : IsNoetherianRing (matrixSubalgebraComplexDef M τ b) := by
  classical
  refine isNoetherianRing_of_fg ⟨Finset.univ.image (matrixComplexDef_53 M τ b), ?_⟩
  simp [matrixSubalgebraComplexDef]

private theorem complex_continuous_of_matrix_lem (hθ : matrixComplexDef_198) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {b : aux_sym_10374 g M}
    (a : matrixSubalgebraComplexDef M τ b) : Continuous (a : auxDef_10777 M τ b → ℂ) := by
  have hcont : ∀ c : aux_sym_10374 g M, Continuous fun z : Fin g → ℂ => aux_sym_3667 M τ z c :=
    fun c => continuousOn_univ.mp (hθ g M τ hτ c).continuousOn
  obtain ⟨a, ha⟩ := a
  change Continuous a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ((hcont c).comp continuous_subtype_val).div ((hcont b).comp continuous_subtype_val)
      fun z => z.2
  | algebraMap r => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

private theorem eq_of_local_ring_lem_7 {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (x y : R)
    (h : ∀ k : ℕ, ∃ a : R, x - y * a ∈ IsLocalRing.maximalIdeal R ^ k) : ∃ c : R, x = y * c := by
  let J : Ideal R := Ideal.span {y}
  have hmem : ∀ k : ℕ, (Submodule.Quotient.mk x : R ⧸ J) ∈
      (IsLocalRing.maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ J)) := by
    intro k
    obtain ⟨a, ha⟩ := h k
    have hx : x = (x - y * a) * 1 + y * a := by ring
    rw [hx, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)),
      add_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have aux_sym_6647 : (Submodule.Quotient.mk x : R ⧸ J) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero J).mp aux_sym_6647)
  exact ⟨c, by rw [← hc, mul_comm]⟩

private theorem eq_of_ideal_localization_lem_2 {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsPrime] (x y : A) (c : Localization.AtPrime p)
    (hc : algebraMap A (Localization.AtPrime p) x = algebraMap A (Localization.AtPrime p) y * c) :
    ∃ u v : A, u ∉ p ∧ x * u = y * v := by
  obtain ⟨⟨v, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  dsimp only at hc
  have hrel : algebraMap A (Localization.AtPrime p) (x * u) =
      algebraMap A (Localization.AtPrime p) (y * v) := by
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hrel
  refine ⟨u * w, v * w, fun hmem => ?_, by linear_combination hw⟩
  rcases ‹p.IsPrime›.mem_or_mem hmem with hu | hw'
  · exact u.2 hu
  · exact w.2 hw'

theorem aux_lem_3100 : matrixComplexDef_62 := by
  intro hθ g M τ hτ b z₀ h_step_31635 s t ⟨H, hH, h_step_12015⟩
  have := of_matrix_complex_lem_102 M τ b
  have h_step_38711 : (fun z : auxDef_10777 M τ b => (t : auxDef_10777 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun _ => (1 : ℝ)) :=
    ((complex_continuous_of_matrix_lem hθ hτ t).tendsto z₀).isBigO_one ℝ
  have aux_sym_5024 : ∀ k : ℕ, ∃ a : matrixLocalizationComplexDef M τ b z₀,
      algebraMap (matrixSubalgebraComplexDef M τ b) (matrixLocalizationComplexDef M τ b z₀) s -
        algebraMap (matrixSubalgebraComplexDef M τ b) (matrixLocalizationComplexDef M τ b z₀) t * a ∈
        IsLocalRing.maximalIdeal (matrixLocalizationComplexDef M τ b z₀) ^ k := by
    intro k
    obtain ⟨a, ha⟩ := h_step_31635.2 H hH k
    have h_step_34892 : (fun z : auxDef_10777 M τ b => ((s - t * a : matrixSubalgebraComplexDef M τ b) :
        auxDef_10777 M τ b → ℂ) z) =O[𝓝 z₀]
        (fun z : auxDef_10777 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) := by
      have aux_sym_8200 := h_step_38711.mul ha
      simp only [one_mul] at aux_sym_8200
      refine aux_sym_8200.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [h_step_12015] with z hz
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply, hz]
      ring
    refine ⟨algebraMap (matrixSubalgebraComplexDef M τ b) (matrixLocalizationComplexDef M τ b z₀) a, ?_⟩
    rw [← map_mul, ← map_sub]
    exact h_step_31635.1 k (s - t * a) h_step_34892
  obtain ⟨c, hc⟩ := eq_of_local_ring_lem_7 _ _ aux_sym_5024
  obtain ⟨u, v, hu, huv⟩ := eq_of_ideal_localization_lem_2 _ s t c hc
  exact ⟨u, v, fun h => hu (RingHom.mem_ker.mpr h), huv⟩

end aux_sym_5167.aux_sym_6953
