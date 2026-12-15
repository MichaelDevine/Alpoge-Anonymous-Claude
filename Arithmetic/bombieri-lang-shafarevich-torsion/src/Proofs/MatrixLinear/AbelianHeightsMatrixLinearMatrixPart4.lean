module
public import Proofs.PolynomialRings.AbelianHeightsMatrix746
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Filter Asymptotics Topology

variable {g : ℕ}

private theorem matrix_linear_prop_of_matrix_lem_230 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : CoreArithmeticNs3768 g M) : IsNoetherianRing (matrixDef_570 M τ b) := by
  classical
  refine isNoetherianRing_of_fg ⟨Finset.univ.image (matrixDef_276 M τ b), ?_⟩
  simp [matrixDef_570]

private theorem cont_prop_of_matrix_lem_6 (hθ : IsAnalyticMatrixEqPred) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {b : CoreArithmeticNs3768 g M}
    (a : matrixDef_570 M τ b) : Continuous (a : matrixDef_746 M τ b → ℂ) := by
  have hcont : ∀ c : CoreArithmeticNs3768 g M, Continuous fun z : Fin g → ℂ => matrixDef_362 M τ z c :=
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

private theorem matrix_linear_eq_of_ideal_lem_54 {R : Type*} [CommRing R] [IsNoetherianRing R]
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
  have witt_subspace_eq_zero_lem_174 : (Submodule.Quotient.mk x : R ⧸ J) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
    exact hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero J).mp witt_subspace_eq_zero_lem_174)
  exact ⟨c, by rw [← hc, mul_comm]⟩

private theorem matrix_linear_eq_of_ideal_prime_lem_2 {A : Type*} [CommRing A] (p : Ideal A)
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

theorem matrix_linear_eq_lem_1282 : IsMatrixEqPred26 := by
  intro hθ g M τ hτ b z₀ h_eq_hyp_5496 s t ⟨H, hH, h_zmod_eq_hyp_14⟩
  have := matrix_linear_prop_of_matrix_lem_230 M τ b
  have h_mem_hyp_2992 : (fun z : matrixDef_746 M τ b => (t : matrixDef_746 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun _ => (1 : ℝ)) :=
    ((cont_prop_of_matrix_lem_6 hθ hτ t).tendsto z₀).isBigO_one ℝ
  have core_arithmetic_exists_lem_630 : ∀ k : ℕ, ∃ a : MatrixStruct86 M τ b z₀,
      algebraMap (matrixDef_570 M τ b) (MatrixStruct86 M τ b z₀) s -
        algebraMap (matrixDef_570 M τ b) (MatrixStruct86 M τ b z₀) t * a ∈
        IsLocalRing.maximalIdeal (MatrixStruct86 M τ b z₀) ^ k := by
    intro k
    obtain ⟨a, ha⟩ := h_eq_hyp_5496.2 H hH k
    have h_eq_hyp_6070 : (fun z : matrixDef_746 M τ b => ((s - t * a : matrixDef_570 M τ b) :
        matrixDef_746 M τ b → ℂ) z) =O[𝓝 z₀]
        (fun z : matrixDef_746 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) := by
      have mvpoly_poly_tot_deg_le_lem_206 := h_mem_hyp_2992.mul ha
      simp only [one_mul] at mvpoly_poly_tot_deg_le_lem_206
      refine mvpoly_poly_tot_deg_le_lem_206.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [h_zmod_eq_hyp_14] with z hz
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Pi.sub_apply, Pi.mul_apply, hz]
      ring
    refine ⟨algebraMap (matrixDef_570 M τ b) (MatrixStruct86 M τ b z₀) a, ?_⟩
    rw [← map_mul, ← map_sub]
    exact h_eq_hyp_5496.1 k (s - t * a) h_eq_hyp_6070
  obtain ⟨c, hc⟩ := matrix_linear_eq_of_ideal_lem_54 _ _ core_arithmetic_exists_lem_630
  obtain ⟨u, v, hu, huv⟩ := matrix_linear_eq_of_ideal_prime_lem_2 _ s t c hc
  exact ⟨u, v, fun h => hu (RingHom.mem_ker.mpr h), huv⟩

end Arithmetic2.AbelianHeights
