module

public import Proofs.ZetaLSeries.ArtinDedekindLSeriesDedekindZetaDiff
public import Proofs.ArtinGalois.MatrixLinearNs1798ArtinGaloisLe
public import Proofs.MatrixLinear.MatrixLinearNs1798MatrixLinearIff
public import Proofs.MatrixLinear.MatrixLinearNs1798MatrixLinearEqPart2
public import Proofs.ArtinGalois.MatrixLinearNs1798RepRepSubmodule
public import Proofs.ArtinGalois.MatrixLinearNs1798ArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrime
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealNormIdealPart2
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime
public import Proofs.ArtinGalois.ConvexMeasureNs392PolynomialRingsStruct50
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ArtinDedekindLSeries.MatrixLinearNs1798

open NumberField

theorem RepFinrankStruct2 {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = combinatorics_graph_prop_lem_596 H (fun _ => 1) g - combinatorics_graph_prop_lem_596 H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, ρ, hχ, h0⟩ := RepRepSubmoduleStruct (repDef (G := G)) (matrixZmodDef_34 H')
    (matrixZmodDef_34 H) (artin_galois_le_lem_1776 h) (fun g => artin_galois_mem_lem_1008 H' g) (fun g => artin_galois_mem_lem_1008 H g)
    (fun y _ hy => artin_galois_mem_lem_428 H' hy)
  refine ⟨W, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, ρ, fun g => ?_, h0⟩
  rw [hχ g, matrix_linear_eq_lem_4146, matrix_linear_eq_lem_4146]

theorem RepFinrankStruct4 {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (combinatorics_graph_prop_lem_596 (H₁ ⊓ H₂) (fun _ => 1) g + combinatorics_graph_prop_lem_596 (H₁ ⊔ H₂) (fun _ => 1) g) -
        (combinatorics_graph_prop_lem_596 H₁ (fun _ => 1) g + combinatorics_graph_prop_lem_596 H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : matrixZmodDef_34 H₁ ⊔ matrixZmodDef_34 H₂ ≤ matrixZmodDef_34 (H₁ ⊓ H₂) :=
    sup_le (artin_galois_le_lem_1776 inf_le_left) (artin_galois_le_lem_1776 inf_le_right)
  have hm : ∀ g, ∀ x ∈ matrixZmodDef_34 H₁ ⊔ matrixZmodDef_34 H₂, repDef g x ∈ matrixZmodDef_34 H₁ ⊔ matrixZmodDef_34 H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (artin_galois_mem_lem_1008 H₁ g a ha) (artin_galois_mem_lem_1008 H₂ g b hb)
  obtain ⟨W, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, ρ, hχ, h0⟩ := RepRepSubmoduleStruct (repDef (G := G))
    (matrixZmodDef_34 H₁ ⊔ matrixZmodDef_34 H₂) (matrixZmodDef_34 (H₁ ⊓ H₂)) hU hm (fun g => artin_galois_mem_lem_1008 _ g)
    (fun y _ hy => Submodule.mem_sup_left (artin_galois_mem_lem_428 H₁ hy))
  refine ⟨W, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, ρ, fun g => ?_, h0⟩
  have hs := matrix_linear_eq_of_submodule_lem_126 (repDef g) (matrixZmodDef_34 H₁) (matrixZmodDef_34 H₂) (artin_galois_mem_lem_1008 H₁ g)
    (artin_galois_mem_lem_1008 H₂ g)
  rw [artin_galois_eq_lem_6154, matrix_linear_eq_lem_4146, matrix_linear_eq_lem_4146, matrix_linear_eq_lem_4146] at hs
  rw [hχ g, matrix_linear_eq_lem_4146]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artin_galois_eq_lem_1110 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    repSumDef (fun g => φ g - ψ g) s = repSumDef φ s - repSumDef ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, CoreArithmeticNs70.sum_mem_lem_414 Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem artin_galois_eq_lem_5756 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    repSumDef (fun g => φ g + ψ g) s = repSumDef φ s + repSumDef ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, CoreArithmeticNs70.sum_mem_lem_414 Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem dedekind_zeta_eq_of_galois_lem_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (repSumDef (K := ℚ) (L := M) (combinatorics_graph_prop_lem_596 (artinGaloisDef_436 K M) (fun _ => 1)) s) := by
  rw [← CoreArithmeticNs70.dedekind_zeta_eq_of_galois_lem (L := M) hs]
  congr 1
  exact (CoreArithmeticNs70.artin_galois_prop_of_galois_lem_28 (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem dedekind_zeta_eq_of_galois_lem_4 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (repSumDef (K := ℚ) (L := M) (combinatorics_graph_prop_lem_596 (artinGaloisDef_1488 K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [dedekind_zeta_eq_of_galois_lem_2 (K := K) (M := M) hs, artin_galois_eq_lem_604 K]

theorem artin_galois_lt_of_rep_galois_lem (h : RepGaloisStruct) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (repSumDef (zetaLseriesDef_10 ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P h_step_hyp_25710 using hex
  obtain ⟨f, hf, mvpoly_poly_tot_deg_le_lem_206⟩ := hP P h_step_hyp_25710
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := mvpoly_poly_tot_deg_le_lem_206 s hs
  rw [h0, pow_zero, div_one] at h1
  exact (CoreArithmeticNs70.ideal_norm_ideal_eq_of_prime_spectrum_rep_lem ρ P h_step_hyp_25710 hs).unique h1

theorem artin_galois_eq_lem_8288 (h : RepGaloisStruct) : DedekindZetaDiffStruct2 := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := ConvexMeasureNs392.PolynomialRingsStruct50 K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := RepFinrankStruct2 (artin_galois_le_lem_1500 (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := artin_galois_lt_of_rep_galois_lem h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekind_zeta_eq_of_galois_lem_2 (K := L) (M := M) hs, dedekind_zeta_eq_of_galois_lem_2 (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : zetaLseriesDef_10 ρ = fun g => combinatorics_graph_prop_lem_596 (artinGaloisDef_436 L M) (fun _ => 1) g -
      combinatorics_graph_prop_lem_596 (artinGaloisDef_436 K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, artin_galois_eq_lem_1110 _ _ hs]
  ring

theorem artin_galois_eq_lem_2544 (h : RepGaloisStruct) : DedekindZetaDiffStruct := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, h_step_hyp_30244, _, h_step_hyp_49034, _, h_step_hyp_40706⟩ := ConvexMeasureNs392.PolynomialRingsStruct50 ℚ M₀
  clear h_step_hyp_40706 h_step_hyp_49034 h_step_hyp_30244
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := RepFinrankStruct4 (artinGaloisDef_1488 K₁ M) (artinGaloisDef_1488 K₂ M)
  obtain ⟨f, hf, hfe⟩ := artin_galois_lt_of_rep_galois_lem h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekind_zeta_eq_of_galois_lem_4 (M := M) (K₁ ⊔ K₂) hs, dedekind_zeta_eq_of_galois_lem_4 (M := M) (K₁ ⊓ K₂) hs,
    dedekind_zeta_eq_of_galois_lem_4 (M := M) K₁ hs, dedekind_zeta_eq_of_galois_lem_4 (M := M) K₂ hs, artin_galois_eq_lem_6058, artin_galois_eq_of_galois_lem_12,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : zetaLseriesDef_10 ρ = fun g =>
      (combinatorics_graph_prop_lem_596 (artinGaloisDef_1488 K₁ M ⊓ artinGaloisDef_1488 K₂ M) (fun _ => 1) g +
        combinatorics_graph_prop_lem_596 (artinGaloisDef_1488 K₁ M ⊔ artinGaloisDef_1488 K₂ M) (fun _ => 1) g) -
      (combinatorics_graph_prop_lem_596 (artinGaloisDef_1488 K₁ M) (fun _ => 1) g + combinatorics_graph_prop_lem_596 (artinGaloisDef_1488 K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, artin_galois_eq_lem_1110 _ _ hs, artin_galois_eq_lem_5756 _ _ hs, artin_galois_eq_lem_5756 _ _ hs]
  ring

end ArtinDedekindLSeries.MatrixLinearNs1798
