module
public import Proofs.MatrixLinear.WittSubspaceNs1048Prime54
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2
import Proofs.ArtinGalois.WittSubspaceNs372ArtinGalois1546Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def IsCoreArithmeticEqPred10 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)) :=
  ev K _ ![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 0, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 1]

def submoduleDef_180 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, submoduleDef_36 _ K (wittDef_82 p K (sig v e z)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ

def submodulePrimeDef_12 (v : Fin 3) (θ : ℝ) : Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, submoduleDef_36 _ K (wittDef_82 p K (coreArithmeticDef_2004 v z)) (wittSubspaceDef_564 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem matrix_linear_lt_lem_174 : IsCoreArithmeticEqPred10 p K m = ev K _ fun k => threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K (WittSubspaceNs372.matrixLinearDef_184 k) := by
  unfold IsCoreArithmeticEqPred10
  congr 1
  funext k
  fin_cases k <;> rfl

theorem matrix_linear_prop_lem_1040 {ω : Fin 7 → ℝ} {γ : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (h : P ∈ IsSubmoduleAbsLePred p _ K ![ω 0, ω 1] γ) :
    IsCoreArithmeticEqPred10 p K m P ∈ IsSubmoduleAbsLePred p _ K ω γ := by
  have hω : (fun k => ω (WittSubspaceNs372.matrixLinearDef_184 k)) = ![ω 0, ω 1] := by
    funext k
    fin_cases k <;> rfl
  rw [matrix_linear_lt_lem_174, WittSubspaceNs372.witt_subspace_eq_lem_720 (WittSubspaceNs372.witt_subspace_eq_lem_2092 (m + 1))]
  exact WittSubspaceNs372.witt_subspace_mem_lem_462 _ (hω ▸ h)

theorem matrix_linear_mem_lem_156 [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    {R : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} (hP : P ∈ submoduleDef_190 p K m v e g₀) (hδ : P ∈ IsSubmoduleAbsLePred p _ K 1 δ) (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    IsCoreArithmeticEqPred10 p K m P * R ∈ (submoduleDef_180 p K m v e θ ⊓ submoduleDef_258 p _ K N) ⊔ (IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 {6}) g ⊓ submoduleDef_258 p _ K N) := by
  open WittSubspaceNs372 in
  rw [matrix_linear_lt_lem_174, supp_sum_mem_lem_32 v e P, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I _ => ?_
  have h_prod_mem_hyp_44 : artinGaloisDef_1574 K m v (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P)) *
      ev K _ (IsConvexMeasureLePred p K m v e) (monomial I 1) * R ∈ submoduleDef_258 p _ K N := witt_subspace_le_lem_714 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_54 v e hδ I) hR) hN
  by_cases hI : θ < deg_ne_lem p 1 I
  ·
    refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, h_prod_mem_hyp_44⟩
    rw [mul_comm (artinGaloisDef_1574 K m v _), mul_assoc]
    exact witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 mvpoly_poly_eq_lem) (witt_subspace_mem_lem_96 v e z hI) _
  ·
    set s := g₀ - (e + m + 1) * deg_ne_lem p 1 I
    have hs : g + θ + 1 ≤ s := by
      have : ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith
    have hk : g + θ < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    obtain ⟨B, hB⟩ := artin_galois_dvd_lem_4 v ((witt_subspace_iff_lem_34.1 hP) I)
    rw [hB, mul_assoc, mul_assoc] at h_prod_mem_hyp_44 ⊢
    exact split v e hk h_prod_mem_hyp_44

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
