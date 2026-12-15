import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.CoreArithmetic.MatrixLinearNs2372PolynomialRingsMem
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1562DiffDetEq

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.CoreArithmeticNs1006
open Matrix Complex MatrixLinearNs2372
variable {g : ℕ}

theorem core_arithmetic_eq_lem_24950 (a b : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction (a * b).1 τ = arithmeticAction a.1 (arithmeticAction b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [h1, h1, h1, Submonoid.coe_mul, show combinatoricsGraphDef_32 (a.1 * b.1) = combinatoricsGraphDef_32 a.1 * combinatoricsGraphDef_32 b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem polynomial_rings_mem_lem_578 (a : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction a.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem core_arithmetic_eq_lem_248 {τ : ArtinGaloisNs1088 g} : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := abelian_heights_eq_lem_1568 g
  rw [h1, OneMemClass.coe_one, show combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 by simp [combinatoricsGraphDef_32]]
  exact (h3 τ).1
theorem core_arithmetic_eq_lem_17706 (a : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction a⁻¹.1 (arithmeticAction a.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 _ _ hτ, inv_mul_cancel, core_arithmetic_eq_lem_248]
theorem core_arithmetic_eq_lem_540 (a : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction a.1 (arithmeticAction a⁻¹.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 _ _ hτ, mul_inv_cancel, core_arithmetic_eq_lem_248]
theorem cont_eq_lem_394 (a : IsMultiplicativeSpectrumPoint g) : ContinuousOn (arithmeticAction a.1) (absDef_314 g) := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [show arithmeticAction a.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def IsDiffOnDiffMatrixMemPred2 (W : Set (ArtinGaloisNs1088 g)) (u : ArtinGaloisNs1088 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def core_arithmetic_prop_of_tendsto_lem_2 (W : Set (ArtinGaloisNs1088 g)) : Subgroup (IsMultiplicativeSpectrumPoint g) where
  carrier := {γ | ∀ τ ∈ absDef_314 g, arithmeticAction γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [core_arithmetic_eq_lem_24950 _ _ hτ, ha _ (polynomial_rings_mem_lem_578 b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [core_arithmetic_eq_lem_248]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (polynomial_rings_mem_lem_578 a⁻¹ hτ), core_arithmetic_eq_lem_540 _ hτ]
structure MatrixLinearNs1254 (M : ℕ) (W : Set (ArtinGaloisNs1088 g)) (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) : Prop where
  le : Δ ≤ artin_galois_exists_of_submodule_lem g M
  abs_ne_zero_lem_140 : Δ ≤ core_arithmetic_prop_of_tendsto_lem_2 W
  fin : (Δ.subgroupOf (core_arithmetic_prop_of_tendsto_lem_2 W)).FiniteIndex
structure NormStruct26 (W : Set (ArtinGaloisNs1088 g)) (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) (M b : ℕ) (u : ArtinGaloisNs1088 g → ℂ) : Prop where
  artin_galois_prop_lem_1672 : IsDiffOnDiffMatrixMemPred2 W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = arithmeticAction δ.1 τ) ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ b

variable {W : Set (ArtinGaloisNs1088 g)} {Δ : Subgroup (IsMultiplicativeSpectrumPoint g)} {M : ℕ} {u : ArtinGaloisNs1088 g → ℂ}
theorem core_arithmetic_eq_lem_316 {b : ℕ} (hW : W ⊆ absDef_314 g) (h : NormStruct20 M b u) : NormStruct26 W Δ M b u :=
  ⟨h.artin_galois_prop_lem_1672.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem core_arithmetic_eq_lem_24590 {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hL : ConvexMeasureCellNs8 g M 𝒯) (W : Set (ArtinGaloisNs1088 g)) : MatrixLinearNs1254 M W (artin_galois_exists_of_submodule_lem g M ⊓ core_arithmetic_prop_of_tendsto_lem_2 W) := by
  have := (core_arithmetic_le_lem_1154 g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem diff_on_diff_eq_lem_20 {τ₀ : ArtinGaloisNs1088 g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → ArtinGaloisNs1088 g} (hΦ : ComplexAnalyticNs64 W τ₀ m D Φ)
    (hu : IsDiffOnDiffMatrixMemPred2 W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.artin_galois_prop_lem_1672 fun w hw => hΦ.IsAbsExistsPred156.le ⟨w, hw, rfl⟩
theorem diff_eq_lem_114 (γ : IsMultiplicativeSpectrumPoint g) (σ S : ArtinGaloisNs1088 g) (hu : IsDiffOnDiffMatrixMemPred2 W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ absDef_314 g)
    (hz' : ∀ᶠ w in nhds z, arithmeticAction γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (arithmeticAction γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => arithmeticAction γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      MatrixLinearNs1562.diff_eq_lem_108 abelian_heights_eq_lem_1568 γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => arithmeticAction γ.1 (σ + w • S) i j)
      {w | arithmeticAction γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem abs_le_of_sum_lem {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ₀) (hΔ : MatrixLinearNs1254 M (submoduleAbsDef 𝔩 τ₀) Δ) {C : Set (ArtinGaloisNs1088 g)} (hC : C ⊆ absDef_314 g)
    (hc : IsCompact C) : ∃ K ⊆ submoduleAbsDef 𝔩 τ₀, IsCompact K ∧ ∀ (γ : IsMultiplicativeSpectrumPoint g), ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, arithmeticAction γ.1 τ ∈ C → τ ∈ abelian_heights_le_lem_94 Δ K := by
  have h1 := (core_arithmetic_eq_lem_12172 g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) C × (core_arithmetic_prop_of_tendsto_lem_2 (submoduleAbsDef 𝔩 τ₀) ⧸ Δ.subgroupOf (core_arithmetic_prop_of_tendsto_lem_2 (submoduleAbsDef 𝔩 τ₀))),
      arithmeticAction (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((cont_eq_lem_394 _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(matrix_linear_mem_lem_1424 g _ _ hN).2.2.1 _ (polynomial_rings_mem_lem_578 _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) C := ⟨arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = arithmeticAction (y Z).1 '' submoduleAbsDef 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ core_arithmetic_prop_of_tendsto_lem_2 (submoduleAbsDef 𝔩 τ₀) := fun σ hσ => by
      rw [core_arithmetic_eq_lem_24950 _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (arithmeticAction γ⁻¹.1) e1
        rw [core_arithmetic_eq_lem_540 _ (polynomial_rings_mem_lem_578 _ hσ), core_arithmetic_eq_lem_17706 _ hw.1, core_arithmetic_eq_lem_17706 _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, core_arithmetic_eq_lem_17706 _ hw.1]
    let q : core_arithmetic_prop_of_tendsto_lem_2 (submoduleAbsDef 𝔩 τ₀) ⧸ Δ.subgroupOf (core_arithmetic_prop_of_tendsto_lem_2 (submoduleAbsDef 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.abs_ne_zero_lem_140 d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (core_arithmetic_eq_lem_24950 _ _ hτ.1).symm⟩⟩,
      (core_arithmetic_eq_lem_17706 _ hτ.1).symm⟩

end CoreArithmeticNs192.CoreArithmeticNs1006
