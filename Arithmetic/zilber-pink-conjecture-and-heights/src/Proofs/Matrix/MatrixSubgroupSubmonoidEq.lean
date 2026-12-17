import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixCompactFinsetMem
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41
import Proofs.Matrix.MatrixDetComplex8

set_option autoImplicit false
noncomputable section
namespace AuxNs383.aux_sym_2533
open Matrix Complex aux_sym_9078
variable {g : ℕ}

theorem aux_sym_10662 (a b : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 (a * b).1 τ = aux_sym_47 a.1 (aux_sym_47 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [h1, h1, h1, Submonoid.coe_mul, show aux_sym_345 (a.1 * b.1) = aux_sym_345 a.1 * aux_sym_345 b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem aux_sym_9938 (a : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 a.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem aux_sym_324 {τ : aux_sym_3628 g} : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := aux_lem_15994 g
  rw [h1, OneMemClass.coe_one, show aux_sym_345 (1 : AuxNs196 g ℤ) = 1 by simp [aux_sym_345]]
  exact (h3 τ).1
theorem aux_eq_lem_11418 (a : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 a⁻¹.1 (aux_sym_47 a.1 τ) = τ := by
  rw [← aux_sym_10662 _ _ hτ, inv_mul_cancel, aux_sym_324]
theorem aux_eq_lem_444 (a : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 a.1 (aux_sym_47 a⁻¹.1 τ) = τ := by
  rw [← aux_sym_10662 _ _ hτ, mul_inv_cancel, aux_sym_324]
theorem continuous_lem_223 (a : aux_sym_5458 g) : ContinuousOn (aux_sym_47 a.1) (aux_sym_5808 g) := by
  obtain ⟨h1, h2, -, h4⟩ := aux_lem_15994 g
  rw [show aux_sym_47 a.1 = complexDef_601 (aux_sym_345 a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def complexDerivDef_8 (W : Set (aux_sym_3628 g)) (u : aux_sym_3628 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def aux_decl_445 (W : Set (aux_sym_3628 g)) : Subgroup (aux_sym_5458 g) where
  carrier := {γ | ∀ τ ∈ aux_sym_5808 g, aux_sym_47 γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [aux_sym_10662 _ _ hτ, ha _ (aux_sym_9938 b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [aux_sym_324]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (aux_sym_9938 a⁻¹ hτ), aux_eq_lem_444 _ hτ]
structure AuxNs3202 (M : ℕ) (W : Set (aux_sym_3628 g)) (Δ : Subgroup (aux_sym_5458 g)) : Prop where
  le : Δ ≤ aux_sym_472 g M
  aux_sym_4428 : Δ ≤ aux_decl_445 W
  fin : (Δ.subgroupOf (aux_decl_445 W)).FiniteIndex
structure SubgroupComplexNormStruct (W : Set (aux_sym_3628 g)) (Δ : Subgroup (aux_sym_5458 g)) (M b : ℕ) (u : aux_sym_3628 g → ℂ) : Prop where
  aux_sym_5811 : complexDerivDef_8 W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = aux_sym_47 δ.1 τ) ∧ aux_sym_9136 M τ' = s • aux_sym_9136 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖aux_sym_9136 M τ‖ ^ b

variable {W : Set (aux_sym_3628 g)} {Δ : Subgroup (aux_sym_5458 g)} {M : ℕ} {u : aux_sym_3628 g → ℂ}
theorem aux_lem_623 {b : ℕ} (hW : W ⊆ aux_sym_5808 g) (h : ComplexNormStruct2 M b u) : SubgroupComplexNormStruct W Δ M b u :=
  ⟨h.aux_sym_5811.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem of_finset_lem_381 {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hL : AuxNs5727 g M 𝒯) (W : Set (aux_sym_3628 g)) : AuxNs3202 M W (aux_sym_472 g M ⊓ aux_decl_445 W) := by
  have := (aux_lem_5356 g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem complex_deriv_lem_85 {τ₀ : aux_sym_3628 g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → aux_sym_3628 g} (hΦ : AuxStruct121 W τ₀ m D Φ)
    (hu : complexDerivDef_8 W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.aux_sym_5811 fun w hw => hΦ.aux_sym_4418.le ⟨w, hw, rfl⟩
theorem complex_deriv_of_eventually_lem_15 (γ : aux_sym_5458 g) (σ S : aux_sym_3628 g) (hu : complexDerivDef_8 W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ aux_sym_5808 g)
    (hz' : ∀ᶠ w in nhds z, aux_sym_47 γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (aux_sym_47 γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => aux_sym_47 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      MatrixDetNs30.complex_deriv_of_eventually_lem_13 aux_lem_15994 γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => aux_sym_47 γ.1 (σ + w • S) i j)
      {w | aux_sym_47 γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem aux_decl_16 {𝔩 : Lie g} {τ₀ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ₀) (hΔ : AuxNs3202 M (aux_sym_179 𝔩 τ₀) Δ) {C : Set (aux_sym_3628 g)} (hC : C ⊆ aux_sym_5808 g)
    (hc : IsCompact C) : ∃ K ⊆ aux_sym_179 𝔩 τ₀, IsCompact K ∧ ∀ (γ : aux_sym_5458 g), ∀ τ ∈ aux_sym_179 𝔩 τ₀, aux_sym_47 γ.1 τ ∈ C → τ ∈ aux_sym_1032 Δ K := by
  have h1 := (aux_lem_15775 g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : aux_sym_6206 (aux_sym_179 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : aux_sym_6206 (aux_sym_179 𝔩 τ₀) C × (aux_decl_445 (aux_sym_179 𝔩 τ₀) ⧸ Δ.subgroupOf (aux_decl_445 (aux_sym_179 𝔩 τ₀))),
      aux_sym_47 (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((continuous_lem_223 _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(aux_lem_17283 g _ _ hN).2.2.1 _ (aux_sym_9938 _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : aux_sym_6206 (aux_sym_179 𝔩 τ₀) C := ⟨aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_47 (y Z).1 '' aux_sym_179 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ aux_decl_445 (aux_sym_179 𝔩 τ₀) := fun σ hσ => by
      rw [aux_sym_10662 _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (aux_sym_47 γ⁻¹.1) e1
        rw [aux_eq_lem_444 _ (aux_sym_9938 _ hσ), aux_eq_lem_11418 _ hw.1, aux_eq_lem_11418 _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, aux_eq_lem_11418 _ hw.1]
    let q : aux_decl_445 (aux_sym_179 𝔩 τ₀) ⧸ Δ.subgroupOf (aux_decl_445 (aux_sym_179 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.aux_sym_4428 d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (aux_sym_10662 _ _ hτ.1).symm⟩⟩,
      (aux_eq_lem_11418 _ hτ.1).symm⟩

end AuxNs383.aux_sym_2533
