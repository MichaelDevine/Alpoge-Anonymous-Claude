import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_9577 : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def complexDef_319 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → matrixDef_329 ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, matrixDef_329 ℂ (aux_sym_165 c i) D) ∧
    (∀ w ∈ D, ∀ i j, aux_sym_1133 ℂ (aux_sym_165 c j) w (Pi.single i 1) - aux_sym_1133 ℂ (aux_sym_165 c i) w (Pi.single j 1) =
      aux_sym_165 c i w * aux_sym_165 c j w - aux_sym_165 c j w * aux_sym_165 c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      aux_sym_1133 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • aux_sym_165 c i (a u)) * c (a u)
def auxDef_10136 : Prop := aux_sym_4540 → aux_sym_9513 → complexDef_319
def complexDef_247 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), ConvexComplexStruct a Δ D → (∀ i, matrixDef_329 ℂ (ω i) D) → (∀ i p q, complexDef_202 D fun w => ω i w p q) →
    ∃ aux_sym_8753 ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a aux_sym_8753)) ∧
      ∀ᶠ w in 𝓝 (a aux_sym_8753), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def auxDef_6786 : Prop := aux_sym_4540 → aux_sym_3759 → aux_sym_10678 → complexDef_247
def complexDef_580 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (aux_sym_8753 : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a aux_sym_8753 →
    (∀ i, matrixDef_329 ℂ (ω i) {a aux_sym_8753}) → (∀ i k, AnalyticAt ℂ (μ i k) (a aux_sym_8753)) →
    (∀ᶠ w in 𝓝 (a aux_sym_8753), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 aux_sym_8753, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (aux_sym_1133 ℂ (ω j) (a u) (Pi.single i 1) - aux_sym_1133 ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 aux_sym_8753, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a aux_sym_8753))
def auxDef_3382 : Prop := aux_sym_9577 → complexDef_580
def aux_sym_10729 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), ConvexComplexStruct a Δ D → matrixDef_329 ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, complexDef_202 D fun w => aux_sym_165 c i w p q) →
    ∃ aux_sym_8753 ∈ Δ, ∑ i, deriv (fun t => a t i) aux_sym_8753 • aux_sym_165 c i (a aux_sym_8753) = 0 ∧
      matrixSubmoduleComplexDef_5 (Submodule.span ℂ (Set.range fun i => aux_sym_165 c i (a aux_sym_8753))) ∧
      ∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i (a aux_sym_8753))
def auxDef_4003 : Prop := aux_sym_3759 → aux_sym_10678 → complexDef_319 → complexDef_247 → complexDef_580 → aux_sym_10729
def aux_sym_7296 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    matrixDef_329 ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ 𝔥) →
    (∃ aux_sym_3055 ∈ D, c aux_sym_3055 = 1) → ∀ w ∈ D, c w ∈ aux_sym_4554 𝔥
def auxDef_11329 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_9577 → complexDef_319 → aux_sym_7296
def complexDef_538 : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (aux_sym_7426 : (d → ℂ) → AuxNs196 g ℂ) (σ : (d → ℂ) → complexDef_360 g) (w z : d → ℂ),
  matrixDef_329 ℂ aux_sym_7426 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (aux_sym_7426 y).toBlocks₁₂ = sym (σ y) * (aux_sym_7426 y).toBlocks₂₂) →
    (aux_sym_7426 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (aux_sym_1133 ℂ aux_sym_7426 w z * (aux_sym_7426 w)⁻¹) = 0
def auxDef_10916 : Prop := aux_sym_4540 → complexDef_538
def complexSumDef_40 : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : aux_sym_3628 g) (ω : d1 ⊕ d2 → AuxNs196 g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (aux_sym_3628 g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def AuxNs475 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : AuxNs2909 g m) (v1 : complexDef_360 g) (C : AuxNs4271 U v1)
  (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g))) (Γ : Subgroup (aux_sym_5458 g)) (𝔥 : Submodule ℂ (AuxNs196 g ℂ))
  (s : (d → ℂ) → complexDef_360 g) (aux_sym_7426 : (d → ℂ) → AuxNs196 g ℂ) (aux_sym_6643 : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s aux_sym_6643 → matrixDef_329 ℂ aux_sym_7426 {aux_sym_6643} → aux_sym_7426 aux_sym_6643 = C.G (s aux_sym_6643) →
    (∀ᶠ w in 𝓝 aux_sym_6643, (w, s w, fun e : aux_sym_8611 g × aux_sym_8611 g => aux_sym_7426 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ aux_sym_7426 w * (C.G (s w))⁻¹ ∈ aux_sym_4554 𝔥) →
    ∀ γ ∈ Γ, complexDef_221 𝔥 (auxDef_13176 ℂ γ)
def aux_decl_861 : Prop := aux_sym_4540 → auxDef_14008 → AuxNs475
def aux_sym_1183 : Prop := ∀ (g : ℕ) (Γ : Subgroup (aux_sym_5458 g)) (𝔥 : Submodule ℂ (AuxNs196 g ℂ)) (N : Set (AuxNs196 g ℚ)), matrixSubmoduleComplexDef_5 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ aux_sym_2804 𝔥, auxDef_13176 ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, subgroupFinsetSumDef_2 ℂ Γ a) →
    ∀ z ∈ aux_sym_2134 (submoduleDef_92 N : Set (AuxNs196 g ℝ)), z.map ofReal ∈ 𝔥
def aux_sym_6445 : Prop := ∀ (g : ℕ) (α : ℂ → complexDef_360 g) (Δ : Set ℂ) (L : Submodule ℝ (AuxNs196 g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (aux_sym_7103 g) → ∀ aux_sym_8753 ∈ Δ, AuxNs285 (aux_sym_10930 (α aux_sym_8753)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 aux_sym_8753, aux_sym_10930 (α u) - aux_sym_10930 (α aux_sym_8753) ∈ L) →
    ∀ u ∈ Δ, AuxNs285 (aux_sym_10930 (α u)) L ∧ aux_sym_10930 (α u) - aux_sym_10930 (α aux_sym_8753) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (aux_sym_10930 (α u))) = Module.finrank ℝ ↥(L ⊓ pp (aux_sym_10930 (α aux_sym_8753)))
def aux_decl_736 : Prop := aux_sym_6704 → aux_sym_8014 → finrankSubmoduleContinuousDef → aux_sym_6445
def auxDef_11668 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g) (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    AuxStruct28 C α ρ a → ∀ X : AuxStruct121 C α ρ a, ∃ aux_sym_8753 ∈ X.Δ, ∃ (S : Set (aux_sym_953 g (d1 ⊕ d2) (aux_sym_8611 g × aux_sym_8611 g)))
      (Γ : Subgroup (aux_sym_5458 g)) (𝔥 : Submodule ℂ (AuxNs196 g ℂ)) (E : Submodule ℂ (aux_sym_3628 g)),
      Γ ≤ U.Γ ∧ MvpolySubgroupComplexStruct6 X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : aux_sym_8611 g × aux_sym_8611 g => X.aux_sym_7426 w e.1 e.2) ∈ S ∧ ∀ j, aux_sym_165 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => aux_sym_165 X.c i (a aux_sym_8753)) ∧ matrixSubmoduleComplexDef_5 𝔥 ∧ (∀ γ ∈ Γ, complexDef_221 𝔥 (auxDef_13176 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α aux_sym_8753)) b ∈ E
def auxDef_2713 : Prop := AuxNs335 → auxDef_11752 → complexDerivDef_4 → aux_sym_10289 → aux_sym_10729 → aux_sym_7296 → complexDef_538 → complexSumDef_40 → AuxNs475 → auxDef_11668
def aux_sym_3388 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ aux_sym_7103 g → AuxStruct28 C α ρ a → AuxStruct121 C α ρ a →
    ∃ aux_sym_8753 ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (AuxNs196 g ℚ), (∀ b ∈ 𝔫, auxDef_7669 b) ∧
      AuxNs285 (aux_sym_10930 (α aux_sym_8753)) (submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))) ∧
      (∀ᶠ u in 𝓝 aux_sym_8753, aux_sym_10930 (α u) - aux_sym_10930 (α aux_sym_8753) ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))) ∧
      Module.finrank ℝ ↥(submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)) ⊓ pp (aux_sym_10930 (α aux_sym_8753))) + 2 ≤ 2 * Fintype.card d1
def aux_decl_555 : Prop := aux_sym_6704 → auxDef_11668 → auxDef_11167 → subgroupComplexDef_7 → auxDef_10251 → aux_sym_8971 → finrankSubmoduleComplexDef_4 → aux_sym_1183 → aux_sym_3388
def auxDef_6694 : Prop := auxDef_10251 → aux_sym_5841 → complexDef_286 → complexDef_340 → aux_sym_6445 → aux_sym_3388 → complexAnalyticEventuallyDef_22

theorem aux_lem_11724 (mon : auxDef_11167) (u1 : aux_sym_4540) (aux_sym_8753 : auxDef_2339) (aux_sym_7167 : aux_sym_6704) (aux_sym_4350 : aux_sym_2033) (aux_sym_4079 : auxDef_9380) (aux_sym_725 : aux_decl_689) (c0 : AuxNs195) (aux_sym_3677 : complexAnalyticDerivDef_5)
    (aux_sym_10257 : auxDef_3502) (aux_sym_3004 : mvpolyComplexEventuallyDef_6) (aux_sym_2445 : auxDef_527) (c1 : auxDef_442) (aux_sym_8034 : aux_decl_742) (aux_sym_6006 : auxDef_9425) (aux_sym_4147 : subgroupComplexDef_7) (aux_sym_9967 : auxDef_10251)
    (a3 : aux_sym_8971) (aux_sym_5123 : finrankSubmoduleContinuousDef) (aux_sym_9149 : auxDef_9340) (n0 : aux_sym_3759) (n1 : aux_sym_10678) (aux_sym_3207 : auxDef_1159) (aux_sym_2544 : auxDef_11126) (aux_sym_8021 : complexFinsetDef_20)
    (aux_sym_10609 : mvpolyPolyComplexDef_3) (aux_sym_9071 : auxDef_7376) (aux_sym_9878 : auxDef_12466) (aux_sym_4083 : auxDef_10598) (aux_sym_10570 : auxDef_11691) (aux_sym_4656 : auxDef_3551) (aux_sym_9923 : auxDef_981) (aux_sym_3389 : aux_sym_9577)
    (aux_sym_498 : auxDef_10136) (aux_sym_4234 : auxDef_6786) (aux_sym_10191 : auxDef_3382) (aux_sym_8407 : auxDef_4003) (aux_sym_6691 : auxDef_11329) (aux_sym_6995 : auxDef_10916) (aux_sym_8371 : complexSumDef_40)
    (t1 : aux_decl_861) (t2 : aux_sym_1183) (aux_sym_9222 : aux_decl_736) (core : auxDef_2713) (aux_sym_8421 : aux_decl_555) (aux_sym_6696 : auxDef_6694) : complexAnalyticEventuallyDef_22 :=
  have h_step_16519 := aux_sym_725 u1 aux_sym_7167 aux_sym_4350
  have a' := aux_sym_10257 c0 aux_sym_3677
  have aux_sym_2268 := aux_sym_3207 aux_sym_3677
  have nb := aux_sym_2544 n0
  have h_step_32024 := aux_sym_9071 n0 aux_sym_10609
  have aux_sym_10261 := aux_sym_498 u1 (aux_sym_8753 u1)
  aux_sym_6696 aux_sym_9967 (aux_sym_9878 n1 aux_sym_2268 nb aux_sym_8021) (aux_sym_4083 c0 n1 aux_sym_10609) (aux_sym_10570 u1 aux_sym_3677) (aux_sym_9222 aux_sym_7167 h_step_16519 aux_sym_5123)
    (aux_sym_8421 aux_sym_7167 (core (c1 (aux_sym_4079 u1) a' (aux_sym_2445 a' aux_sym_3004)) (aux_sym_8034 (aux_sym_4079 u1)) (aux_sym_4656 n0 n1 aux_sym_2268 nb h_step_32024)
      (aux_sym_9923 u1 (aux_sym_8753 u1) n0 aux_sym_2268 nb h_step_32024) (aux_sym_8407 n0 n1 aux_sym_10261 (aux_sym_4234 u1 n0 n1) (aux_sym_10191 aux_sym_3389)) (aux_sym_6691 u1 (aux_sym_8753 u1) aux_sym_3389 aux_sym_10261) (aux_sym_6995 u1) aux_sym_8371
      (t1 u1 (aux_sym_6006 (aux_sym_4079 u1)))) mon aux_sym_4147 aux_sym_9967 a3 (aux_sym_9149 aux_sym_7167) t2)
end aux_sym_9078.aux_sym_5475
