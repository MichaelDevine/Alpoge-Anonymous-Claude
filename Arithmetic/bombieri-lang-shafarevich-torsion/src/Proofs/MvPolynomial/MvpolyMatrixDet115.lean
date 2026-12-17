import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_14145 : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure aux_decl_1008 {g : ℕ} (φ : complexDef_360 g → ℝ) : Prop where
  aux_sym_5420 : AnalyticOnNhd ℝ φ (aux_sym_7103 g)
  sub : ∀ (τ : ℂ → complexDef_360 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ aux_sym_7103 g → 0 ≤ aux_sym_2369 (fun z => φ (τ z)) u
  aux_sym_6938 : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ aux_sym_7103 g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |aux_sym_10930 v i j| ≤ X) → φ v ≤ C * Real.log X
def AuxNs864 : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : MvpolyMatrixLinearMapStruct g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    aux_decl_1008 (fun v => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) B) ∧
    ∀ (τ : ℂ → complexDef_360 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ aux_sym_7103 g →
      aux_sym_2369 (fun z => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.aux_sym_9310 (aux_sym_1133 ℝ (fun z => aux_sym_10930 (τ z)) u 1) * B = B * C
def aux_decl_702 : Prop := aux_sym_4540 → aux_sym_8014 → AuxNs249 → AuxNs864
def mvpolySubgroupComplexDef_23 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ φ : complexDef_360 g' → ℝ, aux_decl_1008 φ →
    (∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f AuxNs14 →
    (∀ u ∈ AuxNs14, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def auxDef_11039 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_14 → aux_sym_5953 → mvpolySubgroupComplexDef_23
def mvpolySubgroupComplexDef_15 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ φ : complexDef_360 g' → ℝ, aux_decl_1008 φ →
    (∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def auxDef_10470 : Prop := auxDef_1825 → AuxNs452 → mvpolySubgroupComplexDef_23 → mvpolySubgroupComplexDef_15
def mvpolySubgroupComplexDef_3 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ →
    ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ (φ : complexDef_360 g' → ℝ) (c : ℝ), ContinuousOn φ (aux_sym_7103 g') →
    (∀ γ : Γ, ∀ v ∈ aux_sym_7103 g', φ (auxDef_2809 (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ aux_sym_6643 σ, AnalyticAt ℂ σ aux_sym_6643 ∧ ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def mvpolySubmoduleSubgroupDef_2 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ L : Submodule ℝ (AuxNs196 g' ℝ),
    (∃ aux_sym_6643 σ, AnalyticAt ℂ σ aux_sym_6643 ∧ ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, aux_sym_1133 ℝ (fun y => aux_sym_10930 (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, aux_sym_10930 (X.pr p.2.1) - aux_sym_10930 (X.pr p'.2.1) ∈ L
def auxDef_2968 : Prop := aux_sym_8014 → auxDef_14008 → mvpolySubmoduleSubgroupDef_2
def aux_sym_10644 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MvpolyMatrixLinearMapStruct g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.aux_sym_9310 (aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def aux_decl_787 : Prop := aux_sym_8014 → auxDef_14145 → AuxNs864 → mvpolySubgroupComplexDef_15 → mvpolySubgroupComplexDef_3 → mvpolySubmoduleSubgroupDef_2 → aux_sym_10644
def subgroupFinsetSumDef {g : ℕ} (Γ : Subgroup (aux_sym_5458 g)) (a : AuxNs196 g ℝ) : Prop :=
  ∃ (s : Finset (aux_sym_5458 g)) (c : aux_sym_5458 g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : AuxNs196 g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • auxDef_13176 ℝ γ b
def aux_sym_2402 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      subgroupFinsetSumDef X.π.range (aux_sym_10930 (X.pr q.2.1) - aux_sym_10930 (X.pr q'.2.1))
def aux_decl_494 : Prop := auxDef_7665 → matrixDef_11 → aux_sym_10644 → aux_sym_2402

def auxDef_7933 : Prop := ∀ (g : ℕ) (U : Set (AuxNs196 g ℚ)) (a : AuxNs196 g ℝ),
  a ∈ submoduleDef_92 U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def auxDef_5172 : Prop := ∀ (g : ℕ) (Γ : Subgroup (aux_sym_5458 g)) (a : AuxNs196 g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (subgroupFinsetSumDef Γ a → subgroupFinsetSumDef_2 ℚ Γ (a.map l)) ∧ (auxDef_7669 a → auxDef_7669 (a.map l))
def subgroupComplexDef_7 : Prop := ∀ (g : ℕ) (Γ : Subgroup (aux_sym_5458 g)),
  (∃ L : LieSubalgebra ℚ (AuxNs196 g ℚ), ∀ a, a ∈ L ↔ auxDef_7669 a ∧ subgroupFinsetSumDef_2 ℚ Γ a) ∧
  ∀ a, subgroupFinsetSumDef_2 ℚ Γ a → subgroupFinsetSumDef_2 ℝ Γ a ∧ subgroupFinsetSumDef_2 ℂ Γ a
def auxDef_10251 : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (AuxNs196 g ℚ)),
  (∀ a ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)), ∀ b ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)),
    a * b - b * a ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))) ∧
  ((∀ a ∈ 𝔫, auxDef_7669 a) → ∀ a ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)), auxDef_7669 a)
def auxDef_3266 : Prop := aux_sym_6704 → aux_sym_8014 → aux_sym_2402 → auxDef_7933 → auxDef_5172 → subgroupComplexDef_7 → auxDef_11167
def aux_sym_8971 : Prop := ∀ (g : ℕ) (J : AuxNs196 g ℝ) (L : Submodule ℝ (AuxNs196 g ℝ)), matrixDef_79 J → (∀ a ∈ L, auxDef_7669 a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → AuxNs285 J L → L ⊓ pp J ≤ aux_sym_2134 (L : Set (AuxNs196 g ℝ))
def finrankSubmoduleContinuousDef : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → AuxNs196 g ℝ)
  (L : Submodule ℝ (AuxNs196 g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ AuxNs285 (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def finrankSubmoduleComplexDef_4 : Prop := ∀ (g : ℕ), ∀ τ ∈ aux_sym_5808 g, ∀ (L : Submodule ℝ (AuxNs196 g ℝ)) (E : Submodule ℂ (aux_sym_3628 g)),
  L ≤ pp (aux_sym_5531 τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def auxDef_9340 : Prop := aux_sym_6704 → finrankSubmoduleComplexDef_4
def aux_sym_8648 : Prop := ∀ (g : ℕ) (J : AuxNs196 g ℝ) (L : Submodule ℝ (AuxNs196 g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → AuxNs285 J L →
    AuxNs285 J ((L ⊓ pp J) ⊔ aux_sym_2134 ((L ⊓ pp J : Submodule ℝ _) : Set (AuxNs196 g ℝ))) ∧
    ∀ b ∈ L, AuxNs285 b ((L ⊓ pp J) ⊔ aux_sym_2134 ((L ⊓ pp J : Submodule ℝ _) : Set (AuxNs196 g ℝ)))
def mvpolySubgroupComplexDef_18 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'), ∀ 𝔫, AuxNs2788 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (AuxNs196 g' ℚ),
      submoduleDef_92 (𝔫 : Set (AuxNs196 g' ℚ)) ⊓ pp (aux_sym_10930 (X.pr p.2.1)) ≤ submoduleDef_92 (𝔪 : Set (AuxNs196 g' ℚ)) → 𝔫 ≤ 𝔪
def auxDef_10999 : Prop := aux_sym_6704 → aux_sym_8014 → aux_sym_5891 → mvpolySubmoduleSubgroupDef_2 → auxDef_10251 → finrankSubmoduleContinuousDef → aux_sym_8648 → mvpolySubgroupComplexDef_18

theorem aux_lem_15916 (u1 : aux_sym_4540) (aux_sym_8753 : auxDef_2339) (aux_sym_7167 : aux_sym_6704) (aux_sym_4350 : aux_sym_2033) (aux_sym_4079 : auxDef_9380) (aux_sym_725 : aux_decl_689) (aux_sym_5151 : auxDef_2198) (aux_sym_5150 : auxDef_14005)
    (hs : matrixDef_11) (aux_sym_3496 : matrixTraceDef_5) (aux_sym_5336 : aux_decl_687) (aux_sym_1224 : normDef_35) (aux_sym_5555 : auxDef_4345) (aux_sym_4229 : complexDerivNormDef_19) (aux_sym_3657 : aux_decl_1002) (aux_sym_7365 : mvpolyComplexEvalDef_10)
    (aux_sym_3181 : aux_decl_746) (aux_sym_6006 : auxDef_9425) (aux_sym_10084 : auxDef_10046) (aux_sym_7749 : auxDef_9765) (aux_sym_10616 : auxDef_14145) (aux_sym_10527 : aux_decl_702) (aux_sym_7023 : auxDef_11039)
    (aux_sym_8262 : auxDef_10470) (aux_sym_2707 : mvpolySubgroupComplexDef_3) (aux_sym_791 : auxDef_2968) (aux_sym_9236 : aux_decl_787) (aux_sym_4183 : aux_decl_494) (aux_sym_9344 : auxDef_7933) (aux_sym_5580 : auxDef_5172)
    (aux_sym_4147 : subgroupComplexDef_7) (mon : auxDef_3266) : auxDef_11167 :=
  have h_step_16519 := aux_sym_725 u1 aux_sym_7167 aux_sym_4350
  mon aux_sym_7167 h_step_16519 (aux_sym_4183 (aux_sym_5150 u1 aux_sym_7167 aux_sym_4350 h_step_16519 (aux_sym_5151 u1 aux_sym_7167 h_step_16519)) hs
    (aux_sym_9236 h_step_16519 aux_sym_10616 (aux_sym_10527 u1 h_step_16519 (aux_sym_5336 u1 (aux_sym_8753 u1) aux_sym_3496))
      (aux_sym_8262 (aux_sym_3181 aux_sym_7365) (aux_sym_5555 aux_sym_1224) (aux_sym_7023 (aux_sym_4079 u1) (aux_sym_7749 (aux_sym_4079 u1) (aux_sym_10084 (aux_sym_4079 u1))) (aux_sym_3657 aux_sym_4229))) aux_sym_2707
      (aux_sym_791 h_step_16519 (aux_sym_6006 (aux_sym_4079 u1))))) aux_sym_9344 aux_sym_5580 aux_sym_4147
end aux_sym_9078.aux_sym_5475
