import Proofs.Measure.MeasurableMeasureIntegrable29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def auxDef_2564 (P : ∀ (_ : aux_sym_6599) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (aux_sym_360 ι) → ℕ → ∀ C : I → aux_sym_10149 d, (∀ i, (C i).κ → aux_sym_360 ι) → Prop) : Prop :=
  ∀ (A : aux_sym_6599) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (aux_sym_360 ι)) r (C : I → aux_sym_10149 d) s, aux_sym_384 p r → aux_sym_7508 p C s → (aux_sym_10448 A p C s).NeBot → P A p r C s
def auxDef_5734 : Prop := auxDef_2564 fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), aux_sym_6058 p (aux_sym_4751 (C ∘ f) (fun i => s (f i)) 0) →
  aux_sym_10448 A p (C ∘ f) (fun i => s (f i)) = aux_sym_10448 A p C s
def aux_sym_9311 : Prop := auxDef_2564 fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, aux_sym_6058 p (aux_sym_4751 C s 0) → AuxNs5324 (aux_sym_251 p (aux_sym_4751 C s 0)) r δ → aux_sym_6687 ν c →
  ∃ μ, idealComplexTendstoDef A p (aux_sym_10448 A p C s) μ ∧ ∀ᵐ τ ∂A.P, complexDef_576 p C s τ ν δ (μ τ)
def auxDef_2013 : Prop := auxDef_8334 fun ι _ p _ => ∀ (A : aux_sym_6599) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → idealComplexTendstoDef A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → aux_sym_360 ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → aux_sym_5257 A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → idealComplexTendstoDef A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (aux_sym_8248 τ a) z) = μ' τ
def auxDef_12972 : Prop := ∀ (A : aux_sym_6599) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → aux_sym_360 ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (aux_sym_360 ι), p.IsPrime →
  idealSubfieldComplexDef c p → (∃ᶠ y in gen p, A.h (ev (aux_sym_3151 ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def auxDef_13518 : Prop := auxDef_2564 fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (aux_sym_360 ι)) (μ' : ℕ → aux_sym_7172 ι) (D : ℕ → AuxNs120 → ℝ≥0∞),
  aux_sym_6058 p (aux_sym_4751 C s 0) → idealComplexTendstoDef A p (aux_sym_10448 A p C s) μ → AuxNs282 Sᶜ → (∀ g ∉ p, AuxNs282 {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ idealSubfieldComplexDef c (p' n) ∧ (aux_sym_10448 A (p' n) C s).NeBot ∧ idealComplexTendstoDef A (p' n) (aux_sym_10448 A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, aux_sym_181 (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => aux_sym_181 (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def aux_sym_9507 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def algHomComplexAevalDef : Prop := ∀ (A : aux_sym_6599) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → aux_sym_10149 d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ aux_sym_10583.aux_sym_407 ℂ (y i)) → let aux_sym_10453 := fun S : Set I => aux_sym_270 A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, aux_sym_10583.aux_sym_138 (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : aux_sym_360 (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), aux_sym_270 A C y → aux_sym_270 A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → aux_sym_270 A C y → aux_sym_270 A C z) ∧ (∀ i, aux_sym_270 A C y ↔ aux_sym_270 A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, aux_sym_10453 S → aux_sym_10453 T → aux_sym_9507 (R (S ∩ T)) (R S) → aux_sym_10453 (S ∪ T)) ∧ (∀ S T, aux_sym_10453 S → aux_sym_10453 T → aux_sym_10583.aux_sym_79 ℂ (R (S ∪ T)) = aux_sym_10583.aux_sym_79 ℂ (R S) + aux_sym_10583.aux_sym_79 ℂ (R T) → aux_sym_10453 (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (aux_sym_270 A C y ↔ ∀ i, (C i).AuxStruct28 (x i))) ∧ (∀ n > 0, J (F n y) = J y → aux_sym_270 A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → aux_sym_9507 (⋃ i ∈ S, aux_sym_10583.aux_sym_138 (z i)) (⋃ i, aux_sym_10583.aux_sym_138 (z i)) → aux_sym_10453 S → aux_sym_270 A C y
open AuxNs5946
abbrev aux_decl_458 {M D : ℕ} (θ : AuxNs1847 ℂ M D) : aux_sym_10149 D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ aux_sym_10583.aux_sym_407 ℂ _), fun _ _ => (bot_le : ⊥ ≤ aux_sym_10583.aux_sym_407 ℂ _), fun x _ h => θ.aux_sym_8135 x (congrFun h)⟩
def complexDef_386 (A : aux_sym_6599) {M D : ℕ} (θ : AuxNs1847 ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, auxDef_7163 {x : Fin (M + 1) → ℂ | aux_sym_260 A (aux_decl_458 θ) x < ε} S
def complexDef_333 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs4790 Y → complexDef_347 f Y → auxDef_7163 f.aux_decl_996 Y
def auxDef_786 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → aux_sym_360 ι) (p : Ideal (aux_sym_360 ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (aux_sym_360 ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def complexEventuallyFilterDef_9 : Prop := ∀ d (C : aux_sym_10149 d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : AuxNs1847 ℂ M (d ^ j), ∀ x ∈ aux_sym_1908 C.J, θ.aux_sym_387 (x ∘ e) = (ev C.F)^[j] x ∘ e
def aux_sym_8411 : Prop := ∀ A N d (f : AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs4790 Y → complexDef_386 A f Y → complexDef_347 f Y
def auxDef_6280 : Prop := complexDef_108 → aux_decl_241 → aux_sym_8411 → complexDef_333 → auxDef_11933 ∧ AuxNs4944

end aux_sym_10601.A
