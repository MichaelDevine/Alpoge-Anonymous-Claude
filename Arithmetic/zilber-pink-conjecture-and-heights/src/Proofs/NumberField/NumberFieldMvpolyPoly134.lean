import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs2
import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.Convex.ConvexMvpolyMatrix7
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z
open Matrix MvPolynomial Filter Topology Metric
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
open aux_sym_2832 (Over AuxNs6773)
open aux_sym_2832.aux_sym_7288 (AuxNs2700 complexDef_631)
variable {s : ℕ} {κ : Type}

abbrev aux_sym_8737 (s : ℕ) := Fin s → ℂ
def aux_sym_1254 (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) : List (Fin s) → (aux_sym_8737 s → ℂ) → aux_sym_8737 s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (aux_sym_1254 A l f) p (A p a)
def AuxNs251 (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (i : ℕ) (f : aux_sym_8737 s → ℂ) (p : aux_sym_8737 s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖aux_sym_1254 A l f p‖ ≤ x
abbrev AuxNs133 (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def aux_sym_133 {i : ℕ} (ν : AuxNs133 s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def aux_decl_357 {i : ℕ} (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (f : AuxNs133 s i → aux_sym_8737 s → ℂ) (p : aux_sym_8737 s) : ℂ := (of fun ν μ => aux_sym_1254 A (aux_sym_133 ν) (f μ) p).det
def aux_sym_8325 (s : ℕ) : aux_sym_8737 s → Fin s → aux_sym_8737 s := fun _ a => Pi.single a 1
abbrev aux_sym_3093 (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (mvpolyIdealComplexDef_8 aux_sym_4014 η)
def AuxNs2654 (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def aux_sym_4509 (η : κ → ℂ) (I : Fin s → κ) (β : aux_sym_8737 s → κ → ℂ) (w : aux_sym_8737 s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ aux_sym_3093 η ∧ β w' ∘ I = w'
def mvpolyDetComplexDef_2 {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (aux_sym_8737 s → κ → ℂ) → aux_sym_8737 s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, aux_sym_4509 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → AuxNs251 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, aux_sym_4509 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def complexDef_154 : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (h : aux_sym_8737 s → ℂ) (f : AuxNs133 s i → aux_sym_8737 s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    aux_decl_357 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (AuxNs133 s i) * aux_decl_357 (aux_sym_8325 s) f p
def detComplexAnalyticDef_3 : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) p (z : aux_sym_8737 s → aux_sym_8737 N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : aux_sym_8737 N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, AuxNs251 A i (fun w => z w j - z p j) p x) → AuxNs251 A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : aux_sym_8737 N → aux_sym_8737 N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, AuxNs251 A i (fun w => U (z w) j) p x) → ∀ j, AuxNs251 A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def auxDef_628 : Prop := ∀ s N ρ (e : Fin ρ → aux_sym_8737 s → ℂ) (z : aux_sym_8737 s → aux_sym_8737 N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : AuxNs133 s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    aux_decl_357 (aux_sym_8325 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def auxDef_4329 : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), AuxNs2654 η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ aux_sym_3093 η, eval y h ≠ 0 → ∃ β, aux_sym_4509 η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ aux_sym_3093 η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ mvpolyIdealComplexDef_8 aux_sym_4014 η
def mvpolyIdealComplexDef_39 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def auxDef_4243 : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def ringHomComplexEvalDef_2 : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_4014, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ mvpolyIdealComplexDef_8 aux_sym_4014 η
def aux_sym_9257 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_4014, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def numberFieldPrimeComplexDef : Prop := ∀ (k : aux_sym_2832.aux_sym_7288.AuxStruct297) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  aux_sym_9078.aux_sym_6091.AuxNs3849 O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def mvpolyPolyIdealDef_3 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def auxDef_2625 : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η → b ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ aux_sym_3093 η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def complexDef_655 : Prop := ∀ (S : AuxNs2700) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.aux_sym_7426 (ξ (I a)) ∈ S.AuxStruct4) → AuxNs6773 aux_sym_4014 S.𝒰 (fun m j => (ξ j m : ℂ)) η → AuxNs2654 η I → (∃ c, η (J c) = 1) → mvpolyDetComplexDef_2 η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), complexDef_631 (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def auxDef_5203 : Prop := aux_sym_2832.aux_sym_7288.intermediateFieldDerivationMatrixDef_3 → aux_sym_2832.aux_sym_7288.aux_sym_4540 → aux_sym_2832.aux_sym_7288.auxDef_6 → aux_sym_9078.F.aux_sym_918 → auxDef_4329 → mvpolyIdealComplexDef_39 → mvpolyPolyIdealDef_3 → auxDef_2625 → complexDef_655
def complexAnalyticEventuallyDef_18 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end aux_sym_6671.Z
