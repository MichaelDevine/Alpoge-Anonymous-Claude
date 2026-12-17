import Proofs.Measure.MeasurableMeasureIntegrable29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

set_option autoImplicit false
noncomputable section
namespace AuxNs891.MeasurableMeasureNs61
open MvPolynomial MeasureTheory Filter Topology AuxNs5946 aux_sym_10601.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def aux_sym_5085 (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def aux_sym_4529 (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def AuxNs283 (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def aux_sym_5701 (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ aux_sym_5085 T
def auxDef_5201 (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def aux_sym_6071 (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def mvpolyIdealRingHomDef_40 : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def auxDef_9806 : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → aux_sym_5701 C ((· ∘ π) '' aux_sym_4529 q w)
def measurableMeasureIntegralDef_3 : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def aux_sym_8605 : Prop := ∀ (A : AuxStruct122) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def aux_sym_7776 : Prop := ∃ (A : AuxStruct122) (j : aux_sym_7787 →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → aux_sym_7787), x ≠ 0 → aux_decl_136 x = A.h (j ∘ x)
structure AuxNs6638 where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → aux_sym_7787
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure aux_sym_6424 extends AuxNs6638 where
  aux_sym_1139 : ∀ y : ℕ → aux_sym_7787, (∃ B, ∀ᶠ i in U, aux_decl_136 ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure AuxNs6770 extends aux_sym_6424 where
  A : AuxStruct122
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => aux_decl_136 (r i ∘ x)) U (𝓝 (A.h x))
def AuxNs6638.aux_sym_326 (L : AuxNs6638) (i : ℕ) {ι : Type} (P : aux_sym_360 ι) : MvPolynomial ι aux_sym_7787 := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def auxDef_9620 : Prop := Nonempty aux_sym_6424
def auxDef_4071 : Prop := Nonempty AuxNs6770
def auxDef_3170 : Prop := aux_sym_7776 → integrableIntegralMatrixDef → measurableMeasureComplexDef_2 → measurableMeasureIntegralDef_3 → auxDef_9620 → auxDef_4071
def auxDef_13503 : Prop := ∀ L : AuxNs6638, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : aux_sym_360 ι), (∀ i, (∀ m, (L.aux_sym_326 i P).coeff m = L.r i (P.coeff m)) ∧ (L.aux_sym_326 i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.aux_sym_326 i P).IsHomogeneous e) ∧ (∀ a, L.aux_sym_326 i (C a : aux_sym_360 ι) = C (L.r i a)) ∧ ∀ j, L.aux_sym_326 i (X j : aux_sym_360 ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.aux_sym_326 i (P + Q) = L.aux_sym_326 i P + L.aux_sym_326 i Q ∧ L.aux_sym_326 i (P - Q) = L.aux_sym_326 i P - L.aux_sym_326 i Q ∧ L.aux_sym_326 i (P * Q) = L.aux_sym_326 i P * L.aux_sym_326 i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.aux_sym_326 i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → aux_sym_360 κ), ∀ᶠ i in L.U, L.aux_sym_326 i (bind₁ s P) = bind₁ (L.aux_sym_326 i ∘ s) (L.aux_sym_326 i P)
def auxDef_388 : Prop := ∀ (L : AuxNs6638) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) aux_sym_7787, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) aux_sym_7787)
def auxDef_13247 : Prop := ∀ (L : AuxNs6638) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → aux_sym_360 ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → aux_sym_360 (κ c)) (v : ∀ c, aux_sym_360 (κ c)), aux_sym_4529 P w ⊆ ⋃ c, (· ∘ π c) '' aux_sym_4529 (Q c) (v c) →
    ∀ᶠ i in L.U, aux_sym_4529 (L.aux_sym_326 i ∘ P) (L.aux_sym_326 i w) ⊆ ⋃ c, (· ∘ π c) '' aux_sym_4529 (L.aux_sym_326 i ∘ Q c) (L.aux_sym_326 i (v c))
def auxDef_3369 : Prop := ∀ (L : AuxNs6638) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → aux_sym_360 ι) w (Q : β → aux_sym_360 κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ aux_sym_4529 P w, x ∘ a ∈ aux_sym_5085 ((· ∘ a') '' {z ∈ aux_sym_4529 Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ P) (L.aux_sym_326 i w), x ∘ a ∈ aux_sym_5085 ((· ∘ a') '' {z ∈ aux_sym_4529 (L.aux_sym_326 i ∘ Q) (L.aux_sym_326 i v) | z ∘ b' = x ∘ b})
def auxDef_9964 : Prop := ∀ (L : AuxNs6638) (ι α : Type) [Fintype ι] [Finite α] (q : α → aux_sym_360 ι) w, auxDef_5201 (aux_sym_4529 q w) → ∀ᶠ i in L.U, auxDef_5201 (aux_sym_4529 (L.aux_sym_326 i ∘ q) (L.aux_sym_326 i w))
def auxDef_10271 : Prop := ∀ (L : AuxNs6638) (ι α : Type) [Fintype ι] [Finite α] (q : α → aux_sym_360 ι) w, ∀ᶠ i in L.U, dim (aux_sym_4529 (L.aux_sym_326 i ∘ q) (L.aux_sym_326 i w)) = dim (aux_sym_4529 q w)
def auxDef_12405 : Prop := ∀ (L : AuxNs6638) (ι α : Type) [Fintype ι] [Finite α] (q : α → aux_sym_360 ι) w (T : Set (ι → ℂ)) D, aux_sym_4529 q w ⊆ aux_sym_5085 T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι aux_sym_7787, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) (L.aux_sym_326 i w), eval x A = 0
def aux_sym_2880 : Prop := ∀ (L : aux_sym_6424) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → aux_sym_360 ι) (s : κ → aux_sym_360 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → aux_sym_7787, x ≠ 0 → (AuxNs283 (L.aux_sym_326 i ∘ s) x ≠ 0 → aux_decl_136 (AuxNs283 (L.aux_sym_326 i ∘ s) x) ≤ e * aux_decl_136 x + c) ∧ (aux_sym_6071 q → (∀ y ∈ aux_sym_4529 q 1, AuxNs283 s y = 0 → y = 0) → x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) 1 →
    AuxNs283 (L.aux_sym_326 i ∘ s) x ≠ 0 ∧ e * aux_decl_136 x ≤ aux_decl_136 (AuxNs283 (L.aux_sym_326 i ∘ s) x) + c)
def aux_decl_70 {κ : Type} [Finite κ] (F : κ → MvPolynomial κ aux_sym_7787) (d : ℕ) (x : κ → aux_sym_7787) : ℝ := limUnder atTop fun l : ℕ => aux_decl_136 ((AuxNs283 F)^[l] x) / (d : ℝ) ^ l
def auxDef_3802 : Prop := ∀ (L : aux_sym_6424) (κ α : Type) [Fintype κ] [Finite α] d (q : α → aux_sym_360 κ) (F : κ → aux_sym_360 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → aux_sym_6071 q →
  (∀ y ∈ aux_sym_4529 q 1, AuxNs283 F y ∈ aux_sym_4529 q 1 ∧ (AuxNs283 F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.aux_sym_326 i ∘ F; ∀ x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) 1, x ≠ 0 → AuxNs283 G x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) 1 ∧ AuxNs283 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => aux_decl_136 ((AuxNs283 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (aux_decl_70 G d x)) ∧ |aux_decl_136 x - aux_decl_70 G d x| ≤ c ∧ 0 ≤ aux_decl_70 G d x ∧ aux_decl_70 G d (AuxNs283 G x) = d * aux_decl_70 G d x ∧
      ∀ t : aux_sym_7787, t ≠ 0 → aux_decl_70 G d (t • x) = aux_decl_70 G d x
def auxDef_7494 : Prop := ∀ (L : AuxNs6638) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → aux_sym_360 ι) (s : κ → aux_sym_360 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → aux_sym_7787, x ≠ 0 → (AuxNs283 (L.aux_sym_326 i ∘ s) x ≠ 0 → aux_decl_136 (AuxNs283 (L.aux_sym_326 i ∘ s) x) ≤ e * aux_decl_136 x + c) ∧ (aux_sym_6071 q → (∀ y ∈ aux_sym_4529 q 1, AuxNs283 s y = 0 → y = 0) → x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) 1 →
    AuxNs283 (L.aux_sym_326 i ∘ s) x ≠ 0 ∧ e * aux_decl_136 x ≤ aux_decl_136 (AuxNs283 (L.aux_sym_326 i ∘ s) x) + c)
def tendstoEventuallyNhdsDef_2 : Prop := ∀ (L : AuxNs6638) (κ α : Type) [Fintype κ] [Finite α] d (q : α → aux_sym_360 κ) (F : κ → aux_sym_360 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → aux_sym_6071 q →
  (∀ y ∈ aux_sym_4529 q 1, AuxNs283 F y ∈ aux_sym_4529 q 1 ∧ (AuxNs283 F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.aux_sym_326 i ∘ F; ∀ x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) 1, x ≠ 0 → AuxNs283 G x ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) 1 ∧ AuxNs283 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => aux_decl_136 ((AuxNs283 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (aux_decl_70 G d x)) ∧ |aux_decl_136 x - aux_decl_70 G d x| ≤ c ∧ 0 ≤ aux_decl_70 G d x ∧ aux_decl_70 G d (AuxNs283 G x) = d * aux_decl_70 G d x ∧
      ∀ t : aux_sym_7787, t ≠ 0 → aux_decl_70 G d (t • x) = aux_decl_70 G d x
def aux_sym_10453 (A : AuxStruct122) {N d : ℕ} (f : AuxNs1847 ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), auxDef_7163 {x | ∀ᶠ l in atTop, A.h (f.aux_sym_387^[l] x) ≤ ε * d ^ l} Z
def auxDef_10148 : Prop := ∀ (L : AuxNs6638) (A : AuxStruct122) N d (f : AuxNs1847 ℂ N d) n (q : Fin n → aux_sym_360 (Fin (N + 1))), 2 ≤ d → aux_sym_6071 q → AuxNs4790 (aux_sym_4529 q 1 \ {0}) →
  aux_sym_10453 A f (aux_sym_4529 q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (aux_sym_4529 q w).Nonempty ∧ ∀ y ∈ aux_sym_4529 q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, aux_sym_4529 (L.aux_sym_326 i ∘ q) (L.aux_sym_326 i w) ⊆ aux_sym_5085 {z ∈ aux_sym_4529 (L.aux_sym_326 i ∘ q) (L.aux_sym_326 i w) | aux_decl_70 (L.aux_sym_326 i ∘ f.F) d z ≤ C * aux_decl_70 (L.aux_sym_326 i ∘ f.F) d (L.r i ∘ y) + δ}
end AuxNs891.MeasurableMeasureNs61
