import Proofs.Matrix.MatrixDetFinrank28
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly152
import Proofs.NumberField.NumberFieldMatrixFinrank10

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter
open aux_sym_9078 (aux_sym_3628 AuxNs1460 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_6188)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221 auxDef_12950)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def complexDef_542 {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) (k : AuxStruct297) (ξ : Fin (C.r 3) × Fin (C.r 3) → k) : Prop :=
  C.AuxStruct101 k y ∧ ∀ i, (ξ i : ℂ) = aux_sym_638 (C.θ 3 y) i
def numberFieldDef_88 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AuxStruct297) [NumberField k] ξ, complexDef_542 (S.C D) y k ξ →
  (S.C D).AuxStruct101 k y' → H.aux_sym_270 D y (A ^ c) ∨ aux_sym_7418 k (fun O => H.aux_sym_9380 (S.C D) y O ∨
    (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y')) O ∧ y' ∉ aux_sym_1032 (D.aux_sym_5807 3) {y})) (ht ξ / A + A ^ c)
def numberFieldFinrankDef_115 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℝ, ∀ y (k : AuxStruct297) [NumberField k] ξ (t : ℝ), complexDef_542 (S.C D) y k ξ →
  aux_sym_7418 k (H.aux_sym_9380 (S.C D) y) t → ht ξ ≤ c * (finrankLogDef_3 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def intermediateFieldNumberFieldFinrankDef_61 : Prop := ∃ c : ℝ, ∀ (K k : AuxStruct297) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = aux_sym_2832.aux_sym_7288.aux_sym_8668 K ξ \ {ξ} →
  (∀ aux_sym_444 ∈ T, ∀ (k' : AuxStruct297) [NumberField k'], k ≤ k' → (∀ i, aux_sym_444 i ∈ k') → aux_sym_7418 k' (complexDef_221 ξ aux_sym_444) (lam aux_sym_444)) →
    finrankLogDef_3 k ≤ finrankLogDef_3 K + c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ aux_sym_444 ∈ T, lam aux_sym_444
def aux_sym_2733 (D : AuxStruct54) (X : ℝ) (y y' : aux_sym_3583 D.n ℝ) : Prop :=
  ∃ (U : aux_sym_5898 D.n) (N : ℕ), D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ D.AuxNs313 U N ∧ (N : ℝ) ≤ X ∧ y' ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)
def numberFieldFinrankDef_58 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k],
  (S.C D).AuxStruct101 k₀ y → k₀ ≤ k → (S.C D).AuxStruct101 k y' → aux_sym_2733 D (A ^ c) y y' ∨
    aux_sym_7418 k (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y'))) (finrankLogDef_3 k₀ / A + (A + Module.finrank ℚ k) ^ c)
def auxDef_13664 : Prop := auxDef_12687 → auxDef_1901 → finrankDef_51 → aux_sym_2902.aux_sym_67 → aux_sym_2902.K → aux_sym_2902.normDef_19 → aux_sym_2902.AuxNs475 → aux_sym_2902.aux_sym_1183 → aux_sym_2902.aux_sym_6445 → aux_sym_2902.aux_sym_3388 → aux_sym_2902.AuxNs81 → aux_sym_2902.aux_sym_5618 → aux_sym_2902.auxDef_10222 →
  intermediateFieldNumberFieldFinrankDef_61 → ∀ S, numberFieldDef_88 S → numberFieldFinrankDef_115 S → numberFieldFinrankDef_58 S

structure AuxNs6218 (g : ℕ) where
  (D aux_sym_9779 E : AuxStruct54)
  ρ : aux_sym_3583 aux_sym_9779.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ
  π : aux_sym_3628 g → aux_sym_3583 aux_sym_9779.n ℝ
  e : Fin aux_sym_9779.n ⊕ Fin D.n ≃ Fin E.n
  aux_sym_10830 : aux_sym_2902.linearMapSumDef_7 aux_sym_9779 ρ π
  aux_sym_10405 : aux_sym_2902.auxDef_688 e
namespace AuxNs6218
variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} (B : AuxNs6218 g)
abbrev P (r : ℕ) := aux_sym_3628 (g + r) × aux_sym_3583 B.D.n ℝ
def X (r : ℕ) : Set (B.P r) := aux_sym_2832.aux_sym_10858 g r ×ˢ B.D.X
def aux_decl_311 (x : B.P r) : aux_sym_3583 B.E.n ℝ := aux_sym_2902.aux_sym_297 B.e (B.π (aux_sym_2832.aux_sym_358 x.1)) x.2
abbrev L (r : ℕ) := aux_sym_9078.Lie (g + r) × aux_sym_5898 B.E.n
variable {B}
def aux_sym_179 (l : B.L r) (x : B.P r) : Set (B.P r) := {z | z.1 ∈ aux_sym_2832.aux_sym_179 l.1 x.1 ∧ B.aux_decl_311 z ∈ B.E.aux_sym_179 l.2 (B.aux_decl_311 x)}
def aux_sym_5787 (l : B.L r) (x : B.P r) : Prop := aux_sym_2832.aux_sym_5787 l.1 x.1 ∧ B.E.aux_sym_5787 l.2 (B.aux_decl_311 x)
def aux_sym_7570 (l : B.L r) (x : B.P r) : Prop := aux_sym_2832.aux_sym_7570 l.1 x.1 ∧ B.E.aux_sym_7570 l.2 (B.aux_decl_311 x)
def aux_sym_1601 (l : B.L r) (N : ℕ) : Prop := aux_sym_2832.aux_sym_1601 l.1 N ∧ ∃ N' ≤ N, B.E.AuxNs313 l.2 N'
def aux_sym_5355 (l : B.L r) (x : B.P r) : ℕ := aux_sym_2832.aux_sym_5355 (l.1 ⊓ LieSubalgebra.lieSpan ℚ _ {A | aux_sym_2832.auxDef_2505 A ∧ aux_sym_2832.aux_sym_8626 A = 0}) x.1 +
  B.E.aux_sym_5355 (l.2 ⊓ Submodule.span ℚ {a | ∃ A ∈ l.1, aux_sym_2832.aux_sym_8626 A = B.ρ fun i => a (B.e (.inl i))}) (B.aux_decl_311 x)
def aux_sym_2974 (𝔲 : aux_sym_2832.Sub r) (x : B.P r) : B.L r := (aux_sym_2832.aux_sym_2974 𝔲 x.1, B.E.aux_decl_364 (B.aux_decl_311 x))
def aux_sym_1032 (M : ℕ) (W : Set (B.P r)) : Set (B.P r) :=
  {z | ∃ γ ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ ∈ B.D.aux_sym_5807 M, ∃ x ∈ W, z = (aux_sym_9078.aux_sym_47 γ.1 x.1, aux_sym_47 δ x.2)}
def aux_sym_2838 {κ κ' : Type} (θ : aux_sym_3628 (g + r) → κ → ℂ) (θ' : aux_sym_3583 B.D.n ℝ → κ' → ℂ) (x : B.P r) (i : κ × κ') : ℂ := θ x.1 i.1 * θ' x.2 i.2
def aux_sym_1043 (M : ℕ) (𝔲 : aux_sym_2832.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, aux_sym_7570 l x ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 ∧ S = aux_sym_1032 M (aux_sym_179 l x)
def aux_sym_10315 (M : ℕ) (𝔲 : aux_sym_2832.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, aux_sym_5787 l x ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 ∧ S = aux_sym_1032 M (aux_sym_179 l x)
def aux_sym_251 (M : ℕ) (𝔲 : aux_sym_2832.Sub r) (x : B.P r) : Set (B.P r) := aux_sym_1032 M (aux_sym_179 (aux_sym_2974 𝔲 x) x)
def AuxStruct232 (M : ℕ) (S : Set (B.P r)) (N : ℕ) : Prop := ∃ l x, aux_sym_7570 l x ∧ aux_sym_1601 l N ∧ S = aux_sym_1032 M (aux_sym_179 l x)
def AuxNs4853 (x : ℂ → B.P r) : Prop := aux_sym_2832.complexDistDef_15 (fun t => (x t).1) ∧ aux_sym_9078.aux_sym_8435 (fun t => B.D.co B.D.y₀ (x t).2) ∧
  (∀ t ∈ Metric.ball (0 : ℂ) 1, (x t).2 ∈ B.D.X) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, x t ≠ x 0
end AuxNs6218
open AuxNs6218
def complexDef_190 (Q : ∀ (g r _M : ℕ) (_ : aux_sym_2832.Sub r) (B : AuxNs6218 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  aux_sym_2832.aux_sym_9184 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (aux_sym_2838 𝒟.θ θ)
def complexDef_642 (S : aux_sym_10109) (Q : ∀ (g r _M : ℕ) (_ : aux_sym_2832.Sub r) (B : AuxNs6218 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  aux_sym_2832.aux_sym_9184 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : AuxNs6218 g, Q g r M 𝔲 B _ (aux_sym_2838 𝒟.θ ((S.C B.D).θ M))
def auxDef_4306 : Prop := complexDef_190 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, aux_sym_9078.F.AuxNs400 (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (θ x) (θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_sym_2832.aux_decl_215 _ 𝔲, ⊥) x)
def auxDef_11638 : Prop := complexDef_190 fun g r M 𝔲 B _ _ θ => ∀ l x, aux_sym_5787 l x → aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 →
  aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 M (aux_sym_179 l x)) ∧
    aux_sym_9078.F.dim (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 M (aux_sym_179 l x)) + Module.finrank ℚ 𝔲 = aux_sym_5355 l x
def complexDistDef_27 : Prop := ∀ g, AuxNs1460 fun M => 3 ∣ M → ∀ r (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, AuxNs4853 x → (∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_2838 (aux_sym_2832.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, aux_sym_5787 l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) ∧ ∀ a b,
    mvpolyComplexDistDef_12 a (fun t => Sum.elim (aux_sym_6188 (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    mvpolyComplexDistDef_12 b (fun t => aux_sym_9078.F.aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (x t)) → aux_sym_5355 l (x 0) + 1 ≤ a + b
def auxDef_2317 : Prop := complexDef_190 fun g r M 𝔲 B _ _ θ => ∀ V, aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_10315 M 𝔲) V W → ∃ l ∈ 𝒰, ∃ x, aux_sym_5787 l x ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 ∧
    IsLeast {Z | aux_sym_10315 M 𝔲 Z ∧ W ⊆ Z} (aux_sym_1032 M (aux_sym_179 l x))
def finsetCardDef_58 : Prop := complexDef_190 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ aux_sym_9078.F.dim (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_251 M 𝔲 p) = k ∧ aux_sym_2832.aux_sym_7288.auxDef_11161 𝔲 N s.1 p.1 ∧ aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s)) →
    (∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V p
def auxDef_1095 : Prop := complexDef_190 fun _ r M 𝔲 B _ _ θ => aux_sym_9078.F.AuxNs139 (B.X r) θ (aux_sym_251 M 𝔲) (AuxStruct232 M)
def schemeDef_63 (S : aux_sym_10109) : Prop := complexDef_642 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ aux_sym_9078.F.Spec (B.X r) θ (aux_sym_1043 M 𝔲) (aux_sym_251 M 𝔲) (AuxStruct232 M) ζ
def ringHomSubfieldComplexDef_4 (S : aux_sym_10109) : Prop := complexDef_642 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_9078.F.mvpolyComplexCoeffDef_14 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, aux_sym_9078.F.AuxNs823 K d (θ p) →
    ¬ aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V p → AuxStruct232 M (aux_sym_251 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      aux_sym_9078.F.AuxNs39 (B.X r) θ σ p p' ∧ (auxDef_12950 𝔲 c p'.1 ∨ H.aux_sym_270 B.D p'.2 c)
def auxDef_3173 (S : aux_sym_10109) : Prop := complexDef_642 S fun _ r M 𝔲 B _ _ θ => aux_sym_9078.F.auxDef_7149 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1043 M 𝔲)
def auxDef_6761 : Prop := auxDef_4306 → auxDef_11638 → auxDef_2317 → auxDef_1095 → ∀ S, schemeDef_63 S → ringHomSubfieldComplexDef_4 S → auxDef_3173 S
def auxDef_4615 : Prop := auxDef_4306 → auxDef_11638 → (∃ S, auxDef_3173 S) → auxDef_11364
def auxDef_3637 : Prop := (∃ S, auxDef_37 S) → auxDef_11364
end AuxNs1671
