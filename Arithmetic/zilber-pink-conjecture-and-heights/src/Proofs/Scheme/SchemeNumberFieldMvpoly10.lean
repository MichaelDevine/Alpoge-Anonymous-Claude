import Proofs.Matrix.MatrixComplex25
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter
open aux_sym_9078 (aux_sym_3628 AuxNs1460 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_6188)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221 auxDef_12950)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs6218
def _root_.AuxNs5269.complexDef_190 (aux_sym_6518 : ℕ) (Q : ∀ (g r _M : ℕ) (_ : aux_sym_2832.Sub r) (B : AuxNs6218 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  AuxNs893.auxDef_7922 aux_sym_6518 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (aux_sym_2838 𝒟.θ θ)
def _root_.AuxNs5269.complexDef_642 (aux_sym_6518 : ℕ) (S : aux_sym_10109) (Q : ∀ (g r _M : ℕ) (_ : aux_sym_2832.Sub r) (B : AuxNs6218 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  AuxNs893.auxDef_7922 aux_sym_6518 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : AuxNs6218 g, Q g r M 𝔲 B _ (aux_sym_2838 𝒟.θ ((S.C B.D).θ M))
def _root_.AuxNs5269.auxDef_4306 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, aux_sym_9078.F.AuxNs400 (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (θ x) (θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_sym_2832.aux_decl_215 _ 𝔲, ⊥) x)
def _root_.AuxNs5269.auxDef_11638 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun g r M 𝔲 B _ _ θ => ∀ l x, aux_sym_5787 l x → aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 →
  aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 M (aux_sym_179 l x)) ∧
    aux_sym_9078.F.dim (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_1032 M (aux_sym_179 l x)) + Module.finrank ℚ 𝔲 = aux_sym_5355 l x
def _root_.AuxNs5269.complexDistDef_27 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => 3 ∣ M → ∀ r (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, AuxNs4853 x → (∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_2838 (aux_sym_2832.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, aux_sym_5787 l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) ∧ ∀ a b,
    mvpolyComplexDistDef_12 a (fun t => Sum.elim (aux_sym_6188 (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    mvpolyComplexDistDef_12 b (fun t => aux_sym_9078.F.aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (x t)) → aux_sym_5355 l (x 0) + 1 ≤ a + b
def _root_.AuxNs5269.finsetCardDef_58 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ aux_sym_9078.F.dim (B.X r) (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_251 M 𝔲 p) = k ∧ aux_sym_2832.aux_sym_7288.auxDef_11161 𝔲 N s.1 p.1 ∧ aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s)) →
    (∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V p
def _root_.AuxNs5269.auxDef_1095 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun _ r M 𝔲 B _ _ θ => aux_sym_9078.F.AuxNs139 (B.X r) θ (aux_sym_251 M 𝔲) (AuxStruct232 M)
def _root_.AuxNs5269.schemeDef_63 (aux_sym_6518 : ℕ) (S : aux_sym_10109) : Prop := AuxNs5269.complexDef_642 aux_sym_6518 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ aux_sym_9078.F.Spec (B.X r) θ (aux_sym_1043 M 𝔲) (aux_sym_251 M 𝔲) (AuxStruct232 M) ζ
def _root_.AuxNs5269.ringHomSubfieldComplexDef_4 (aux_sym_6518 : ℕ) (S : aux_sym_10109) : Prop := AuxNs5269.complexDef_642 aux_sym_6518 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_9078.F.mvpolyComplexCoeffDef_14 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, aux_sym_9078.F.AuxNs823 K d (θ p) →
    ¬ aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V p → AuxStruct232 M (aux_sym_251 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      aux_sym_9078.F.AuxNs39 (B.X r) θ σ p p' ∧ (auxDef_12950 𝔲 c p'.1 ∨ H.aux_sym_270 B.D p'.2 c)
end AuxNs1671
end
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter Topology Metric MvPolynomial AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_6188)
open aux_sym_9078.F (aux_sym_4243 mvpolyComplexCoeffDef_14 aux_sym_4014)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.AuxNs5269.auxDef_7684 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun _ r _ _ B _ _ θ => ∀ W, aux_sym_2902.aux_sym_995 B.E 3 W → aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) {x ∈ B.X r | B.aux_decl_311 x ∈ W}
def _root_.AuxNs5269.ringHomComplexDef_7 (aux_sym_6518 : ℕ) (S : aux_sym_10109) : Prop := AuxNs5269.complexDef_642 aux_sym_6518 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', aux_sym_9078.F.AuxNs39 (B.X r) θ σ x x') ∧ ∀ x', aux_sym_9078.F.AuxNs39 (B.X r) θ σ x x' → ∃ u, (S.C B.E).AuxNs1714 σ (B.aux_decl_311 x) (B.aux_decl_311 x') u
def _root_.AuxNs5269.complexDistDef_17 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun g r M 𝔲 B _ _ θ => ∀ V (Z : aux_sym_2832.aux_sym_4509 g r M 𝔲) (x : ℂ → B.P r), aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) V → AuxNs4853 x →
  (x 0).1 ∈ Z.AuxStruct4 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, aux_sym_5787 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 (x 0)) (x 0)) fun t => aux_decl_368 (x t)) →
    aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V (x 0)
def _root_.AuxNs5269.auxDef_13669 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun _ r M 𝔲 B _ _ θ => ∀ V, aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) V → ∀ p ∈ V,
  ¬ aux_sym_9078.F.AuxNs156 (B.X r) θ (aux_sym_251 M 𝔲) V p → aux_sym_2832.aux_sym_7288.complexDistDef_24 𝔲 {T | (T, p.2) ∈ V} p.1
def _root_.AuxNs5269.complexDef_191 (aux_sym_6518 : ℕ) (Q : ∀ (g r M : ℕ) (𝔲 : aux_sym_2832.Sub r) (_ : aux_sym_2832.AuxNs462 g r M 𝔲) (B : AuxNs6218 g) (κ : Type) [Fintype κ], (aux_sym_3583 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  AuxNs893.auxDef_7922 aux_sym_6518 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def _root_.AuxNs5269.finrankSubfieldComplexDef (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_191 aux_sym_6518 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, aux_sym_9078.F.aux_sym_223 (B.X r) (mvpolyComplexCoeffDef_14 (aux_sym_2838 𝒟.θ θ) K) W ↔
      aux_sym_9078.F.aux_sym_223 (B.X r) (mvpolyComplexCoeffDef_14 (aux_sym_2838 (aux_sym_2832.co M) θ) K) W ∧ ∀ x ∈ W, aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, aux_sym_2832.aux_sym_332 K (aux_sym_2838 𝒟.θ θ x) ≤ aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ x) ∧
      aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ x) ≤ aux_sym_2832.aux_sym_332 K (aux_sym_2838 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ⊆ aux_sym_9078.F.aux_decl_367 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) K x →
        aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ x) = aux_sym_2832.aux_sym_332 K (aux_sym_2838 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, aux_sym_2832.AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, aux_sym_9078.F.AuxNs504 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = aux_sym_192 γ δ x
def _root_.AuxNs5269.auxDef_9456 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => ∀ r (𝔩 : aux_sym_9078.Lie (g + r)) T, aux_sym_2832.aux_sym_5787 𝔩 T →
  aux_sym_9078.F.aux_sym_223 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_4243 (aux_sym_2832.co M)) (aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔩 T))
def _root_.AuxNs5269.subfieldComplexDef_13 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_191 aux_sym_6518 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, aux_sym_5787 l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ aux_sym_179 l x, aux_sym_2832.aux_sym_332 K (aux_sym_2838 (aux_sym_2832.co M) θ z) ≤ aux_sym_5355 l x
def _root_.AuxNs5269.aux_decl_490 (aux_sym_6518 : ℕ) : Prop := auxDef_6380 → finrankDef_40 → convexMvpolyDetDef → AuxNs5269.finrankSubfieldComplexDef aux_sym_6518 → compactDef_2 → AuxNs5269.subfieldComplexDef_13 aux_sym_6518 → AuxNs5269.auxDef_11638 aux_sym_6518
def _root_.AuxNs5269.auxDef_14132 (aux_sym_6518 : ℕ) : Prop := finrankDef_51 → auxDef_6380 → auxDef_3978 → finrankDef_40 → convexMvpolyDetDef → complexEventuallyNhdsDef_6 → auxDef_13348 → AuxNs5269.auxDef_4306 aux_sym_6518 → AuxNs5269.finrankSubfieldComplexDef aux_sym_6518 → AuxNs5269.auxDef_11638 aux_sym_6518 → auxDef_12661 → auxDef_11857 → ∀ S, AuxNs5269.ringHomComplexDef_7 aux_sym_6518 S → AuxNs5269.schemeDef_63 aux_sym_6518 S
def _root_.AuxNs5269.subfieldComplexDef_15 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => 3 ∣ M → ∀ r 𝔲 h_step_2034 (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲) (h_step_43268 : aux_sym_2832.AuxNs462 g r M h_step_2034) (B B' : AuxNs6218 g) (E₂ : AuxStruct54) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) (θ' : aux_sym_3583 B'.D.n ℝ → κ' → ℂ) 𝒯 h_step_53088 (K : Subfield ℂ),
  aux_sym_2902.auxDef_688 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' h_step_53088 → aux_sym_4014 ≤ K → (∀ y, B.D.aux_sym_3590 y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.aux_sym_3590 y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, aux_sym_2832.aux_sym_7570 𝔥 Y → ∃ T T', Y = aux_sym_2832.aux_sym_2836 T T' ∧
    ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T, ∀ Z' ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g h_step_2034) T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 Z Z')) →
  aux_sym_9078.F.aux_sym_223 (B.X r ×ˢ B'.X r) (mvpolyComplexCoeffDef_14 (fun x (i : _ × _) => aux_sym_2838 𝒟.θ θ x.1 i.1 * aux_sym_2838 h_step_43268.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ aux_sym_1032 M {p.1}, ∃ z' ∈ aux_sym_1032 M {p.2}, AuxNs21 B B' e₂ 𝔥 G z z'}
def _root_.AuxNs5269.auxDef_8844 (aux_sym_6518 : ℕ) : Prop := auxDef_7238 → auxDef_6380 → auxDef_3978 → finrankDef_40 → complexEventuallyNhdsDef_6 → AuxNs5269.auxDef_4306 aux_sym_6518 → AuxNs5269.finrankSubfieldComplexDef aux_sym_6518 → AuxNs5269.auxDef_11638 aux_sym_6518 → aux_sym_7009 → AuxNs5269.complexDistDef_17 aux_sym_6518 → mvpolyComplexDistDef_6 → AuxNs5269.finsetCardDef_58 aux_sym_6518 ∧ AuxNs5269.auxDef_1095 aux_sym_6518
def _root_.AuxNs5269.auxDef_8161 (aux_sym_6518 : ℕ) (Q : ∀ (S : aux_sym_10109) (g M : ℕ), (∀ a : aux_sym_6119 g M, aux_sym_4940 S a) → aux_sym_6119 g M → Prop) : Prop :=
  ∀ (S : aux_sym_10109) g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => 3 ∣ M → ∀ f a, Q S g M f a
def _root_.AuxNs5269.finrankDef_24 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.auxDef_8161 aux_sym_6518 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, aux_sym_5787 l x₀ → aux_sym_2832.aux_decl_215 g a.𝔲 ≤ l.1 →
  ∃ 𝔮 h_step_15204 aux_sym_2540 aux_sym_993 t, ∃ (E' : AuxStruct54), ∃ e', ∃ h : aux_sym_2902.auxDef_688 (E := E') e', aux_sym_2832.AuxNs386 𝔮 l.1 h_step_15204 aux_sym_2540 ∧
    (∀ x, aux_sym_5787 l x → aux_sym_2832.aux_sym_7570 𝔮 x.1 ∧ aux_sym_5355 l x = aux_sym_5355 l x₀ ∧ ∃ x', aux_sym_9112 l h_step_15204 t x x') ∧
    ∃ R : (f a).aux_sym_251.AuxNs297 (f ⟨a.r, aux_sym_2540, aux_sym_993, a.B.up h⟩).aux_sym_251, R.lam + Module.finrank ℚ a.𝔲 = aux_sym_5355 l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ aux_sym_1032 M {p}, ∃ x' ∈ aux_sym_1032 (B := a.B.up h) M {p'}, aux_sym_9112 l h_step_15204 t x x'
def _root_.AuxNs5269.iUnionDef_5 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.complexDef_190 aux_sym_6518 fun _ r M 𝔲 B _ _ θ => aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 θ) (aux_sym_10315 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
end AuxNs1671
end
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter Topology Metric MvPolynomial AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_6975)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym matrixSubmoduleComplexDef_5)
open aux_sym_9078.F (aux_sym_4243 aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 AuxNs2909 AuxNs4271 MatrixComplexStruct MvpolySubgroupComplexStruct6 aux_sym_953 auxDef_13176)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.AuxNs5269.numberFieldMvpolyFinrankDef_86 (aux_sym_6518 : ℕ) : Prop := AuxNs893.auxDef_7922 aux_sym_6518 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : AuxStruct297) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ aux_sym_2832.aux_sym_10858 g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    aux_sym_2832.aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (𝒟.θ T) i ∈ k) → aux_sym_2832.aux_sym_7288.aux_sym_7939 M T k₁ y → aux_sym_2832.aux_sym_7288.AuxStruct196 M 𝔲 T → aux_sym_2832.aux_sym_7288.complexDistDef_24 𝔲 V T →
    aux_sym_7418 k (aux_sym_2832.aux_sym_7288.AuxNs104 M 𝔲 T) t → ht y ≤ C * (finrankLogDef_3 k + t + Module.finrank ℚ k + ht a)
end AuxNs1671
end
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter Topology AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.AuxNs5269.auxDef_13530 (aux_sym_6518 : ℕ) (Q : ∀ (n : ℕ) (D : aux_sym_2482 n) (_ : aux_sym_3583 n ℂ) (κ : Type) [Fintype κ], (aux_sym_3583 n ℂ → κ → ℂ) → Subgroup (aux_sym_5527 n) → Prop) : Prop :=
  AuxNs5269.complexDef_190 aux_sym_6518 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : AuxNs79 D μ₀ r B 𝔲) Γ, μ₀ ∈ aux_sym_8060 D → e.subgroupDef_3 M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def _root_.AuxNs5269.auxDef_8021 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.auxDef_13530 aux_sym_6518 fun _ D μ₀ _ _ Θ _ => ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4243 Θ) W → aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4913 D μ₀) W
def _root_.AuxNs5269.auxDef_11117 (aux_sym_6518 : ℕ) : Prop := AuxNs5269.auxDef_13530 aux_sym_6518 fun _ D μ₀ _ _ Θ Γ => ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) W → aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4243 Θ) W
end AuxNs1671
end
namespace AuxNs5269
def auxDef_3423 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs893.AuxNs873 aux_sym_6518 g fun M => ∀ r, aux_sym_2832.aux_sym_7288.numberFieldComplexDef_9 g r M fun _ _ _ => True
structure aux_sym_1288 (aux_sym_6518 : ℕ) : Prop where
  (good : aux_sym_2832.auxDef_13305 aux_sym_6518) (aux_sym_3079 : aux_sym_2832.auxDef_9830 aux_sym_6518) (pair : aux_sym_2832.mvpolyComplexFinsetDef_23 aux_sym_6518) (as : aux_sym_2832.complexDistDef_5 aux_sym_6518)
end AuxNs5269
