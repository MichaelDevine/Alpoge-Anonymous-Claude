import Proofs.Scheme.ConvexSchemeMvpoly
import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs4
import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.Convex.ConvexDerivationMvpoly2

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter Topology Metric MvPolynomial AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 mvpolyComplexDistDef_12 aux_sym_6975)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym matrixSubmoduleComplexDef_5)
open aux_sym_9078.F (aux_sym_4243 aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 AuxNs2909 AuxNs4271 MatrixComplexStruct MvpolySubgroupComplexStruct6 aux_sym_953 auxDef_13176)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure AuxNs4042 {g : ℕ} (B : AuxNs6218 g) (r L M : ℕ) where
  c : aux_sym_298.AuxStruct68 B.D
  ε : aux_sym_2832.aux_sym_5353 g r L →* ℤˣ
  a : aux_sym_2832.aux_sym_5353 g r L × B.D.aux_sym_5807 M → (aux_sym_6959 (g + r) ⊕ Fin c.N → ℂ) → aux_sym_6959 (g + r) ⊕ Fin c.N → ℂ
  ρ : aux_sym_2832.aux_sym_5353 g r L × B.D.aux_sym_5807 M →* Matrix (aux_sym_6975 (g + r) ⊕ Fin B.D.n) (aux_sym_6975 (g + r) ⊕ Fin B.D.n) ℤ
  (aux_sym_4952 aux_sym_2464 : Matrix (aux_sym_6975 (g + r) ⊕ Fin B.D.n) (aux_sym_6975 (g + r) ⊕ Fin B.D.n) (MvPolynomial (aux_sym_6959 (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : aux_sym_6959 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ aux_sym_2832.aux_sym_5475.aux_sym_7695 g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : aux_sym_6959 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ aux_sym_2832.aux_sym_5475.aux_sym_7695 g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : aux_sym_6959 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ aux_sym_2832.aux_sym_5475.aux_sym_7695 g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : aux_sym_2464 * aux_sym_4952 = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : aux_sym_9078.AuxNs196 (g + r) ℂ) 0 0 (B.D.aux_sym_68 B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : aux_sym_9078.AuxNs196 (g + r) ℂ) 0 0 (B.D.aux_sym_68 B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.aux_sym_68 B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1.1 (v ∘ .inl)) (c.cd (aux_sym_47 γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, aux_sym_4952.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    aux_sym_2464.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : AuxNs6218 g} (G : AuxNs4042 B r L M)
abbrev AuxNs4042.aux_sym_3431 : AuxStruct92 := ⟨_, _, _, _, G.a, G.ρ, G.aux_sym_4952, G.aux_sym_2464, _, G.op, G.law, G.inv⟩
def AuxNs4042.aux_sym_283 (v : aux_sym_6959 (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def auxDef_5604 (Q : ∀ (g r L M : ℕ) (B : AuxNs6218 g), AuxNs4042 B r L M → Prop) : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def auxDef_4103 : Prop := ∀ g r L M (B : AuxNs6218 g) ε, ∃ G : AuxNs4042 B r L M, G.ε = ε
def complexOptionDef_7 : Prop := ∀ g r L M M' (B : AuxNs6218 g) c₀ (X : aux_sym_2832.aux_sym_5475.AuxStruct68 g r M' L c₀) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, aux_sym_9078.aux_sym_5475.aux_sym_1184 x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : AuxNs4042 B r L M) (U : AuxNs2909 G.aux_sym_3431 (Fin X.n ⊕ Option κ)) (v₁ : _) (C : AuxNs4271 U v₁), G.aux_sym_283 v₁ = x ∧ U.Γ = ⊤ ∧ aux_sym_298.AuxNs163 U ∧
    (∃ P, aux_sym_298.mvpolyIdealComplexDef_7 U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.aux_sym_283 v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = aux_sym_138 θ k₀ (G.aux_sym_283 v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.aux_sym_5986 (v ∘ .inl)) 0 0 Y
def auxDef_9228 : Prop := auxDef_5604 fun _ _ _ _ B G => ∃ R : H.aux_sym_7730 B.E G.aux_sym_3431, ∀ j v, R.pt j v = B.aux_decl_311 (G.aux_sym_283 v)
def auxDef_8214 : Prop := auxDef_5604 fun g _ _ _ B G => ∃ R : MatrixComplexStruct G.aux_sym_3431 ((aux_sym_6975 g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (aux_sym_2832.aux_sym_8626 γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (aux_sym_9078.aux_sym_822 (aux_sym_2832.aux_sym_358 (G.aux_sym_283 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.aux_sym_283 v).2)) 0 0 0
def mvpolySubmoduleComplexDef_6 : Prop := auxDef_5604 fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G.aux_sym_3431 d e)) Γ
  (𝔥 : Submodule ℂ (aux_sym_298.AuxNs196 G.aux_sym_3431 ℂ)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → matrixSubmoduleComplexDef_5 𝔥 → (∀ γ ∈ Γ, aux_sym_9078.aux_sym_5475.complexDef_221 𝔥 (auxDef_13176 ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : aux_sym_5898 B.E.n, (∀ p ∈ S, B.E.AuxNs458 U (B.aux_decl_311 (G.aux_sym_283 p.2.1)) ∧
    ∀ q ∈ S, B.aux_decl_311 (G.aux_sym_283 q.2.1) ∈ B.E.aux_sym_179 U (B.aux_decl_311 (G.aux_sym_283 p.2.1))) ∧
    ∀ a, aux_sym_2902.aux_sym_297 B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def auxDef_4153 : Prop := aux_sym_298.mvpolyComplexFinsetDef_11 → H.mvpolyComplexDef_25 → auxDef_9228 → auxDef_8214 → mvpolySubmoduleComplexDef_6
def auxDef_12013 : Prop := aux_sym_2832.aux_sym_5475.auxDef_7488 → aux_sym_2832.aux_sym_5475.auxDef_11421 → aux_sym_298.aux_sym_5841 → aux_sym_298.complexDef_286 → aux_sym_298.complexDef_340 → aux_sym_298.auxDef_11668 → finrankDef_40 → complexEventuallyNhdsDef_6 → auxDef_4440 → complexOptionDef_7 → mvpolySubmoduleComplexDef_6 → complexDistDef_27

def mvpolyDetComplexDef_3 : Prop := complexDef_191 fun g r M _ _ B κ _ θ => ∃ L, ∃ G : AuxNs4042 B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : aux_sym_2832.aux_sym_3063 g r M × κ) (m : ℕ) (e : aux_sym_2832.aux_sym_3063 g r M × κ → Fin m)
  (Ω : Set (aux_sym_298.complexDef_360 G.aux_sym_3431)) (φ : aux_sym_298.complexDef_360 G.aux_sym_3431 → Fin m → ℂ) (H : aux_sym_298.complexDef_360 G.aux_sym_3431 → aux_sym_298.AuxNs196 G.aux_sym_3431 ℂ) (X : aux_sym_298.aux_sym_6959 G.aux_sym_3431 → aux_sym_298.complexDef_360 G.aux_sym_3431 → aux_sym_298.complexDef_360 G.aux_sym_3431)
  (a : aux_sym_298.aux_sym_6959 G.aux_sym_3431 → Fin m → MvPolynomial (Fin m) ℂ) (C : aux_sym_298.aux_sym_6959 G.aux_sym_3431 → aux_sym_298.AuxNs196 G.aux_sym_3431 (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.aux_sym_3431.X | h (G.aux_sym_283 v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, aux_sym_2838 (aux_sym_2832.co M) θ (G.aux_sym_283 v) c₀ ≠ 0 ∧
    φ v ∘ e = aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (G.aux_sym_283 v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ aux_sym_298.aux_sym_86 v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : aux_sym_298.aux_sym_6959 G.aux_sym_3431 → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def auxDef_12761 : Prop := complexDef_191 fun _ r M _ _ B _ _ θ => ∀ V, aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_10315 M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, aux_sym_5787 l x ∧
    IsLeast {Z | aux_sym_10315 M ⊥ Z ∧ W ⊆ Z} (aux_sym_1032 M (aux_sym_179 l x))
def auxDef_8797 : Prop := G.auxDef_10212 → auxDef_6380 → finrankDef_40 → convexMvpolyDetDef → complexEventuallyNhdsDef_6 → finrankSubfieldComplexDef → auxDef_11638 → iUnionDef_5 → subfieldComplexDef_15 → complexOptionDef_7 → complexDistDef_27 → mvpolyDetComplexDef_3 → auxDef_12761
def auxDef_11621 : Prop := auxDef_6380 → finrankDef_40 → complexEventuallyNhdsDef_6 → finrankSubfieldComplexDef → auxDef_11638 → iUnionDef_5 → auxDef_12761 → auxDef_2317

def numberFieldMvpolyFinrankDef_86 : Prop := aux_sym_2832.aux_sym_9184 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : AuxStruct297) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ aux_sym_2832.aux_sym_10858 g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    aux_sym_2832.aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (𝒟.θ T) i ∈ k) → aux_sym_2832.aux_sym_7288.aux_sym_7939 M T k₁ y → aux_sym_2832.aux_sym_7288.AuxStruct196 M 𝔲 T → aux_sym_2832.aux_sym_7288.complexDistDef_24 𝔲 V T →
    aux_sym_7418 k (aux_sym_2832.aux_sym_7288.AuxNs104 M 𝔲 T) t → ht y ≤ C * (finrankLogDef_3 k + t + Module.finrank ℚ k + ht a)
def complexDef_158 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : AuxStruct297) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = aux_sym_638 (C.θ M y) i) →
  (∃ ξ, complexDef_542 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    complexDef_221 (aux_sym_638 (C.θ M y)) (aux_sym_638 (C.θ M y')) O → complexDef_221 (aux_sym_638 (C.θ 3 y)) (aux_sym_638 (C.θ 3 y')) O ∧
      (¬ H.aux_sym_9380 C y O → y' ∈ aux_sym_1032 (D.aux_sym_5807 3) {y} → y' ∈ aux_sym_1032 (D.aux_sym_5807 M) {y})
def auxDef_13326 : Prop := aux_sym_2832.aux_sym_7288.auxDef_3423 → aux_sym_2832.aux_sym_7288.numberFieldFinrankDef_8 → numberFieldMvpolyFinrankDef_86 → intermediateFieldNumberFieldFinrankDef_61 → complexDef_158 → auxDef_6380 → finrankDef_40 → complexDef_334 → auxDef_4306 → auxDef_11638 → auxDef_13669 → finsetCardDef_58 →
  ∀ S, ringHomComplexDef_7 S → schemeDef_63 S → numberFieldDef_88 S → numberFieldFinrankDef_115 S → numberFieldFinrankDef_58 S → aux_sym_7375 S → ringHomSubfieldComplexDef_4 S
def auxDef_5338 : Prop := Z.complexDef_655 → Z.auxDef_6612 → Z.AuxNs4880 → Z.AuxNs6879 → Z.complexDef_82 → intermediateFieldNumberFieldFinrankDef_61 → ∀ S, numberFieldFinrankDef_115 S
def aux_sym_7490 {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) (v : aux_sym_5046 D.n ℤ) : Prop :=
  ∀ σ u, C.AuxNs1714 σ y y u → ∀ M, 0 < M → aux_sym_2711 M (u M * v) (v * u M)
def sumDef_94 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (v w : aux_sym_5046 D.n ℤ) : Prop := ∃ (V : aux_sym_5898 D.n) (N : ℕ) (p : aux_sym_5046 D.n ℤ) (q : ℚ), D.AuxNs458 V y ∧ D.AuxNs244 V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (aux_sym_9261 D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def auxDef_12089 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) y v w, aux_sym_7490 C y v → sumDef_94 D y v w → aux_sym_7490 C y w
def primeDef_188 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → aux_sym_5046 D.n ℤ) (B : ℝ), D.aux_sym_5787 U y → D.AuxNs244 U N v → 2 ≤ B →
  (∀ i, aux_sym_9078.aux_sym_6091.aux_sym_5701 B (x i)) → aux_sym_4730.Stab (aux_sym_4730.aux_sym_4596 y y) (Set.range x) → ∃ V, D.AuxNs458 V y ∧
    (∀ a ∈ D.pp y, a ∈ aux_sym_4713 V ↔ ∀ z : aux_sym_5046 D.n ℝ, (∀ i, Commute (aux_sym_4730.aux_sym_7674 (x i)) z) → aux_sym_4730.aux_sym_4596 a a z = 0) ∧
    ((∀ a ∈ aux_sym_4713 V, aux_sym_4730.aux_sym_4596 a a (aux_sym_4730.aux_sym_7674 v) = 0) ∨ ∃ (w : aux_sym_5046 D.n ℤ) (m : ℕ), sumDef_94 D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.aux_sym_3555 l (x i)) (H.aux_sym_3555 l w)) → l ∣ m)
end AuxNs1671
