import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal36
import Proofs.MvPolynomial.MvpolyMatrixFinrank45
import Proofs.Convex.ConvexMvpolyMatrixDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.G
open Matrix MvPolynomial Filter Topology aux_sym_6671.aux_sym_298
open aux_sym_9078 (mvpolyComplexDistDef_12 aux_sym_6188)
variable (D : AuxStruct54)

def AuxNs3155 (y : aux_sym_3583 D.n ℝ) (Q : aux_sym_5046 D.n ℂ) : Prop := (1 - D.aux_sym_68 y) * Q = 0 ∧ ∃ u, Q * u = D.aux_sym_68 y
def aux_sym_10135 {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → aux_sym_5046 n ℂ) (η : Fin m → ℂ) : aux_sym_5046 n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def auxDef_12943 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (aux_sym_9078.F.aux_sym_138 θ c₀ y) h)⁻¹ (aux_sym_9078.F.aux_sym_138 θ c₀ y)
def aux_sym_10315 (M : ℕ) (S : Set (aux_sym_3583 D.n ℝ)) : Prop := ∃ U y, D.aux_sym_5787 U y ∧ S = aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)

def AuxNs2885 : Prop := auxDef_13075 fun D _ κ _ θ => ∀ c : AuxStruct68 D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → aux_sym_5046 D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → aux_sym_5046 D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (auxDef_12943 θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ auxDef_12943 θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.aux_sym_68 D.y₀ * H v * D.aux_sym_68 (c.pt v) = H v * D.aux_sym_68 (c.pt v) ∧ D.aux_sym_68 (c.pt v) * (H v)⁻¹ * D.aux_sym_68 D.y₀ = (H v)⁻¹ * D.aux_sym_68 D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => auxDef_12943 θ c₀ h (c.pt v) o) v (X k v) = eval (auxDef_12943 θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (auxDef_12943 θ c₀ h (c.pt v))) * H v) p q
def auxDef_4329 : Prop := auxDef_13075 fun D M κ _ θ => ∀ (c : AuxStruct68 D) W W' (c₀ : κ) U y, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W →
  aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.aux_sym_5787 U y →
  W ⊆ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) → ∃ γ ∈ D.aux_sym_5807 M, ∃ (j : Fin (aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W) → κ)
    (s : (Fin (aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ aux_sym_47 γ '' D.aux_sym_179 U y ∧
      ∀ i, aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt (s τ)) (j i) = aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt (s 0)) (j i) + τ i
def complexAnalyticDef_7 : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D) U y₁, D.aux_sym_5787 U y₁ → ∃ (q : _ → aux_sym_5046 D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.aux_sym_5355 U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → aux_sym_5046 D.n ℂ), (∀ y ∈ D.X, ∀ z, AuxNs3155 D y (aux_sym_10135 q z) → y ∈ D.aux_sym_179 U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.aux_sym_179 U y₁ → (1 - D.aux_sym_68 (c.pt v)) * aux_sym_10135 q (η v) = 0 ∧
      aux_sym_10135 q (η v) * R v * D.aux_sym_68 (c.pt v) = D.aux_sym_68 (c.pt v))
def complexDistDef : Prop := ∀ (D : AuxStruct54) (y : ℂ → aux_sym_3583 D.n ℝ) (Q : ℂ → aux_sym_5046 D.n ℂ) (a : ℕ), D.AuxNs4853 y → aux_sym_9078.aux_sym_8435 (aux_sym_6188 Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, AuxNs3155 D (y t) (Q t)) → mvpolyComplexDistDef_12 a (aux_sym_6188 Q) → mvpolyComplexDistDef_12 a fun t => D.co D.y₀ (y t)
def auxDef_3761 : Prop := auxDef_13075 fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.aux_sym_5787 U y → D.aux_sym_5355 U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.aux_sym_5787 U y ∧ p ∈ aux_sym_1032 (D.aux_sym_5807 M) {y} ∧ q ∈ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y))
def iUnionDef_9 : Prop := auxDef_13075 fun D M _ _ θ => aux_sym_9078.F.auxDef_10868 D.X (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_10315 D M) ∧
  ∀ W (𝒞 : Set (Set (aux_sym_3583 D.n ℝ))), aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def auxDef_11478 : Prop := auxDef_13075 fun D M _ _ θ => ∀ V, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) V → ∃ 𝒰 : Set (aux_sym_5898 D.n), 𝒰.Finite ∧
  ∀ W, aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 θ) (aux_sym_10315 D M) V W → ∃ U ∈ 𝒰, ∃ y, D.aux_sym_5787 U y ∧
    IsLeast {S | aux_sym_10315 D M S ∧ W ⊆ S} (aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y))
def auxDef_11621 : Prop := auxDef_10212 → auxDef_11976 → AuxNs2885 → auxDef_4329 → complexAnalyticDef_7 → complexDistDef → auxDef_3761 → iUnionDef_9 → aux_sym_5475 → auxDef_9491 → F.aux_sym_3085 → F.aux_sym_11004 → auxDef_11478
def auxDef_12822 : Prop := auxDef_369 → aux_sym_5475 → auxDef_9491 → auxDef_4396 → complexDistDef → iUnionDef_9 → auxDef_11478 → aux_decl_398

end aux_sym_6671.G
