import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal10
import Proofs.Measure.MeasurableMeasureIntegral30

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.W
open MvPolynomial IntermediateField aux_sym_10583 Filter Topology Matrix MeasureTheory

structure aux_sym_2504 (W : aux_sym_7815) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : AuxStruct325 K ∧ aux_decl_224 (K ∪ Set.range t) = ⊤ ∧ ∃ m : aux_sym_6412 W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (aux_sym_138 m.y)
abbrev aux_sym_8656 (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def AuxNs34 {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (aux_sym_8656 k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def aux_sym_197 {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def aux_sym_111 {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : aux_sym_7815} {K : W.F} {R k : ℕ} (f : aux_sym_2504 W K R) (c : ℕ)
abbrev aux_sym_7179 (W : aux_sym_7815) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def aux_decl_138 (z : Fin k → aux_sym_7179 W R) : aux_sym_8656 k R → W.Ω := fun v => (z v.1).coeff v.2
def aux_sym_2504.aux_sym_8814 (a : W.Ω) : aux_sym_7179 W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (aux_sym_197 (fun i x => f.D i x) α a / (aux_sym_111 α : W.Ω))
def aux_sym_2504.aux_sym_76 (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : aux_sym_7179 W R) : aux_sym_7179 W R := aeval (fun i => f.aux_sym_8814 c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def AuxNs2220 (Z : Set (Fin k → aux_sym_7179 W R)) : Prop := ∃ T : Set (MvPolynomial (aux_sym_8656 k R) W.Ω), (∀ P ∈ T, AuxNs34 c P) ∧ Z = {z | ∀ P ∈ T, eval (aux_decl_138 z) P = 0}
def aux_sym_2504.AuxNs3011 (Z : Set (Fin k → aux_sym_7179 W R)) : Prop := AuxNs2220 c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.aux_sym_76 c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def AuxNs5301 (X : Fin R → aux_sym_7179 W R) (Z : Set (Fin k → aux_sym_7179 W R)) : Prop := ∀ P : MvPolynomial (aux_sym_8656 k R) W.Ω, AuxNs34 c P → (∀ z ∈ Z, eval (aux_decl_138 z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (aux_decl_138 z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def aux_sym_2504.aux_sym_260 : Set (Fin R → aux_sym_7179 W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → aux_sym_7179 W R)), f.AuxNs3011 c Z → AuxNs5301 c X Z}
def aux_sym_2504.aux_sym_5734 (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.aux_sym_260 c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : aux_sym_7179 W R) ^ e).coeff α * v j
def aux_sym_2504.AuxNs324 : Prop := ∀ c (Y : Fin R → aux_sym_7179 W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.aux_sym_260 c
def aux_sym_2504.AuxNs283 (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def aux_sym_2504.auxDef_13567 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.AuxNs283 u a) = f.AuxNs283 u' ((W.s ^ b) a)
def aux_sym_2504.AuxNs4177 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.auxDef_13567 U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.AuxNs283 u (u' i) - f.AuxNs283 u' (u i)) ∈ U
def aux_sym_2504.aux_sym_10993 (g : Fin R → aux_sym_7179 W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → aux_sym_7179 W R)), f.AuxNs3011 c Z ↔ (∀ Y ∈ f.aux_sym_260 c, AuxNs5301 c Y Z) ∧ ∃ T : Set (MvPolynomial (aux_sym_8656 k R) ℂ), (∀ P ∈ T, AuxNs34 c P) ∧ AuxNs2220 c Z ∧
    ∀ z : Fin k → aux_sym_7179 W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (aux_decl_138 z) P = 0
def auxDef_4963 (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : aux_sym_6412 W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ auxDef_2239 V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (aux_sym_138 m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (aux_sym_138 m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (aux_sym_138 ((W.s ^ (m.b * n)) ∘ m.y)))
def aux_sym_2504.aux_sym_3127 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := auxDef_4963 K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.AuxNs283 v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.AuxNs283 v a) < 1
def aux_sym_2504.AuxNs5709 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := auxDef_4963 K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.AuxNs283 v u) < 1
def aux_sym_2504.aux_sym_584 (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.AuxNs283 u a = 0
end
def auxDef_8161 (P : ∀ {W : aux_sym_7815} {K : W.F} {R : ℕ}, aux_sym_2504 W K R → Prop) : Prop := ∀ W K R (f : aux_sym_2504 W K R), P f
def aux_sym_9621 : Prop := auxDef_8161 fun f => ∀ c, ∃ g, f.aux_sym_10993 c g
def auxDef_12127 : Prop := auxDef_8161 fun {_ K _} f => ∀ U, f.AuxNs4177 U → f.AuxNs5709 U → ¬ f.aux_sym_584 U K
def finrankComplexFinsetDef : Prop := auxDef_8161 fun {W K _} f => ∀ U K₁, f.AuxNs4177 U → f.aux_sym_584 U K₁ → aux_sym_7125 K₁ + Module.finrank W.Ω U = aux_sym_7125 (⊤ : W.F) ∨
  ∃ U' < U, f.auxDef_13567 U' ∧ ∃ (m : aux_sym_6412 W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), auxDef_2239 V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (aux_sym_138 ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.AuxNs283 v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def auxDef_10212 : Prop := auxDef_8161 fun {W K _} f => auxDef_1317 K ⊤ → ∀ c, (∃ φ v, f.aux_sym_5734 c φ v) ∧ ∀ U U', f.auxDef_13567 U → f.auxDef_13567 U' →
  (∀ φ v, f.aux_sym_5734 c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, AuxStruct325 K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.AuxNs283 u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.AuxNs283 u a = 0)
def auxDef_12274 : Prop := auxDef_8161 fun {_ K _} f => auxDef_62 K ⊤ → auxDef_1317 K ⊤ → f.AuxNs324

section
variable {W : aux_sym_7815} {N s κ : ℕ}
structure AuxStruct265 (W : aux_sym_7815) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  aux_sym_5420 : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def AuxStruct265.Le (b b' : AuxStruct265 W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure aux_sym_6097 (W : aux_sym_7815) (X : Box N s κ) extends AuxStruct265 W N where
  m : aux_sym_6412 W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (aux_sym_138 m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  aux_sym_1028 : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def aux_sym_10368 {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (aux_sym_8656 k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : aux_sym_8656 k R) (x : E N) => aux_sym_197 (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (aux_sym_111 v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def eventuallyNhdsDef : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def eventuallyNhdsDef_7 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def aux_sym_3505 (U : Set (E N)) (P : MvPolynomial (aux_sym_8656 k R) (E N → ℂ)) : Prop := AuxNs34 c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → aux_sym_10368 e p P = 0
def aux_sym_9593 : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, aux_sym_3505 e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ aux_sym_3505 e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : aux_sym_6097 W X)
def aux_sym_10389 (W : aux_sym_7815) := ∀ K : W.F, AuxStruct325 K → Σ m : aux_sym_6412 W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def aux_sym_9784 (O : W.V) (μ : aux_sym_10389 W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : AuxStruct325 K) (b : AuxStruct265 W N) (q : (μ K k).1.S.ι → b.A), L.toAuxStruct265.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), AuxStruct325 (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ aux_sym_9049 O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def auxDef_9491 : Prop := ∀ (W : aux_sym_7815) (N s κ : ℕ) (X : Box N s κ) (L : aux_sym_6097 W X) (K : W.F) (R : ℕ) (f : aux_sym_2504 W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  eventuallyNhdsDef X 𝓕 ∨ eventuallyNhdsDef_7 X 𝓕 ∧ aux_sym_9593 X e c 𝓕 →
  ∃ Z : Set (Fin k → aux_sym_7179 W R), f.AuxNs3011 c Z ∧ ∀ Y : Finset W.Ω, ∃ b : AuxStruct265 W N, L.toAuxStruct265.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (aux_sym_8656 k R) b.A, AuxNs34 c P → ((∀ z ∈ Z, aeval (aux_decl_138 z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → aux_sym_10368 e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (aux_sym_8656 k R) b.A) (g : Fin n → E N → ℂ), (∀ i, AuxNs34 c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * aux_sym_10368 e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (aux_decl_138 z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def aux_decl_312 (H : aux_sym_10576) : Prop := auxDef_8161 fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure AuxStruct249 where
  W : aux_sym_7815
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : aux_sym_6097 W X
  f : aux_sym_2504 W K R
  μ : aux_sym_10389 W
  S : AuxNs5779 X (r + j) fun ψ => aux_sym_9112 X r j (B _) ψ ∧ aux_sym_9784 L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : AuxNs235 O ∧ auxDef_62 K ⊤ ∧ auxDef_1317 K ⊤ ∧ auxDef_5644 O ⊤ ∧ aux_sym_9049 O ⊤ (r + j) ∧ ∀ T, AuxStruct325 T → aux_sym_9049 O T 0 → aux_sym_7125 T = 0
def auxDef_312 (H : aux_sym_10576) (h : aux_sym_4554) : Prop := ¬ auxDef_10267 H h → Nonempty AuxStruct249
def auxDef_4007 : Prop := ∀ (D : AuxStruct249) (Z : AuxNs236 D.X), D.f.AuxNs324 → ¬ matrixSubmoduleSubmonoidDef_2 Z
def auxDef_9389 : Prop := ∀ D : AuxStruct249, ¬ aux_sym_311 D.S
theorem aux_sym_302 {H h} (a : auxDef_312 H h) (aux_sym_1319 : aux_sym_349) (e : auxDef_8263) (aux_sym_6944 : auxDef_12274) (aux_sym_843 : auxDef_4007) (aux_sym_1843 : auxDef_9389) : auxDef_10267 H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := aux_sym_1319 _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (aux_sym_1843 D) (aux_sym_843 D Z (aux_sym_6944 _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end aux_sym_10601.W
