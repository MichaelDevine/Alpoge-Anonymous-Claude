import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.MvPolynomial.MvpolyMatrixDet30

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

variable {n : ℕ}

def aux_sym_4476 (a : ℕ) {Z : AuxNs6851 n} (Γ : Z.M → ℂ) (c : AuxStruct121 n Z.M) (y : E n) : ℂ := (aux_sym_211 (toP c y)).det ^ a * Γ (c.symm y)

def auxDef_2363 (a : ℕ) (Z : AuxNs6851 n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧ x ∈ c.source ∧ complexEventuallyNhdsDef_25 (aux_sym_4476 a Γ c) (c x)

def aux_sym_10408 {Y Z : AuxNs6851 n} (π : Y.M → Z.M) (c' : AuxStruct121 n Y.M) (c : AuxStruct121 n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure AuxNs151 (a : ℕ) (Z : AuxNs6851 n) (Γ : Z.M → ℂ) (Y : AuxNs6851 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  aux_sym_3187 : auxDef_2363 a Z Γ
  aux_sym_7565 : ∀ y : Y.M, aux_sym_10408 π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : AuxNs103 (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def detComplexContinuousDef_2 (a : ℕ) {Z₀ Z : AuxNs6851 n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M), complexDerivDef_28 c₀ ∧ complexDerivDef_28 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (aux_sym_211 (toP c (c (Φ x')))).det * ρ x' / (aux_sym_211 (toP c₀ (c₀ x'))).det) x

def complexEventuallyNhdsDef_14 (Z : AuxNs6851 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, aux_sym_57 μ c W x ∧
  complexEventuallyNhdsDef_26 (auxDef_9352 Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, aux_decl_11 k φ y = ∑ j, W y j * auxDef_9352 Z.g c y j k
def AuxNs1014 (Z : AuxNs6851 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, complexDerivDef_28 c → x ∈ c.source →
  aux_sym_57 μ c (auxDef_14233 w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, aux_decl_11 k (f ∘ c.symm) (c x) = ∑ j, auxDef_14233 w c (c x) j * auxDef_9352 Z.g c (c x) j k

def complexDef_330 (p : ∀ (n _a : ℕ) (Z : AuxNs6851 n) (h_step_24480 : Z.M → ℂ) (Y : AuxNs6851 n) (h_step_23829 : Y.M → Z.M) (h_step_46985 : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : AuxNs6851 n) (Γ : Z.M → ℂ) (Y : AuxNs6851 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), AuxNs151 a Z Γ Y π Ω → p n a Z Γ Y π Ω

def detComplexEventuallyDef_2 : Prop := ∀ (n a : ℕ) (Z : AuxNs6851 n) (Γ : Z.M → ℂ), auxDef_2363 a Z Γ →
  (∀ (c : AuxStruct121 n Z.M) x, complexDerivDef_28 c → x ∈ c.source → complexEventuallyNhdsDef_25 (aux_sym_4476 a Γ c) (c x) ∧ aux_sym_4476 a Γ c (c x) ≠ 0 ∧
    (∀ c' : AuxStruct121 n Z.M, complexDerivDef_28 c' → x ∈ c'.source → (aux_sym_211 (toP c (c x))).det = (aux_sym_211 (toP c' (c' x))).det *
      (aux_sym_211 (aux_sym_79 c c' (c x))).det ∧ complexEventuallyNhdsDef_25 (fun y => (aux_sym_211 (aux_sym_79 c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = aux_sym_4476 a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ complexEventuallyNhdsDef_25 r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = aux_sym_4476 a Γ c y) ∧
  ∀ Γ', auxDef_2363 a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def auxDef_868 : Prop := ∀ (n a : ℕ) (Z : AuxNs6851 n) (Γ : Z.M → ℂ), auxDef_2363 a Z Γ →
  ∃ (Y : AuxNs6851 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), AuxNs151 a Z Γ Y π Ω

def AuxNs6112 : Prop := complexDef_330 fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : AuxStruct121 n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ aux_sym_10408 π c' c) ∧
  (∀ c' (c : AuxStruct121 n Z.M), aux_sym_10408 π c' c → (complexDerivDef_28 c → complexDerivDef_28 c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ auxDef_3953 c' z = auxDef_3953 c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, aux_sym_57 μ c W (π y) → aux_sym_57 (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (auxDef_9328 μ → auxDef_9328 (μ ∘ π)) ∧ (auxDef_2403 μ → auxDef_2403 (μ ∘ π)) ∧ (complexEventuallyNhdsDef_14 Z μ → complexEventuallyNhdsDef_14 Y (μ ∘ π))) ∧
  ∀ (c : AuxStruct121 n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → AuxStruct121 n Y.M, (∀ i, aux_sym_10408 π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def auxDef_5546 : Prop := complexDef_330 fun n a Z Γ Y π _ => ∀ (Z₀ : AuxNs6851 n) Γ₀ (Y₀ : AuxNs6851 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  AuxNs151 a Z₀ Γ₀ Y₀ π₀ Ω₀ → detComplexContinuousDef_2 a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def auxDef_10383 : Prop := complexDef_330 fun n a Z _ Y π _ => ∀ (Z₀ : AuxNs6851 n) Γ₀ (Y₀ : AuxNs6851 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  AuxNs151 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (auxDef_12139 Φ → auxDef_12139 Ψ) ∧ (auxDef_3789 Φ → auxDef_3789 Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, aux_sym_57 μ c W (Φ x) ∧ aux_sym_57 μ₀ (aux_decl_16 Φ c) W x) →
      ∀ y, ∃ c W, aux_sym_57 (μ ∘ π) c W (Ψ y) ∧ aux_sym_57 (μ₀ ∘ π₀) (aux_decl_16 Ψ c) W y

def complexDef_468 : Prop := ∀ (n a : ℕ) (Z₀ Z : AuxNs6851 n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), auxDef_2363 a Z₀ Γ₀ →
  auxDef_2363 a Z Γ → (auxDef_12139 Φ → detComplexContinuousDef_2 a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', auxDef_2363 a Z₀ Γ₀' → auxDef_2363 a Z Γ' → detComplexContinuousDef_2 a Γ₀' Γ' Φ → detComplexContinuousDef_2 a Γ₀ Γ Φ

def auxDef_1927 : Prop := ∀ n a : ℕ, complexNormDef_35 fun B _ _ _ => ∀ (O : Set B) (Z : B → AuxNs6851 n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, auxDef_2363 a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : AuxStruct121 n (Z s).M) (c : ∀ t : O, AuxStruct121 n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ complexDerivDef_28 c₀ ∧ (∀ t, complexDerivDef_28 (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ aux_sym_4476 a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, detComplexContinuousDef_2 a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def complexDef_252 : Prop := ∀ (n : ℕ) (Z₀ : AuxNs6851 n), complexNormDef_35 fun B _ _ _ => ∀ (O : Set B) (Z : B → AuxNs6851 n) Φ μ,
  ComplexStruct2 O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → ComplexStruct2 O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : AuxNs6851 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → AuxNs6851 n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), AuxNs151 a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, AuxNs151 a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → ComplexStruct2 O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def auxDef_457 : Prop := complexDef_330 fun _ _ Z _ Y π _ => ∀ μ, AuxNs1014 Y (μ ∘ π) → AuxNs1014 Z μ

variable {N : ℕ} {J : Type}

def matrixDetComplexDef_4 (a e : ℕ) (G : J → aux_sym_7951 N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → aux_sym_7951 N) {Z : AuxNs6851 n} (ε : Z.M → aux_sym_5046 N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : AuxStruct121 n Z.M) p x, complexDerivDef_28 c → aux_sym_5591 G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, aux_sym_4476 a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (aux_decl_36 p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def idealComplexDef_4 : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → aux_sym_7951 N) (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N) γ, 0 < a → AuxNs244 d G Z ε →
  AuxNs3658 n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, auxDef_2363 a Z Γ ∧ matrixDetComplexDef_4 a e G γ ε Γ

def continuousDef_10 : Prop := auxDef_9181 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def auxDef_1736 : Prop := auxDef_9181 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', ComplexStruct2 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_2403 (μ' t v - μ)

def complexDef_295 : Prop := auxDef_9181 fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, auxDef_2363 a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', ComplexStruct2 O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_2403 (μ' t v - μ)) ∧
      ∀ t : O, detComplexContinuousDef_2 a (Γ s) (Γ t) (Φ t)

def linearMapComplexEuclideanDef (n d a : ℕ) (θ : aux_sym_318 N J) : Prop := ∃ (m : ℕ) (𝒢 : AuxNs3443 n (Fin m → ℂ)) (Z Y : (J → aux_sym_7951 N) → AuxNs6851 n)
  (ε : ∀ G, (Z G).M → aux_sym_5046 N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, AuxNs400 𝒢 (Y G)), ∀ G, (∃ (Z' : AuxNs6851 n) (ε' : Z'.M → aux_sym_5046 N) (Γ' : Z'.M → ℂ), AuxNs244 d G Z' ε' ∧ auxDef_2363 a Z' Γ') →
    AuxNs244 d G (Z G) (ε G) ∧ AuxNs151 a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).aux_sym_332 = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] complexDef_525), (K G).P.AuxNs564 b ∧
        ∀ ξ μ, auxDef_6963 d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (auxDef_10385 b ((K G).aux_sym_1211 (μ ∘ π G))))

def auxDef_11525 (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (h_step_12181 : aux_sym_318 N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : aux_sym_318 N J), 0 < a → linearMapComplexEuclideanDef n d a θ → q n N d a J θ

def auxDef_8099 : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : aux_sym_318 N J, linearMapComplexEuclideanDef n d a θ
def matrixLinearMapComplexDef_27 : Prop := auxDef_11525 fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, aux_sym_7646.aux_decl_738 n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ MatrixLinearMapComplexStruct n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪aux_sym_5344 d θ G t v, aux_sym_5344 d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪aux_sym_317 (θ' t v), aux_sym_317 (θ' t w)⟫_ℂ
def auxDef_13213 : Prop := auxDef_11525 fun n _ d a _ _ θ => ∃ c, aux_sym_7646.ComplexNormStruct3 n d a 0 c θ
def auxDef_10606 : Prop := auxDef_11525 fun n _ d a _ _ θ => mvpolyComplexEvalDef_27 n d a 0 θ

structure AuxStruct107 : Prop extends AuxStruct21 where
  (aux_sym_2679 : complexAnalyticDerivDef_6) (aux_sym_8729 : complexAnalyticEventuallyDef_16) (aux_sym_5471 : complexDef_130) (aux_sym_5185 : continuousDef_27) (aux_sym_9015 : auxDef_13457) (aux_sym_6276 : auxDef_266) (aux_sym_9640 : complexAnalyticDerivDef_12)
  (AuxNs5979 : detComplexDerivDef_2) (AuxNs502 : eventuallyNhdsCompactDef) (AuxNs2828 : auxDef_10248) (AuxNs3741 : detComplexDef_8) (AuxNs2377 : normCoeffEvalDef) (AuxNs2539 : auxDef_13519) (AuxNs5168 : complexAnalyticNormDef)

structure AuxStruct87 : Prop extends AuxStruct107 where
  (aux_sym_4170 : auxDef_868) (aux_sym_10278 : AuxNs6112) (aux_sym_6529 : auxDef_5546) (aux_sym_7188 : auxDef_10383) (aux_sym_9815 : complexDef_468) (AuxNs794 : complexDef_252) (AuxNs5389 : auxDef_457)
  (aux_sym_6754 : idealComplexDef_4) (AuxNs2556 : complexDef_295)

structure AuxNs1954 : Prop where
  aux_sym_5737 : AuxStruct12 → detComplexEventuallyDef_2
  aux_sym_4170 : AuxStruct12 → detComplexEventuallyDef_2 → auxDef_868
  aux_sym_10278 : AuxStruct12 → AuxNs6112
  aux_sym_6529 : AuxStruct12 → detComplexEventuallyDef_2 → AuxNs6112 → auxDef_5546
  aux_sym_7188 : AuxStruct12 → AuxNs6112 → auxDef_10383
  aux_sym_9815 : AuxStruct12 → detComplexEventuallyDef_2 → complexDef_468
  aux_sym_5247 : AuxStruct12 → detComplexEventuallyDef_2 → auxDef_1927
  AuxNs794 : AuxStruct12 → AuxNs6112 → auxDef_10383 → complexDef_252
  AuxNs5389 : AuxStruct12 → AuxNs6112 → auxDef_457
  aux_sym_6754 : AuxStruct107 → idealComplexDef_4
  aux_sym_10151 : AuxStruct107 → continuousDef_10
  aux_sym_9243 : AuxStruct107 → auxDef_1736
  AuxNs2556 : AuxStruct107 → idealComplexDef_4 → continuousDef_10 → auxDef_1736 → complexDef_468 → auxDef_1927 → complexDef_252 → complexDef_295
  AuxNs5726 : AuxStruct87 → auxDef_8099
  AuxNs5690 : AuxStruct87 → matrixLinearMapComplexDef_27
  AuxNs1047 : AuxStruct87 → matrixLinearMapComplexDef_27 → auxDef_13213
  AuxNs1218 : AuxStruct87 → auxDef_10606

theorem AuxNs2330.aux_lem_31609 (R : AuxNs2330) (o : AuxStruct21) : AuxStruct107 :=
  have co := R.aux_sym_6276 R.AuxNs5168
  have aux_sym_2124 := R.aux_sym_9640 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185 co
  have cl := R.AuxNs2828 R.aux_sym_2679 R.aux_sym_8729
  ⟨o, R.aux_sym_2679, R.aux_sym_8729, R.aux_sym_5471, R.aux_sym_5185, R.aux_sym_9015 R.AuxNs5168 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185, co, aux_sym_2124, R.AuxNs5979, R.AuxNs502, cl,
    R.AuxNs3741 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185 co aux_sym_2124 (R.AuxNs1065 R.aux_sym_8729 cl), R.AuxNs2377 R.aux_sym_2679 (R.AuxNs5441 R.aux_sym_2679), R.AuxNs2539 R.AuxNs5168 R.aux_sym_2679 R.aux_sym_8729 R.aux_sym_5471 R.aux_sym_5185, R.AuxNs5168⟩

theorem AuxNs1954.aux_sym_41 (R : AuxNs1954) (o : AuxStruct107) (a : ℕ) (ha : 0 < a) : aux_sym_7646.AuxNs643 a 0 := by
  intro N n d J _
  have c : AuxStruct12 := o.toAuxStruct21.toAuxStruct228.toAuxStruct12
  have aux_sym_6643 := R.aux_sym_5737 c
  have aux_sym_2416 := R.aux_sym_10278 c
  have aux_sym_4409 := R.AuxNs794 c aux_sym_2416 (R.aux_sym_7188 c aux_sym_2416)
  have w : AuxStruct87 := ⟨o, R.aux_sym_4170 c aux_sym_6643, aux_sym_2416, R.aux_sym_6529 c aux_sym_6643 aux_sym_2416, R.aux_sym_7188 c aux_sym_2416, R.aux_sym_9815 c aux_sym_6643, aux_sym_4409, R.AuxNs5389 c aux_sym_2416, R.aux_sym_6754 o,
    R.AuxNs2556 o (R.aux_sym_6754 o) (R.aux_sym_10151 o) (R.aux_sym_9243 o) (R.aux_sym_9815 c aux_sym_6643) (R.aux_sym_5247 c aux_sym_6643) aux_sym_4409⟩
  obtain ⟨θ, hθ⟩ := R.AuxNs5726 w n N d a J
  obtain ⟨κ, hκ⟩ := R.AuxNs1047 w (R.AuxNs5690 w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.AuxNs1218 w n N d a J θ ha hθ⟩

end aux_sym_7646.aux_sym_8701
