import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Measure.MeasureIntegralMatrix11
import Proofs.MvPolynomial.MvpolyMatrixDet128

noncomputable section

open MvPolynomial Topology aux_sym_4033 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701
open aux_sym_4033.aux_sym_8701

variable {n m r N : ℕ}

def aux_sym_229 (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def aux_decl_365 (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def auxDef_9062 {X : AuxNs6851 n} {Y : AuxNs6851 (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → AuxStruct121 n X.M) (c' : AuxStruct121 (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = aux_sym_229 fun i => c i (π y i)

structure SumStruct (X : AuxNs6851 n) (Y : AuxNs6851 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  aux_sym_6106 : ∀ y, auxDef_9062 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, auxDef_9734 (Y.g y) w = ∑ i, auxDef_9734 (X.g (π y i)) (aux_decl_365 w i)

def aux_decl_969 {Z : AuxNs6851 m} {X : AuxNs6851 n} (ψ : Z.M → X.M) (c : AuxStruct121 m Z.M) (c' : AuxStruct121 n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def detComplexDerivDef_11 {Z : AuxNs6851 (r * n)} {X : AuxNs6851 n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : AuxStruct121 (r * n) Z.M) (c' : Fin r → AuxStruct121 n X.M) (f : E (r * n) → ℂ), complexDerivDef_28 c ∧ z ∈ c.source ∧ complexEventuallyNhdsDef_25 f (c z) ∧
    (∀ i, complexDerivDef_28 (c' i) ∧ ψ i z ∈ (c' i).source ∧ complexEventuallyNhdsDef_25 (aux_decl_969 (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), detComplexDef_3 Ω c y = f y * (aux_sym_211 (fderiv ℝ (fun y => aux_sym_229 fun i => aux_decl_969 (ψ i) c (c' i) y) y)).det

def derivDef_4 {Z : AuxNs6851 m} {X : AuxNs6851 n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  auxDef_9328 ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, aux_sym_57 μ c W z ∧ ∀ i, ∃ c' W', aux_sym_57 ν c' W' (ψ i z) ∧
    complexEventuallyNhdsDef_25 (fun y => auxDef_3953 c' (aux_decl_969 (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (aux_decl_969 (ψ i) c c') y (W y) +
      W' (aux_decl_969 (ψ i) c c' y)) (c z)

def auxDef_14156 (Z : AuxNs6851 n) (g : Z.M → aux_sym_5046 n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, complexDerivDef_28 c ∧ x ∈ c.source ∧ complexEventuallyNhdsDef_26 (auxDef_9352 g c) θ (c x)
abbrev AuxNs6851.aux_sym_152 (Z : AuxNs6851 n) (g : Z.M → aux_sym_5046 n) (h : auxDef_14156 Z g) : AuxNs6851 n := { Z with g := g, pos := h.1, aux_sym_3103 := h.2 }

def complexDerivEventuallyDef_3 {Z₀ Z : AuxNs6851 n} (g₀ : Z₀.M → aux_sym_5046 n) (g : Z.M → aux_sym_5046 n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : AuxStruct121 n Z₀.M) (c : AuxStruct121 n Z.M), complexDerivDef_28 c₀ → complexDerivDef_28 c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (aux_sym_10320 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), complexEventuallyNhdsDef_26 (auxDef_9352 g₀ c₀) aux_sym_10320 (c₀ x) ∧ complexEventuallyNhdsDef_26 (auxDef_9352 g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ complexDef_633 η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (aux_sym_9322 j ∘L aux_sym_79 c₀ (aux_decl_16 Φ c) y) - ∑ j, aux_sym_10320 y j • aux_sym_9322 j + fderiv ℝ ψ y

def complexAnalyticEventuallyDef {Z : AuxNs6851 n} (e : Z.M → aux_sym_5046 N) (c : AuxStruct121 n Z.M) (q : E n → E N) (x : Z.M) : Prop := complexDerivDef_28 c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ aux_sym_3763 (q y) = e (c.symm y)
def nhdsDef_4 {Z : AuxNs6851 n} (e : Z.M → aux_sym_5046 N) (γ : Z.M → aux_sym_5046 n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → x ∈ c.source → ∃ q, complexAnalyticEventuallyDef e c q x) ∧
  ∀ c q x, complexAnalyticEventuallyDef e c q x → auxDef_9352 γ c =ᶠ[𝓝 (c x)] aux_sym_98 q ∧ complexEventuallyNhdsDef_26 (auxDef_9352 γ c) (aux_sym_3103 q) (c x)

def AuxNs400.aux_sym_205 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n} (K : AuxNs400 G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => auxDef_10385 b (K.aux_sym_1211 μ)).prod *ᵥ co b (K.top Ω)

def auxDef_1661 : Prop := ∀ (n r : ℕ) (X : AuxNs6851 n), ∃ (Y : AuxNs6851 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), SumStruct X Y π
def auxDef_5323 : Prop := ∀ (n r : ℕ) (X : AuxNs6851 n) (Y : AuxNs6851 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), SumStruct X Y π →
  (∀ c : Fin r → AuxStruct121 n X.M, (∃ c', auxDef_9062 π c c') ∧ ∀ c', auxDef_9062 π c c' → (∀ i, complexDerivDef_28 (c i)) → complexDerivDef_28 c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = aux_sym_229 (fun i => toP (c i) (c i (π y i)) (aux_decl_365 w i)) ∧
      auxDef_3953 c' (c' y) w = aux_sym_229 fun i => auxDef_3953 (c i) (c i (π y i)) (aux_decl_365 w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → AuxStruct121 n X.M) c' (W : Fin r → E n → E n) y, auxDef_9062 π c c' → (∀ i, aux_sym_57 ν (c i) (W i) (π y i)) →
      aux_sym_57 ν' c' (fun z => aux_sym_229 fun i => W i (aux_decl_365 z i)) y) ∧
    ∀ a : ℝ, (∀ x w, auxDef_9734 (X.g x) (aux_sym_19 (ν x) w) ≤ a ^ 2 * auxDef_9734 (X.g x) w) →
      ∀ y w, auxDef_9734 (Y.g y) (aux_sym_19 (ν' y) w) ≤ a ^ 2 * auxDef_9734 (Y.g y) w

def detComplexDerivDef_3 : Prop := ∀ (n : ℕ) (Z X : AuxNs6851 n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ complexEventuallyNhdsDef_25 (aux_decl_367 ψ c c') (c z) ∧ complexEventuallyNhdsDef_25 f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), detComplexDef_3 Ω c y = f y * (aux_sym_211 (fderiv ℝ (aux_decl_367 ψ c c') y)).det) →
    ∃ F, aux_decl_277 ψ F ∧ Ω = fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det

def complexDerivDef_38 : Prop := ∀ (n : ℕ) (g : E n → aux_sym_5046 n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), complexEventuallyNhdsDef_25 τ y₀ →
  complexEventuallyNhdsDef_26 g θ (τ y₀) → complexEventuallyNhdsDef_26 (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* aux_sym_211 (fderiv ℝ τ y)) y₀
def detComplexContinuousDef : Prop := ∀ (n : ℕ) (Z X : AuxNs6851 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), aux_decl_277 ψ F →
  (∀ ε > (0 : ℝ), auxDef_14156 Z fun z => pull (aux_decl_361 ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (aux_decl_361 ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def integralDetComplexDef_3 : Prop := auxDef_2715 fun n _ _ _ _ G Z K => ∀ (g : Z.M → aux_sym_5046 n) (h : auxDef_14156 Z g) (K' : AuxNs400 G (Z.aux_sym_152 g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.aux_sym_152 g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.AuxNs564 b → K'.P.AuxNs564 b' → AuxNs103 (n := n) Ω → (∀ μ ∈ l, auxDef_9328 μ ∧ aux_sym_7418 (auxDef_10385 b K.P.T) (auxDef_10385 b (K.aux_sym_1211 μ)) (-2)) →
      aux_sym_1914 (K.aux_sym_205 b l Ω) ≤ aux_sym_1914 (K'.aux_sym_205 b' l Ω)

def detComplexListDef_2 : Prop := complexNormDef_8 fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : AuxNs6851 n) (K : AuxNs400 G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    aux_decl_277 ψ F → K.P.AuxNs564 b → (∀ q ∈ l, AuxNs2918 ψ q.1 q.2 ∧ aux_sym_7418 (auxDef_10385 b K.P.T) (auxDef_10385 b (K.aux_sym_1211 q.1)) (-2) ∧
      ∀ x w, auxDef_9734 (X.g x) (aux_sym_19 (q.2 x) w) ≤ a ^ 2 * auxDef_9734 (X.g x) w) →
      aux_sym_1914 (K.aux_sym_205 b (l.map Prod.fst) fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * aux_sym_1914 (K.aux_sym_205 b [] fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det)
def complexListDef_5 : Prop := ∀ (n r m : ℕ) (G : AuxNs3443 (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : AuxNs6851 (r * n)) (X : AuxNs6851 n)
  (K : AuxNs400 G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), detComplexDerivDef_11 ψ Ω → K.P.AuxNs564 b →
    (∀ i, derivDef_4 ψ (μ i) (ν i) ∧ aux_sym_7418 (auxDef_10385 b K.P.T) (auxDef_10385 b (K.aux_sym_1211 (μ i))) (-2) ∧
      ∀ x w, auxDef_9734 (X.g x) (aux_sym_19 (ν i x) w) ≤ a ^ 2 * auxDef_9734 (X.g x) w) →
      aux_sym_1914 (K.aux_sym_205 b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * aux_sym_1914 (K.aux_sym_205 b [] Ω)

def integralDetSumDef : Prop := complexNormDef_19 fun n _ _ _ _ _ Z₀ Z K₀ K Φ => auxDef_3789 Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → aux_sym_5046 n) (γ : Fin r → Z.M → aux_sym_5046 n),
  (∀ i, complexDerivEventuallyDef_3 (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def auxDef_13139 : Prop := ∀ (n N : ℕ) (Z : AuxNs6851 n) (e : Z.M → aux_sym_5046 N), (∀ x, ∃ c q, complexAnalyticEventuallyDef e c q x) → ∃ γ, nhdsDef_4 e γ
def traceDef_7 : Prop := ∀ (n N : ℕ) (Z₀ Z : AuxNs6851 n) (e₀ : Z₀.M → aux_sym_5046 N) (e : Z.M → aux_sym_5046 N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  nhdsDef_4 e₀ γ₀ → nhdsDef_4 e γ → auxDef_11905 Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → complexDerivEventuallyDef_3 γ₀ γ Φ

def auxDef_7346 : Prop := complexNormDef_8 fun n _ _ _ _ G => ∀ Z₀ : AuxNs6851 n, complexNormDef_35 fun B _ _ _ => ∀ (O : Set B) (Z : B → AuxNs6851 n) Φ μ 𝓢,
  ComplexStruct2 O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : AuxNs400 G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.AuxNs564 b → ∀ v,
    aux_sym_7418 (auxDef_10385 b K.P.T) (auxDef_10385 b (K.aux_sym_1211 (μ t v))) (-2)
def auxDef_6157 : Prop := matrixLinearMapComplexDef_25 fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  complexAnalyticEventuallyDef_2 (fun t => aux_sym_1914 (x (s + t • w))) 0 (-(aux_sym_1914 (θ s w *ᵥ x s) / aux_sym_1914 (x s)))

def detComplexContinuousDef_3 : Prop := ∀ (n : ℕ) (Z : AuxNs6851 n) (γ : Z.M → aux_sym_5046 n),
  (∀ x, ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧ x ∈ c.source ∧ ContinuousAt (auxDef_9352 γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def complexAnalyticDerivDef_7 : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), auxDef_8270 p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, aux_sym_3763 (q z) = aux_sym_3763 (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => aux_decl_538 p (fun _ => q z) (τ z)) y)

def measurableIntegralDetDef : Prop := auxDef_2715 fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, AuxNs103 (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, detComplexDef_3 Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def auxDef_7308 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → aux_sym_7951 N),
  aux_sym_7646.aux_decl_738 n d a b U G → ∀ y ∈ U, ∀ x ∈ aux_decl_194 (G y), ∀ v ν, (∀ j, aux_sym_3888 (G y) x ν j + eval x (aux_sym_2737 d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ aux_decl_194 (G (y + t • v))

def complexDef_582 : Prop := ∀ (N : ℕ) (J : Type) (G : J → aux_sym_7951 N) (x : E N), (aux_sym_7508 (gen G) (RingHom.id ℂ) x ↔ x ∈ aux_decl_194 G) ∧
  (x ∈ aux_decl_194 G → ∀ w, w ∈ aux_sym_7646.aux_decl_207 (gen G) (RingHom.id ℂ) x ↔ aux_sym_3888 G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → aux_sym_3763 (a • x) = aux_sym_3763 x) ∧
  (x ≠ 0 → ContinuousAt aux_sym_3763 x ∧ aux_sym_6129 x x ≠ 0 ∧ ∀ z, z ≠ 0 → (aux_sym_3763 x = aux_sym_3763 z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (aux_sym_3763 x * aux_sym_3763 z) ≠ 0 ↔ aux_sym_6129 x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ aux_decl_194 G → aux_sym_3888 G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ aux_decl_194 G ∧ ∀ w, aux_sym_3888 G (a • x) w = 0 ↔ aux_sym_3888 G x w = 0

def matrixDetFinrankDef_3 : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => complexDef_530 (x i) (A i a) (A i b)).det.re

def auxDef_13026 : Prop := auxDef_9181 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, DetComplexAnalyticStruct G O Z ε s Φ D c₀ c φ P → AuxNs245 O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, auxDef_3789 (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, auxDef_6963 (n := n) d (G t) (aux_sym_2737 d G t v) (ε t) μ → auxDef_2403 (μ' t v - μ)

structure AuxStruct47 : Prop extends AuxStruct107 where
  (AuxNs4602 : complexListDef_5) (aux_sym_4117 : integralDetSumDef) (AuxNs4015 : auxDef_13139) (AuxNs3681 : traceDef_7) (fld_523 : auxDef_7346) (aux_sym_9033 : auxDef_6157) (AuxNs4502 : detComplexContinuousDef_3)
  (AuxNs2062 : complexAnalyticDerivDef_7) (AuxNs6713 : measurableIntegralDetDef) (AuxNs5277 : auxDef_7308) (AuxNs3458 : complexDef_582) (AuxNs3485 : matrixDetFinrankDef_3) (fld_773 : auxDef_13026) (aux_sym_10151 : continuousDef_10)

structure AuxNs4946 : Prop where
  aux_sym_4884 : AuxStruct12 → auxDef_1661
  aux_sym_6486 : AuxStruct12 → auxDef_5323
  aux_sym_10036 : AuxStruct12 → complexAnalyticNormDef → detComplexDerivDef_3
  aux_sym_3210 : AuxStruct51 → complexDerivDef_38
  aux_sym_9690 : AuxStruct12 → detComplexDerivDef_9 → complexDerivDef_38 → detComplexContinuousDef_3 → detComplexContinuousDef
  aux_sym_787 : AuxStruct228 → detComplexContinuousDef_3 → integralDetComplexDef_3
  AuxNs3231 : AuxStruct228 → detComplexDerivDef_9 → integralDetComplexDef → detComplexContinuousDef → integralDetComplexDef_3 → detComplexListDef_2
  AuxNs4602 : AuxStruct12 → detComplexDerivDef_9 → auxDef_1661 → auxDef_5323 → detComplexDerivDef_3 → detComplexListDef_2 → complexListDef_5
  aux_sym_4117 : AuxStruct228 → auxDef_7306 → integralDetComplexDef_3 → detComplexContinuousDef_3 → integralDetSumDef
  AuxNs4015 : AuxStruct107 → complexDef_582 → auxDef_13139
  AuxNs3681 : AuxStruct107 → complexDef_582 → traceDef_7
  fld_523 : AuxStruct228 → continuousDef_5 → complexDef_235 → matrixLinearMapComplexDef_2 → auxDef_7346
  aux_sym_9033 : matrixDetSubmoduleDef_5 → matrixDetComplexDef_23 → auxDef_6157
  AuxNs4502 : AuxStruct12 → detComplexContinuousDef_3
  AuxNs2062 : complexAnalyticDerivDef_6 → complexDef_582 → complexAnalyticDerivDef_7
  AuxNs6713 : AuxStruct12 → measurableIntegralDetDef
  AuxNs5277 : complexDef_130 → complexDef_582 → auxDef_7308
  AuxNs3458 : complexDef_582
  AuxNs3485 : matrixDetSubmoduleDef_5 → matrixDetFinrankDef_3
  fld_773 : AuxStruct107 → auxDef_13026

theorem AuxNs4946.aux_sym_249 (R : AuxNs4946) (o : AuxStruct107) (aux_sym_1860 : detComplexDerivDef_9) (ol : integralDetComplexDef) (aux_sym_7136 : auxDef_7306) (aux_sym_9701 : continuousDef_5)
    (aux_sym_5355 : complexDef_235) (aux_sym_4711 : matrixDetComplexDef_23) (aux_sym_1372 : continuousDef_10) : AuxStruct47 :=
  have h : AuxStruct228 := o.toAuxStruct21.toAuxStruct228
  have c : AuxStruct12 := h.toAuxStruct12
  have h_step_39118 := R.AuxNs4502 c
  have aux_sym_3922 := R.aux_sym_787 h h_step_39118
  ⟨o, R.AuxNs4602 c aux_sym_1860 (R.aux_sym_4884 c) (R.aux_sym_6486 c) (R.aux_sym_10036 c o.AuxNs5168) (R.AuxNs3231 h aux_sym_1860 ol (R.aux_sym_9690 c aux_sym_1860 (R.aux_sym_3210 c.toAuxStruct51) h_step_39118) aux_sym_3922), R.aux_sym_4117 h aux_sym_7136 aux_sym_3922 h_step_39118,
    R.AuxNs4015 o R.AuxNs3458, R.AuxNs3681 o R.AuxNs3458, R.fld_523 h aux_sym_9701 aux_sym_5355 o.AuxNs713, R.aux_sym_9033 o.aux_sym_1090 aux_sym_4711, h_step_39118, R.AuxNs2062 o.aux_sym_2679 R.AuxNs3458, R.AuxNs6713 c, R.AuxNs5277 o.aux_sym_5471 R.AuxNs3458,
    R.AuxNs3458, R.AuxNs3485 o.aux_sym_1090, R.fld_773 o, aux_sym_1372⟩

end aux_sym_7646.aux_sym_8701
