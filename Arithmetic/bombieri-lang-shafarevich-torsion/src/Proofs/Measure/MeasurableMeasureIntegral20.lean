import Proofs.Measure.MeasurableMeasureIntegral18

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

def complexDerivEventuallyDef_5 : Prop := complexNormDef_8 fun n V _ _ _ G => (∀ (g : E n → aux_sym_5046 n) θ y₀, complexEventuallyNhdsDef_26 g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.aux_sym_6275 (fun z => G.e (∑ j, θ z j • aux_sym_9322 j) (f z)) y + G.e (∑ j, θ y j • aux_sym_9322 j) (G.aux_sym_6275 f y) = I • G.L (g y) (f y) ∧
      G.aux_sym_6275 (fun z => G.L (g z) (f z)) y = G.L (g y) (G.aux_sym_6275 f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, aux_decl_11 k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ aux_sym_19 (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ auxDef_5531 (fderiv ℝ W y)) ∧
      ∀ w, aux_sym_19 (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • aux_decl_11 k W y

def auxDef_5440 : Prop := ∀ (n : ℕ) (Z : AuxNs6851 n),
  (∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → detDef_3 c ∧ ∀ y ∈ c.target, auxDef_5531 (toP c y) ∧ auxDef_5531 (auxDef_3953 c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ auxDef_3953 (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ y ∈ c.target, toP c y ∘L auxDef_3953 c y = .id ℝ _ ∧ auxDef_3953 c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : AuxStruct121 n Z.M, detDef_3 c → detDef_3 c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (aux_sym_79 c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L aux_sym_79 c c' (c x) ∧ auxDef_3953 c' (c' x) = aux_sym_79 c c' (c x) ∘L auxDef_3953 c (c x) ∧
    aux_sym_79 c' c (c' x) ∘L aux_sym_79 c c' (c x) = .id ℝ _ ∧
    (complexDerivDef_28 c → complexDerivDef_28 c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ auxDef_5531 (aux_sym_79 c c' (c x)))) ∧
  (∀ c : AuxStruct121 n Z.M, (∀ x ∈ c.source, ∃ c', detDef_3 c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (aux_sym_79 c' c (c' x)).det) → detDef_3 c) ∧
  ∀ c : AuxStruct121 n Z.M, (∀ x ∈ c.source, ∃ c' : AuxStruct121 n Z.M, complexDerivDef_28 c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → complexDerivDef_28 c

def complexNormDef_31 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : AuxNs3443 n V) (_Z : AuxNs6851 n), Prop) : Prop := complexNormDef_8 fun n V _ _ _ G => ∀ Z : AuxNs6851 n, p n V G Z

def auxDef_8623 : Prop := complexNormDef_31 fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, detDef_3 c → x ∈ c.source →
    u x = G.Γ (auxDef_3953 c (c x)) (G.rep u c (c x)) ∧
      ∀ c', detDef_3 c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (aux_sym_79 c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → eventuallyNhdsNormDef (G.rep u)) ∧
  (∀ u : Z.M → V, eventuallyNhdsNormDef (G.rep u) → eventuallyNhdsNormDef (G.rep (G.aux_sym_1133 u)) ∧ ∀ c, detDef_3 c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.aux_sym_1133 u) c y = G.aux_sym_6275 (G.rep u c) y) ∧
  ∀ (c : AuxStruct121 n Z.M) (K : Set (E n)) (f : E n → V), detDef_3 c → K ⊆ c.target → AuxNs147 K f → eventuallyNhdsNormDef (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.aux_sym_1133 (G.ext c f) = G.ext c (G.aux_sym_6275 f)

def complexContinuousDef_5 : Prop := complexNormDef_31 fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.complexDef_488 a c) (c x)) → eventuallyNhdsNormDef (G.complexDef_488 a)) ∧
  (∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ y ∈ c.target, (∀ a, (eventuallyNhdsNormDef (G.complexDef_488 a) → ContDiffAt ℝ ∞ (G.complexDef_488 a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.complexDef_488 a c y (G.rep u c y)) ∧
      ∀ a', G.complexDef_488 (a * a') c y = G.complexDef_488 a c y * G.complexDef_488 a' c y) ∧
    G.complexDef_488 1 c y = 1 ∧ G.complexDef_488 (fun _ => G.h) c y = G.h ∧ ∀ η, G.complexDef_488 (fun x => G.e (η x)) c y = G.e (complexDef_633 η c y)) ∧
  (∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, (auxDef_9352 Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => auxDef_9352 Z.g c z j k) y) ∧ G.complexDef_488 (fun _ => G.N) c y = G.N ∧
    G.complexDef_488 (fun x => G.L (Z.g x)) c y = G.L (auxDef_9352 Z.g c y) ∧ G.complexDef_488 (fun x => G.Λ (Z.g x)) c y = G.Λ (auxDef_9352 Z.g c y) ∧
    G.complexDef_488 (fun x => G.σ (Z.g x)) c y = G.σ (auxDef_9352 Z.g c y) ∧
    (∀ μ, G.complexDef_488 (fun x => G.aux_sym_1211 (μ x)) c y = G.aux_sym_1211 (auxDef_3530 μ c y) ∧ G.complexDef_488 (fun x => G.complexDef_100 (μ x)) c y = G.complexDef_100 (auxDef_3530 μ c y)) ∧
    (∀ w, G.complexDef_488 (fun x => G.aux_sym_1850 (w x)) c y = G.aux_sym_1850 (auxDef_14233 w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = detComplexDef_3 Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    eventuallyNhdsNormDef (G.complexDef_488 a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def auxDef_10626 : Prop := ∀ (n : ℕ) (Z : AuxNs6851 n) (c c' : AuxStruct121 n Z.M) (x : Z.M), complexDerivDef_28 c → complexDerivDef_28 c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, aux_sym_57 μ c W x → aux_sym_57 μ c' (fun y => aux_sym_79 c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, aux_sym_57 μ c (auxDef_14233 w c) x → aux_sym_57 μ c' (auxDef_14233 w c') x) ∧ (∀ Ω : Z.M → ℂ, AuxNs103 (n := n) Ω → complexEventuallyNhdsDef_25 (detComplexDef_3 Ω c) (c x)) ∧
    auxDef_9352 Z.g c (c x) = pull (aux_sym_79 c c' (c x)) (auxDef_9352 Z.g c' (c' x))

def auxDef_970 : Prop := ∀ (n : ℕ) (Z : AuxNs6851 n), ∃ μ, Z.measurableMeasureIntegralDef_2 μ

structure AuxNs3371 {n m : ℕ} (Z : AuxNs6851 n) (c : Fin m → AuxStruct121 n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  aux_sym_5811 : ∀ l, complexDerivDef_28 (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, AuxNs147 (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def nhdsCompactNormDef : Prop := (∀ (n : ℕ) (Z : AuxNs6851 n) (c : Z.M → AuxStruct121 n Z.M) (U : Z.M → Set (E n)),
    (∀ x, complexDerivDef_28 (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), AuxNs3371 Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', AuxNs147 K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), AuxNs147 K χ → AuxNs147 K fun y => β (χ y) (f y)

def aux_sym_2804 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) (Z : AuxNs6851 n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def auxDef_3803 : Prop := complexNormDef_31 fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, eventuallyNhdsNormDef (G.rep u) → eventuallyNhdsNormDef (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.measurableMeasureIntegralDef_2 μ → ∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : AuxStruct121 n Z.M) (K : Set (E n)), detDef_3 c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * aux_sym_2804 G Z u (c.symm y) ∧ aux_sym_2804 G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def auxDef_520 : Prop := complexNormDef_31 fun _ _ _ _ _ G Z => Nonempty (AuxNs400 G Z)

def aux_decl_590 : Prop := auxDef_2715 fun n V _ _ _ G Z K =>
  (∀ s, Continuous (aux_sym_2804 G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, aux_sym_2804 G Z (K.ι s') x ≤ ε * aux_sym_2804 G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : AuxStruct121 n Z.M) (A : Set (E n)), detDef_3 c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, AuxNs147 A f → K.ι s = G.ext c f → ‖s‖ ≤ C * aux_sym_1247 f) ∧
  (∀ (m : ℕ) (c : Fin m → AuxStruct121 n Z.M) (A : Fin m → Set (E n)), (∀ l, detDef_3 (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def integralPolyDetDef : Prop := auxDef_2715 fun n V _ _ _ G Z K => (∀ a, eventuallyNhdsNormDef (G.complexDef_488 a) → K.aux_decl_536 (K.aux_decl_385 a) a) ∧
  (∀ X a, K.aux_decl_536 X a → K.aux_decl_385 a = X) ∧ (∀ u, eventuallyNhdsNormDef (G.rep u) → K.ι (K.aux_sym_198 u) = u) ∧
  (∀ y ∈ K.P.aux_sym_299, ∃ a, eventuallyNhdsNormDef (G.complexDef_488 a) ∧ K.aux_decl_536 y a) ∧ K.aux_decl_536 K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.aux_decl_536 K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.aux_decl_536 X a →
    K.aux_decl_536 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : AuxStruct121 n Z.M) s, complexDerivDef_28 c → ∀ y ∈ c.target, G.rep (K.ι (K.P.aux_sym_2528 s)) c y = G.auxDef_4781 (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.aux_sym_310 s)) c y = G.sumDef_89 (G.rep (K.ι s) c) y

def auxDef_4382 : Prop := auxDef_2715 fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def auxDef_7704 : Prop := auxDef_2715 fun _ _ _ _ _ _ _ K => K.P.AuxNs6412

section h_step_52388
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n}

def aux_decl_588 (G : AuxNs3443 n V) (c : AuxStruct121 n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def complexDef_456 (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, AuxNs147 A f → (∃ A', AuxNs147 A' (F f)) ∧ aux_sym_1247 (F f) ≤ M * aux_sym_1247 f ∧
  ∀ A' f' (a : ℂ), AuxNs147 A' f' → F (a • f + f') = a • F f + F f'

def complexSumDef_47 (K : AuxNs400 G Z) {m : ℕ} (c : Fin m → AuxStruct121 n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, aux_decl_588 G (c l) (fun y => χ l y • 1) (integralNormDef_2 κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end h_step_52388

def complexNormDef_12 : Prop := auxDef_2715 fun n V _ _ _ G Z K => ∀ (c : AuxStruct121 n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), detDef_3 c →
  A ⊆ c.target → AuxNs147 A α → AuxNs147 A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), complexDef_456 F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = aux_decl_588 G c α F β (K.ι s)

def auxDef_1378 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : AuxNs1780 S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  auxDef_2715 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → AuxStruct121 n Z.M) A χ κ J, AuxNs3371 Z c A χ → AuxNs1583 κ → complexSumDef_47 K c χ κ J →
    p K.S K.P J

def normDef_5 : Prop := auxDef_2715 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → AuxStruct121 n Z.M) A χ κ, AuxNs3371 Z c A χ →
  AuxNs1583 κ → ∃ J, complexSumDef_47 K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def normDef_34 : Prop := auxDef_1378 fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def normDef_22 : Prop := auxDef_1378 fun _ _ _ P J => ∀ b ∈ P.aux_sym_299, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def complexEventuallyFilterDef_5 : Prop := auxDef_1378 fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def complexNormDef_18 : Prop := auxDef_1378 fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def auxDef_4289 : Prop := ∀ (n : ℕ) (Z₀ Z : AuxNs6851 n) (Φ : Z₀.M ≃ₜ Z.M),
  (auxDef_11905 Φ → auxDef_11905 Φ.symm ∧ ∀ c, detDef_3 c → detDef_3 (aux_decl_16 Φ c)) ∧
  (auxDef_12139 Φ → auxDef_11905 Φ ∧ ∀ c, complexDerivDef_28 c → complexDerivDef_28 (aux_decl_16 Φ c))

def complexNormDef_19 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : AuxNs3443 n V) (Z₀ Z : AuxNs6851 n) (h_step_41052 : AuxNs400 G Z₀) (_K : AuxNs400 G Z) (h_step_50355 : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  auxDef_2715 fun n V _ _ _ G Z K => ∀ (Z₀ : AuxNs6851 n) (K₀ : AuxNs400 G Z₀) (Φ : Z₀.M ≃ₜ Z.M), auxDef_11905 Φ → p n V G Z₀ Z K₀ K Φ

def auxDef_6483 : Prop := complexNormDef_19 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, auxDef_10329 K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def auxDef_3063 : Prop := complexNormDef_19 fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', auxDef_10329 K₀ K Φ e → auxDef_10329 K K₀ Φ.symm e' →
  K.P.ComplexStruct K₀.P e e' ∧ ∀ X a, K.aux_decl_536 X a → ∀ c c₀, detDef_3 c → detDef_3 c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (aux_decl_454 e e' X s)) c₀ (c₀ x) = (G.Γ (aux_sym_79 c₀ (aux_decl_16 Φ c) (c₀ x)) * G.complexDef_488 a c (c (Φ x)) *
      G.Γ (aux_sym_79 (aux_decl_16 Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def auxDef_6649 : Prop := complexNormDef_19 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', auxDef_10329 K₀ K Φ e → auxDef_10329 K K₀ Φ.symm e' →
  auxDef_3789 Φ → AuxNs1780.AuxNs3220 K₀.d (aux_decl_454 e e' K.P.L - K₀.P.L)

def auxDef_12993 : Prop := auxDef_2715 fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, auxDef_9328 μ →
  K.aux_decl_536 (K.aux_sym_1211 μ) (fun x => G.aux_sym_1211 (μ x)) ∧ K.aux_decl_536 (K.complexDef_100 μ) (fun x => G.complexDef_100 (μ x)) ∧ Commute (aux_sym_261 (K.aux_sym_1211 μ)) K.P.aux_sym_2528 ∧
  aux_sym_7418 K.P.N (K.aux_sym_1211 μ) (-2) ∧ (∀ u v, K.P.Q (K.aux_sym_1211 μ u) v = K.P.Q u (K.complexDef_100 μ v)) ∧ (auxDef_2403 μ → AuxNs1780.AuxNs3220 K.P.aux_sym_2528 (K.aux_sym_1211 μ))

def complexDerivDef_3 : Prop := ∀ n : ℕ, complexNormDef_35 fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def complexDef_125 : Prop := ∀ (n : ℕ) (Z₀ : AuxNs6851 n), complexNormDef_35 fun B _ _ _ => ∀ (O : Set B) (Z : B → AuxNs6851 n) Φ μ 𝓢,
  ComplexStruct2 O Z Z₀ Φ μ 𝓢 → ∀ t : O, auxDef_11905 (Φ t) ∧ (∀ v, auxDef_9328 (μ t v)) ∧
    ∀ (a : ℂ) v w x, aux_sym_19 (μ t (a • v + w) x) = a • aux_sym_19 (μ t v x) + aux_sym_19 (μ t w x)

def complexNormDef_38 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : AuxNs3443 n V) (Z₀ : AuxNs6851 n) (K₀ : AuxNs400 G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (h_step_38973 : Set B) (Z : B → AuxNs6851 n) (K : ∀ t, AuxNs400 G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (h_step_43469 : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (h_step_55399 : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  auxDef_2715 fun n V _ _ _ G Z₀ K₀ => complexNormDef_35 fun B _ _ _ => ∀ (O : Set B) (Z : B → AuxNs6851 n) (K : ∀ t, AuxNs400 G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), ComplexStruct2 O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, auxDef_10329 K₀ (K t) (Φ t) (e t) ∧ auxDef_10329 (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def continuousDef_5 : Prop := complexNormDef_38 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => aux_decl_454 (e t) (e' t) (K t).P.σ) O
def complexDef_235 : Prop := complexNormDef_38 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  auxDef_12699 (fun t => aux_decl_454 (e t) (e' t) (K t).P.N - aux_decl_454 (e s) (e' s) (K s).P.N -
    (2 : ℂ) • aux_decl_454 (e s) (e' s) ((K s).aux_sym_1211 (μ s (t - s)) + (K s).complexDef_100 (μ s (t - s)))) s
def complexDerivDef_25 : Prop := complexNormDef_38 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def AuxNs315 : Prop := auxDef_2715 fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), AuxNs1780.AuxNs6770 K.P.aux_sym_2528 u a →
  (aux_sym_297 n 0 (K.P.N - K.P.h)).completion u = u → aux_sym_297 n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : AuxStruct121 n Z.M) (f : E n → V), complexDerivDef_28 c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.auxDef_4781 f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.aux_sym_2528 s = a

def eventuallyNhdsDef_6 : Prop := auxDef_2715 fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.AuxNs5091ᗮ →
  (∀ x, aux_sym_297 n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ aux_sym_297 n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : AuxStruct121 n Z.M) (f : E n → V), complexDerivDef_28 c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.auxDef_4781 f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.AuxNs5091ᗮ ∧ K.P.aux_sym_2528 s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ aux_sym_297 n k (G.N + G.h) (K.ι s x) = K.ι s x

structure AuxStruct51 : Prop where
  (aux_sym_2105 : complexDerivNormDef_5) (A1 : algHomComplexListDef) (A2 : complexDef_524) (aux_sym_10471 : matrixLinearMapComplexDef_16)
  (aux_sym_10729 : normDef_6) (aux_sym_1455 : auxDef_59) (aux_sym_6115 : finrankComplexNormDef) (aux_sym_6350 : auxDef_1936) (AuxNs3085 : finrankComplexNormDef_3) (aux_sym_5200 : auxDef_181) (aux_sym_5329 : AuxNs303)
  (AuxNs6644 : auxDef_11474)
  (aux_sym_4746 : detComplexNormDef) (aux_sym_10825 : complexDef_411) (G2 : detNormDef) (aux_sym_8878 : complexSumDef_33) (aux_sym_2249 : detComplexDef_5) (aux_sym_6404 : auxDef_11205) (aux_sym_2197 : auxDef_13463)
  (AuxNs6370 : aux_decl_904)
  (aux_sym_10280 : complexDerivSumDef) (E2 : derivDef_7) (aux_sym_2639 : integralDef_12) (aux_sym_3065 : integralComplexDef_8) (E6 : complexDerivNormDef_13) (E7 : integralComplexDerivDef_5) (E8 : complexDerivEventuallyDef_5) (aux_sym_1489 : complexDerivDef_3)
  (M0 : matrixTraceComplexDef)

structure AuxStruct12 : Prop extends AuxStruct51 where
  (D1 : auxDef_5440) (D2 : auxDef_8623) (aux_sym_753 : complexContinuousDef_5) (AuxNs3873 : auxDef_10626) (aux_sym_8961 : nhdsCompactNormDef) (aux_sym_8836 : auxDef_3803) (aux_sym_1637 : aux_decl_590)
  (AuxNs4719 : integralPolyDetDef) (aux_sym_918 : auxDef_4289) (aux_sym_9461 : complexNormDef_12)

structure AuxStruct228 : Prop extends AuxStruct12 where
  (aux_sym_3143 : auxDef_11799) (AuxNs5476 : integralDetComplexDef_2) (K1 : auxDef_12993) (aux_sym_3199 : auxDef_6483) (aux_sym_7320 : auxDef_3063) (aux_sym_2948 : auxDef_6649) (aux_sym_9435 : complexDef_125)

structure AuxNs5479 : Prop where
  aux_sym_2105 : complexDerivNormDef_5
  A1 : algHomComplexListDef
  A2 : complexDef_524
  aux_sym_8971 : algHomComplexListDef → linearMapComplexDef_35
  aux_sym_705 : linearMapComplexDerivDef
  aux_sym_8648 : complexDerivNormDef_5 → algHomComplexListDef → linearMapComplexDef_35 → linearMapComplexDerivDef → linearMapComplexEventuallyDef_2
  aux_sym_5345 : complexDerivNormDef_5 → algHomComplexListDef → linearMapComplexDef_35 → linearMapComplexDerivDef → linearMapComplexDef_4
  aux_sym_10471 : algHomComplexListDef → linearMapComplexEventuallyDef_2 → linearMapComplexDef_4 → matrixLinearMapComplexDef_16
  C0 : algHomComplexListDef → matrixTraceComplexDef → matrixSubmoduleComplexDef_7
  C1 : matrixTraceComplexDef → complexContinuousDef_6
  aux_sym_2246 : matrixDetSubmoduleDef_5 → matrixDetComplexDef_23 → complexAnalyticDef
  aux_sym_6164 : matrixTraceComplexDef → matrixDetSubmoduleDef_5 → AuxNs4266 → matrixDetComplexDef_23 → matrixSubmoduleComplexDef_7 → submoduleComplexAnalyticDef
  aux_sym_8862 : complexContinuousDistDef → complexContinuousDef_6 → submoduleComplexAnalyticDef → complexDerivDistDef_3
  aux_sym_10729 : algHomComplexListDef → complexDef_524 → normDef_6
  aux_sym_7296 : complexInnerProdTendstoDef
  aux_sym_1455 : normDef_6 → complexInnerProdTendstoDef → auxDef_59
  aux_sym_6115 : normDef_6 → auxDef_59 → finrankComplexNormDef
  aux_sym_6350 : normDef_6 → auxDef_59 → finrankComplexNormDef → auxDef_1936
  AuxNs3085 : algHomComplexListDef → normDef_6 → auxDef_59 → auxDef_1936 → finrankComplexNormDef_3
  aux_sym_5200 : complexDef_524 → normDef_6 → auxDef_59 → auxDef_1936 → finrankComplexNormDef_3 → auxDef_181
  aux_sym_5329 : algHomComplexListDef → normDef_6 → auxDef_59 → auxDef_1936 → finrankComplexNormDef_3 → auxDef_181 → AuxNs303
  aux_sym_5752 : normDef_6 → auxDef_181 → continuousDef_3
  AuxNs6644 : algHomComplexListDef → normDef_6 → finrankComplexNormDef_3 → auxDef_181 → continuousDef_3 → auxDef_11474
  aux_sym_4746 : detComplexNormDef
  aux_sym_10825 : complexDef_411
  G2 : detComplexNormDef → detNormDef
  aux_sym_8878 : detComplexNormDef → detNormDef → complexSumDef_33
  aux_sym_2249 : algHomComplexListDef → complexDef_524 → detComplexNormDef → detNormDef → complexSumDef_33 → detComplexDef_5
  aux_sym_6404 : algHomComplexListDef → detComplexNormDef → detNormDef → complexSumDef_33 → detComplexDef_5 → auxDef_11205
  aux_sym_2197 : algHomComplexListDef → detComplexNormDef → detNormDef → complexSumDef_33 → detComplexDef_5 → auxDef_11205 → auxDef_13463
  AuxNs6370 : algHomComplexListDef → complexSumDef_33 → aux_decl_904
  aux_sym_10280 : detComplexNormDef → complexSumDef_33 → complexDerivSumDef
  E2 : detNormDef → complexSumDef_33 → complexDerivSumDef → derivDef_7
  aux_sym_2639 : integralDef_12
  aux_sym_6929 : measurableMeasureIntegrableDef_2
  aux_sym_3065 : complexDerivSumDef → measurableMeasureIntegrableDef_2 → integralComplexDef_8
  E6 : measurableMeasureIntegrableDef_2 → complexDerivNormDef_13
  E7 : complexDef_411 → measurableMeasureIntegrableDef_2 → integralComplexDef_8 → complexDerivEventuallyDef_5 → integralComplexDerivDef_5
  E8 : detComplexNormDef → complexSumDef_33 → complexDerivSumDef → complexDerivEventuallyDef_5
  aux_sym_1489 : complexDerivDef_3
  D1 : AuxStruct51 → auxDef_5440
  D2 : AuxStruct51 → auxDef_5440 → auxDef_8623
  aux_sym_753 : AuxStruct51 → auxDef_5440 → auxDef_10626 → complexContinuousDef_5
  AuxNs3873 : AuxStruct51 → auxDef_5440 → auxDef_10626
  aux_sym_4567 : AuxStruct51 → auxDef_5440 → complexContinuousDef_5 → auxDef_970
  aux_sym_8961 : AuxStruct51 → auxDef_5440 → nhdsCompactNormDef
  aux_sym_8836 : AuxStruct51 → auxDef_5440 → auxDef_8623 → complexContinuousDef_5 → auxDef_3803
  AuxNs2750 : AuxStruct12 → auxDef_970 → auxDef_520
  aux_sym_1637 : AuxStruct51 → auxDef_5440 → auxDef_8623 → complexContinuousDef_5 → auxDef_3803 → aux_decl_590
  AuxNs4719 : AuxStruct51 → auxDef_5440 → auxDef_8623 → complexContinuousDef_5 → nhdsCompactNormDef → auxDef_3803 → aux_decl_590 → integralPolyDetDef
  AuxNs5621 : AuxStruct12 → auxDef_4382
  AuxNs1805 : AuxStruct12 → auxDef_4382 → auxDef_7704
  aux_sym_918 : auxDef_5440 → auxDef_4289
  aux_sym_9461 : AuxStruct51 → auxDef_8623 → nhdsCompactNormDef → aux_decl_590 → complexNormDef_12
  aux_sym_6704 : AuxStruct12 → normDef_5
  aux_sym_2033 : AuxStruct12 → normDef_34
  aux_sym_8014 : AuxStruct12 → normDef_22
  aux_sym_5891 : AuxStruct12 → complexEventuallyFilterDef_5
  aux_sym_3765 : AuxStruct12 → complexNormDef_18
  AuxNs5476 : AuxStruct12 → integralDetComplexDef_2
  K1 : AuxStruct12 → auxDef_12993
  aux_sym_3199 : AuxStruct12 → auxDef_6483
  aux_sym_7320 : AuxStruct12 → auxDef_6483 → auxDef_3063
  aux_sym_2948 : AuxStruct12 → auxDef_3063 → auxDef_6649
  aux_sym_9435 : AuxStruct12 → complexDef_125
  aux_sym_5670 : AuxStruct228 → continuousDef_5
  aux_sym_1518 : AuxStruct228 → complexDef_235
  aux_sym_8336 : AuxStruct228 → complexDerivDef_25
  T1 : AuxStruct228 → AuxNs315
  aux_sym_1183 : AuxStruct228 → AuxNs315 → eventuallyNhdsDef_6
  aux_sym_1772 : AuxStruct228 → complexNormDef
  AuxNs2517 : AuxStruct228 → normDef_29
  AuxNs713 : AuxStruct228 → continuousDef_5 → complexDef_235 → complexDerivDef_25 → matrixLinearMapComplexDef_2
  AuxNs800 : AuxStruct228 → eventuallyNhdsDef_6 → complexEventuallyNhdsDef_10

structure AuxStruct3 : Prop where
  (M0 : matrixTraceComplexDef) (aux_sym_1090 : matrixDetSubmoduleDef_5) (aux_sym_9823 : AuxNs4266) (AuxNs693 : matrixDetComplexDef_23) (S1 : complexContinuousDistDef)

structure AuxStruct21 : Prop extends AuxStruct228 where
  (aux_sym_1772 : complexNormDef) (AuxNs2517 : normDef_29) (AuxNs713 : matrixLinearMapComplexDef_2) (AuxNs800 : complexEventuallyNhdsDef_10) (aux_sym_1183 : eventuallyNhdsDef_6)
  (C1 : complexContinuousDef_6) (aux_sym_2246 : complexAnalyticDef) (aux_sym_6164 : submoduleComplexAnalyticDef) (aux_sym_8862 : complexDerivDistDef_3) (aux_sym_1090 : matrixDetSubmoduleDef_5)

theorem AuxNs5479.lib (R : AuxNs5479) (o : AuxStruct3) : AuxStruct51 :=
  have a3 := R.aux_sym_8971 R.A1
  have aux_sym_8407 := R.aux_sym_10729 R.A1 R.A2
  have aux_sym_5404 := R.aux_sym_1455 aux_sym_8407 R.aux_sym_7296
  have aux_sym_9087 := R.aux_sym_6115 aux_sym_8407 aux_sym_5404
  have aux_sym_7089 := R.aux_sym_6350 aux_sym_8407 aux_sym_5404 aux_sym_9087
  have aux_sym_4226 := R.AuxNs3085 R.A1 aux_sym_8407 aux_sym_5404 aux_sym_7089
  have aux_sym_3940 := R.aux_sym_5200 R.A2 aux_sym_8407 aux_sym_5404 aux_sym_7089 aux_sym_4226
  have g2 := R.G2 R.aux_sym_4746
  have aux_sym_8244 := R.aux_sym_8878 R.aux_sym_4746 g2
  have aux_sym_10718 := R.aux_sym_2249 R.A1 R.A2 R.aux_sym_4746 g2 aux_sym_8244
  have aux_sym_1654 := R.aux_sym_6404 R.A1 R.aux_sym_4746 g2 aux_sym_8244 aux_sym_10718
  have e1 := R.aux_sym_10280 R.aux_sym_4746 aux_sym_8244
  have aux_sym_6595 := R.aux_sym_3065 e1 R.aux_sym_6929
  have aux_sym_8291 := R.E8 R.aux_sym_4746 aux_sym_8244 e1
  ⟨R.aux_sym_2105, R.A1, R.A2, R.aux_sym_10471 R.A1 (R.aux_sym_8648 R.aux_sym_2105 R.A1 a3 R.aux_sym_705) (R.aux_sym_5345 R.aux_sym_2105 R.A1 a3 R.aux_sym_705), aux_sym_8407, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940,
    R.aux_sym_5329 R.A1 aux_sym_8407 aux_sym_5404 aux_sym_7089 aux_sym_4226 aux_sym_3940, R.AuxNs6644 R.A1 aux_sym_8407 aux_sym_4226 aux_sym_3940 (R.aux_sym_5752 aux_sym_8407 aux_sym_3940), R.aux_sym_4746, R.aux_sym_10825, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, R.aux_sym_2197 R.A1 R.aux_sym_4746 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654,
    R.AuxNs6370 R.A1 aux_sym_8244, e1, R.E2 g2 aux_sym_8244 e1, R.aux_sym_2639, aux_sym_6595, R.E6 R.aux_sym_6929, R.E7 R.aux_sym_10825 R.aux_sym_6929 aux_sym_6595 aux_sym_8291, aux_sym_8291, R.aux_sym_1489, o.M0⟩

theorem AuxNs5479.calc (R : AuxNs5479) (o : AuxStruct3) : AuxStruct12 :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.aux_sym_753 l d1 (R.AuxNs3873 l d1)
  have aux_sym_6133 := R.aux_sym_8961 l d1
  have aux_sym_7310 := R.aux_sym_8836 l d1 d2 d3
  have h_step_35166 := R.aux_sym_1637 l d1 d2 d3 aux_sym_7310
  ⟨l, d1, d2, d3, R.AuxNs3873 l d1, aux_sym_6133, aux_sym_7310, h_step_35166, R.AuxNs4719 l d1 d2 d3 aux_sym_6133 aux_sym_7310 h_step_35166, R.aux_sym_918 d1, R.aux_sym_9461 l d2 aux_sym_6133 h_step_35166⟩

theorem AuxNs5479.aux_lem_7775 (R : AuxNs5479) (o : AuxStruct3) : auxDef_11799 := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.AuxNs2750 c (R.aux_sym_4567 c.toAuxStruct51 c.D1 c.aux_sym_753) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.aux_sym_8961.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.aux_sym_5811 x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.aux_sym_3065.1 n
  obtain ⟨J, aux_sym_5952, hb, hs⟩ := R.aux_sym_6704 c n V G Z K m _ A χ κ hp hκ
  have h2 := R.aux_sym_2033 c n V G Z K m _ A χ κ J hp hκ aux_sym_5952
  have hP : K.P.auxDef_9438 := ⟨R.AuxNs1805 c (R.AuxNs5621 c) n V G Z K, J, hs, hb, h2.1, R.aux_sym_8014 c n V G Z K m _ A χ κ J hp hκ aux_sym_5952, h2.2,
    R.aux_sym_5891 c n V G Z K m _ A χ κ J hp hκ aux_sym_5952, R.aux_sym_3765 c n V G Z K m _ A χ κ J hp hκ aux_sym_5952⟩
  exact ⟨hP, (c.aux_sym_6115 K.S K.P hP).2.1⟩

theorem AuxNs5479.aux_sym_249 (R : AuxNs5479) (o : AuxStruct3) : AuxStruct21 :=
  have c := R.calc o
  have aux_sym_838 := R.aux_sym_7320 c (R.aux_sym_3199 c)
  have h : AuxStruct228 := ⟨c, R.aux_lem_7775 o, R.AuxNs5476 c, R.K1 c, R.aux_sym_3199 c, aux_sym_838, R.aux_sym_2948 c aux_sym_838, R.aux_sym_9435 c⟩
  have t2 := R.aux_sym_1183 h (R.T1 h)
  have aux_sym_10146 := R.aux_sym_6164 o.M0 o.aux_sym_1090 o.aux_sym_9823 o.AuxNs693 (R.C0 R.A1 o.M0)
  ⟨h, R.aux_sym_1772 h, R.AuxNs2517 h, R.AuxNs713 h (R.aux_sym_5670 h) (R.aux_sym_1518 h) (R.aux_sym_8336 h), R.AuxNs800 h t2, t2, R.C1 o.M0, R.aux_sym_2246 o.aux_sym_1090 o.AuxNs693, aux_sym_10146,
    R.aux_sym_8862 o.S1 (R.C1 o.M0) aux_sym_10146, o.aux_sym_1090⟩

end aux_sym_7646.aux_sym_8701
