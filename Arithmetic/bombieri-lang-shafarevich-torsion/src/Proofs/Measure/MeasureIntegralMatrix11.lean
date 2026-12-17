import Proofs.Measure.MeasurableMeasureIntegral20

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

variable {n : ℕ} {Z X : AuxNs6851 n}

def aux_decl_367 (ψ : Z.M → X.M) (c : AuxStruct121 n Z.M) (c' : AuxStruct121 n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def aux_decl_361 (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (aux_decl_367 ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : AuxStruct121 n Z.M) (c' : AuxStruct121 n X.M) (z : Z.M) : Prop :=
  complexDerivDef_28 c ∧ complexDerivDef_28 c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def aux_decl_277 (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ complexEventuallyNhdsDef_25 (aux_decl_367 ψ c c') (c z) ∧
  complexEventuallyNhdsDef_25 (fun y => (aux_sym_211 (toP c' (aux_decl_367 ψ c c' y))).det * F (c.symm y)) (c z)

def AuxNs2918 (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := auxDef_9328 ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', aux_sym_57 μ c W z ∧ aux_sym_57 ν c' W' (ψ z) ∧
    complexEventuallyNhdsDef_25 (fun y => auxDef_3953 c' (aux_decl_367 ψ c c' y) (w (c.symm y)) - fderiv ℝ (aux_decl_367 ψ c c') y (W y) + W' (aux_decl_367 ψ c c' y)) (c z)

def AuxNs3443.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (aux_decl_361 ψ z) (a z G.top)

def AuxNs3443.aux_sym_6364 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.aux_sym_1211 (ν x)).prod

def detComplexDerivDef_8 : Prop := complexNormDef_8 fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : aux_sym_5046 n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → auxDef_5531 A → (∀ w, auxDef_9734 g' (A w) ≤ auxDef_9734 g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), complexEventuallyNhdsDef_25 τ y → complexEventuallyNhdsDef_25 φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.auxDef_4781 u (τ y) = 0 → G.auxDef_4781 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → complexEventuallyNhdsDef_25 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.aux_sym_1850 (w z) (u (τ z)))) y ∧
        G.auxDef_4781 (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.aux_sym_1850 (w z) (u (τ z)))) y =
          G.aux_sym_1211 (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.aux_sym_1211 (fderiv ℝ W' (τ y)) (u (τ y))))

def detComplexDerivDef_9 : Prop := complexNormDef_31 fun n V _ _ _ G Z => ∀ (X : AuxNs6851 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), aux_decl_277 ψ F →
  AuxNs103 (n := n) (fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det) ∧ (∀ z, auxDef_5531 (aux_decl_361 ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → complexEventuallyNhdsDef_25 (aux_decl_367 ψ c c') (c z) ∧
    complexEventuallyNhdsDef_25 (fun y => (aux_sym_211 (toP c' (aux_decl_367 ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((aux_sym_211 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (aux_decl_367 ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (auxDef_3953 c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, auxDef_9328 ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.complexDef_488 (G.aux_sym_6364 l) c' y G.top) y ∧ G.auxDef_4781 (fun y => G.complexDef_488 (G.aux_sym_6364 l) c' y G.top) y = 0

def detComplexListDef : Prop := auxDef_2715 fun n _ _ _ _ G Z K => ∀ (X : AuxNs6851 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), aux_decl_277 ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.AuxNs564 b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, AuxNs2918 ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.aux_sym_6364 (l.map Prod.snd) (ψ z)) ∧ K.P.aux_sym_2528 s = 0 ∧
        co b s = (l.map fun q => auxDef_10385 b (K.aux_sym_1211 q.1)).prod *ᵥ co b (K.top fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det)

def integralDetComplexDef : Prop := complexNormDef_8 fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : AuxNs6851 n) (K : AuxNs400 G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  aux_decl_277 ψ F → (∀ z w, auxDef_9734 (X.g (ψ z)) (aux_decl_361 ψ z w) ≤ auxDef_9734 (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.AuxNs564 b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, AuxNs2918 ψ q.1 q.2 ∧
      ∀ x w, auxDef_9734 (X.g x) (aux_sym_19 (q.2 x) w) ≤ c ^ 2 * auxDef_9734 (X.g x) w) →
      aux_sym_1914 ((l.map fun q => auxDef_10385 b (K.aux_sym_1211 q.1)).prod *ᵥ co b (K.top fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def auxDef_7306 : Prop := complexNormDef_19 fun _ _ _ _ _ _ _ _ K₀ K Φ => auxDef_3789 Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure AuxNs3040 : Prop where
  L1 : AuxStruct51 → detComplexDerivDef_8
  L2 : AuxStruct12 → detComplexDerivDef_9
  aux_sym_6390 : AuxStruct228 → detComplexDerivDef_8 → detComplexDerivDef_9 → detComplexListDef
  aux_sym_1764 : AuxStruct228 → detComplexDerivDef_8 → detComplexDerivDef_9 → detComplexListDef → integralDetComplexDef
  aux_sym_3740 : AuxStruct228 → auxDef_7306

theorem AuxNs3040.aux_sym_249 (R : AuxNs3040) (h : AuxStruct228) : integralDetComplexDef ∧ auxDef_7306 :=
  have l1 := R.L1 h.toAuxStruct12.toAuxStruct51
  have aux_sym_1247 := R.L2 h.toAuxStruct12
  ⟨R.aux_sym_1764 h l1 aux_sym_1247 (R.aux_sym_6390 h l1 aux_sym_1247), R.aux_sym_3740 h⟩

end aux_sym_7646.aux_sym_8701
