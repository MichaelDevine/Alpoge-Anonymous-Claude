import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2
import Proofs.MvPolynomial.MvpolyMatrixComplex57
import Proofs.NumberField.NumberFieldMvpolyMatrix67
import Proofs.IntermediateField.IntermediateFieldMatrixTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 Matrix Complex MvPolynomial
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_10000)
open aux_sym_9078.N (matrixDef_295 aux_sym_27)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211 aux_sym_212)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_6058 (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => aux_sym_8248 (E k R) (E k R)

def aux_sym_1573 (M : ℕ) (c : Fin g → aux_sym_6119 g M) (τ : aux_sym_3628 g) : ℂ :=
  (of fun j a => aux_sym_10000 τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure aux_sym_8606 (g M b : ℕ) : Prop where
  low : aux_sym_8248 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  aux_sym_5190 : AuxNs5727 g M (aux_sym_1465 g M)
  aux_sym_7594 : ringHomComplexDef_52 g M
  as : complexDistDef_12 g M
  red : (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, matrixDef_295 (aux_sym_47 γ.1 τ)) ∧ (∀ τ : aux_sym_3628 g, matrixDef_295 τ → AuxNs143 (1 / aux_sym_27 g) τ) ∧ aux_sym_27 g ≤ b
  base : Base g M (1 / N.aux_sym_27 g) (aux_sym_1465 g M)
  decay : ∀ τ : aux_sym_3628 g, AuxNs143 (1 / N.aux_sym_27 g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖aux_sym_9136 M τ i‖) ∧ (∀ i, ‖aux_sym_9136 M τ i‖ ≤ b) ∧
    ∀ T ∈ aux_sym_1465 g M, ‖∏ i ∈ T, aux_sym_9136 M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M) (y : aux_sym_6119 g M → k), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = aux_sym_177 M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  aux_sym_2024 : ∀ c : Option (Option (aux_sym_6959 g)) → aux_sym_6119 g M, ∃ P : MvPolynomial (Option (Option (aux_sym_6959 g))) ℤ, P ≠ 0 ∧ aux_sym_3096.aux_sym_4958 P b (2 ^ b) ∧
    ∀ τ ∈ aux_sym_5808 g, ∀ s : ℂ, aeval (fun i => s * aux_sym_9136 M τ (c i)) P = 0
  aux_sym_9384 : ∀ (e : Fin g → aux_sym_6119 g M) (c : Option (aux_sym_6959 g) → aux_sym_6119 g M), ∃ P : MvPolynomial (Option (Option (aux_sym_6959 g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ aux_sym_5808 g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * aux_sym_1573 M e τ) fun i => s * aux_sym_9136 M τ (c i)) P = 0
def auxDef_1748 : Prop := ∀ g M, 0 < M → aux_sym_5807 g ∣ M → aux_sym_8606 g M (E 20 M)

def AuxNs3778 (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, AuxNs143 c τ → aux_sym_5787 𝔩 τ →
  AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N → ∃ v : aux_decl_822 g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0
def auxDef_4024 (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ aux_sym_5808 g, AuxNs823 ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), aux_sym_7570 𝔥 τ ∧ aux_sym_5355 𝔥 τ = sd τ ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ N ≤ b * d ^ b
def complexDistFinsetDef_2 (g M : ℕ) (𝔉 : aux_sym_3628 g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (aux_sym_3628 g)), 0 < e →
  complexDef_231 Set.univ M δ V → ∀ (T : ℝ) (S : Finset (aux_sym_3628 g)) (v : aux_sym_3628 g → aux_decl_822 g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ),
      AuxNs4853 τ ∧ aux_sym_8435 (aux_sym_6188 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ AuxNs5301 (w t) (τ t)
def auxDef_9597 : Prop := ∀ g M 𝒯 (𝔉 : aux_sym_3628 g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), AuxNs5727 g M 𝒯 → ringHomComplexDef_52 g M → complexDistDef_12 g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, 𝔉 (aux_sym_47 γ.1 τ)) → (∀ τ, 𝔉 τ → AuxNs143 c τ) →
  AuxNs3778 g c b → auxDef_4024 g M b → complexDistFinsetDef_2 g M 𝔉 C →
    AuxNs203 g M (fun δ e => (aux_sym_8248 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def auxDef_8300 : Prop := ∀ g (c : ℝ) R, aux_sym_6058 R → g ≤ R → 0 < c → c⁻¹ ≤ R → AuxNs3778 g c (E 12 R)

def aux_sym_6 (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def aux_sym_6666 (v : complexDef_360 g) (i j : Fin g) : ℝ := (sym v i j).im
def aux_sym_6687 (g : ℕ) : Set (complexDef_360 g) := {v | (∀ i, 1 < aux_sym_6 g * aux_sym_6666 v i i) ∧ (∀ i j, |aux_sym_6666 v i j| < aux_sym_6 g * aux_sym_6666 v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, aux_sym_6666 v i i * m i ^ 2 < aux_sym_6 g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def aux_sym_9502 (v Δ : complexDef_360 g) : ℝ := ∑ p : aux_sym_6959 g, ‖Δ p‖ / min (aux_sym_6666 v p.1.1 p.1.1) (aux_sym_6666 v p.1.2 p.1.2) ^ 2
def aux_sym_2464 (w : complexDef_360 g → ℝ) (f : complexDef_360 g → ℂ) : Prop :=
  ∀ v ∈ aux_sym_6687 g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * aux_sym_9502 v Δ
def aux_sym_360 {ν : Type} (φ : ν → complexDef_360 g → ℂ) (b : ℕ) (f : complexDef_360 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ aux_sym_6687 g, f v = eval (fun a => φ a v) P
structure MvpolyDetComplexStruct (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → complexDef_360 g → ℂ) (ψ : complexDef_360 g → complexDef_360 g) (δ : aux_sym_6959 g → complexDef_360 g → complexDef_360 g)
    (G : complexDef_360 g → AuxNs196 g ℂ) (s : complexDef_360 g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  aux_sym_5420 : ∀ a, AnalyticOnNhd ℂ (φ a) (aux_sym_6687 g)
  small : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ aux_sym_6687 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  aux_sym_9845 : ∀ a k, aux_sym_360 φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : complexDef_360 g → AuxNs196 g ℂ, (∀ i j, aux_sym_360 φ b fun v => Ω v i j) ∧
    ∀ v ∈ aux_sym_6687 g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ aux_sym_6687 g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  aux_sym_2926 : ∀ i j, aux_sym_2464 (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : AuxNs196 g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (aux_sym_6959 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ aux_sym_6687 g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  aux_sym_9136 : ∀ c, ∃ a, ∀ v ∈ aux_sym_6687 g, s v ≠ 0 ∧ φ a v = s v * aux_sym_9136 M (sym v) c
def complexDef_455 (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → complexDef_360 g → ℂ), ∃ ψ δ G s, MvpolyDetComplexStruct M b φ ψ δ G s
def auxDef_11985 : Prop := ∀ g M b, aux_sym_8606 g M b → complexDef_455 g M (E 2 b)
def continuousCardListDef (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (AuxNs6402.aux_sym_6047 I)) (K : AuxNs6402.AuxNs2220 14)
  (τ : (I → ℝ) → aux_sym_3628 g) (s : aux_sym_10302 I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (AuxNs6402.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ aux_sym_5808 g ∧ s t ≠ 0) ∧
  (∀ p, matrixDef_295 p → p ∈ Set.range τ) ∧ (∀ i j, aux_sym_5576 L b fun t => τ t i j) ∧ ∀ c, aux_sym_5576 L b fun t => s t * aux_sym_9136 M (τ t) c
def aux_sym_8464 : Prop := ∀ g M b, aux_sym_8248 3 (g + 8) ≤ b → complexDef_455 g M b → continuousCardListDef g M (E 1 b)
def complexAnalyticEventuallyDef_11 : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def AuxNs539 : Prop := ∀ g M b, 0 < M → aux_sym_8248 3 (g + 8) ≤ b → continuousCardListDef g M b →
  complexDistFinsetDef_2 g M matrixDef_295 fun δ e => aux_sym_8248 (16 * g ^ 4 + 27) (δ + e + b)

def matrixDetTraceDef_7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), aux_sym_6058 R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), aux_sym_2859.matrixSubmoduleDef (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ aux_sym_2859.matrixDef_115 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, aux_sym_2859.aux_sym_3395 x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, aux_sym_2859.aux_sym_3395 x ∈ 𝔫 → (∀ y, aux_sym_2859.aux_sym_3395 y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def AuxNs2930 (g M b : ℕ) : Prop := ∀ c₀ : aux_sym_6119 g M, ∃ 𝓔 : Finset (MvPolynomial (Option (aux_sym_6119 g M)) ℤ),
  (∀ f ∈ 𝓔, aux_sym_3096.aux_sym_4958 f b (2 ^ b)) ∧ (∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (aux_sym_6119 g M) => o.elim (ex (1 / (8 * M ^ 2))) (aux_sym_177 M c₀ τ)) f = 0) ∧
  ∀ x : aux_sym_6119 g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (aux_sym_6119 g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, aux_sym_6091.finsetCardDef_52 T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 ∧ aux_sym_177 M c₀ τ = x
def AuxNs6837 (g M c : ℕ) : Prop := ∀ (τ : aux_sym_3628 g) k η, AuxStruct101 M k τ → AuxNs211 M k τ η →
  ∃ N, aux_sym_7320.AuxStruct232 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def AuxNs1367 (g M c : ℕ) : Prop := ∀ (τ : aux_sym_3628 g) k 𝔫 X, AuxStruct101 M k τ → AuxNs458 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → 𝔫 ≠ ⊥ →
  AuxNs313 (aux_sym_212 𝔫) X → ∃ (τ₁ : aux_sym_3628 g) (k₁ : AuxStruct297), AuxStruct101 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (aux_decl_364 τ₁) < Module.finrank ℚ (aux_decl_364 τ) ∧ ∀ N₁, aux_sym_7320.AuxStruct232 τ₁ N₁ → ∃ N, aux_sym_7320.AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def AuxNs4246 (g M c : ℕ) : Prop := ∀ (τ : aux_sym_3628 g) k N, AuxStruct101 M k τ → aux_sym_7320.AuxStruct232 τ N →
  AuxNs211 M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    aux_sym_2859.matrixSubmoduleDef (aux_sym_212 𝔫) ∧ 𝔫 ≤ aux_decl_364 τ ∧ aux_sym_5787 𝔫 τ ∧ AuxNs313 (aux_sym_212 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def auxDef_13752 : Prop := ∀ g M b, aux_sym_8606 g M b → AuxNs6837 g M (E 30 b) ∧ AuxNs1367 g M (E 30 b)
def auxDef_9641 : Prop := ∀ g M b, aux_sym_8606 g M b → aux_sym_6091.AuxNs34 g M → AuxNs2930 g M (E 8 b)
def AuxNs3916 (g M b : ℕ) : Prop := aux_sym_8606 g M b ∧ AuxNs6837 g M b ∧ AuxNs2930 g M b
def auxDef_9219 : Prop := ∀ g M b, aux_sym_6091.AuxNs34 g M → AuxNs3916 g M b → AuxNs4246 g M (E 40 b)
def finrankDef_29 : Prop := ∀ g M b, aux_sym_8606 g M b → ∀ (τ : aux_sym_3628 g) k η, AuxNs143 (1 / aux_sym_27 g) τ → AuxStruct101 M k τ → AuxNs211 M k τ η →
  ∀ i j, |aux_sym_822 τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def auxDef_1058 : Prop := ∀ g M b, aux_sym_6058 b → g ≤ b → 0 < M → M ≤ b → AuxNs6837 g M b → AuxNs1367 g M b → AuxNs4246 g M b → auxDef_4024 g M (E 3 b)
def auxDef_6280 : Prop := auxDef_1748 → auxDef_9597 → auxDef_8300 → auxDef_11985 → aux_sym_8464 → AuxNs539 → auxDef_13752 → auxDef_9641 → auxDef_9219 → auxDef_1058 → AuxNs2938

end aux_sym_3620
