import Proofs.MvPolynomial.MvpolyPolyMatrix192
import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.MvPolynomial.MvpolyPolyMatrix216
import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.MvPolynomial.MvpolyMatrixComplex57

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Complex Filter Topology
open scoped Real

def continuousCardListDef {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (AuxNs6402.aux_sym_6047 J)) (K : AuxNs6402.AuxNs2220 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (AuxNs6402.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = aux_sym_8115 a ∧ ∀ i, aux_sym_3620.aux_sym_5576 L b fun t => g (z t) i
def detDef : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → aux_sym_3528 n q) G' T (κ : aux_sym_9930 n), aux_sym_6058 R → m ≤ R → aux_sym_4937 R (aux_sym_6279 1000 a) f →
  (∀ i, aux_sym_9214 ζ R (aux_sym_6279 1000 a) (f · i)) → AuxNs462 R G G' T → aux_sym_10109 R (fun z => Fin.append (f (aux_sym_2758 z)) (aux_sym_2758 z)) G → κ.det ≠ 0 →
  (∀ i k, aux_sym_360 R (aux_sym_2849 (3 / 4) a) (fun z => f (aux_sym_2758 z)) fun z => ((G z)ᵀ * κ * G z : aux_sym_9930 q) i k) →
  continuousCardListDef (fun z => Sum.elim (f (aux_sym_2758 z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def aux_sym_9569 (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : AuxStruct54)
def aux_sym_228 (y : aux_sym_3583 D.n ℝ) (e : aux_sym_3583 D.n ℂ) : ℝ := (star e ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ e).re
structure AuxStruct92 (b : ℕ) : Prop where
  aux_sym_10448 : aux_sym_6058 b ∧ aux_sym_270 D.L b
  aux_sym_5608 : ∀ (β : ℂ → aux_sym_3583 D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  aux_sym_10015 : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, aux_sym_228 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * aux_sym_228 D y (D.pm y *ᵥ e)
structure aux_sym_2949 (K : aux_sym_2962.AuxStruct76 D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  aux_sym_3452 : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (aux_sym_9569 b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : aux_sym_5046 D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.aux_sym_905 D.y₀ = 0 ∧
    Ψ * ((aux_sym_9261 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.aux_sym_68 D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def aux_sym_6424 {q : ℕ} (S₀ : aux_sym_9930 q) (S₁ : aux_sym_3528 q D.n) (y : aux_sym_3583 D.n ℝ) (G : aux_sym_3528 D.n q) : Prop := S₁ * D.aux_sym_68 D.y₀ = S₁ ∧
  (∀ v, D.aux_sym_68 y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure aux_sym_8442 (M : ℕ) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (aux_sym_3583 D.n ℝ))
    (ψ : aux_sym_3583 D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, aux_sym_2962.complexEventuallyNhdsDef_25 D (ψ · i) y
  inv : ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ O, aux_sym_47 γ y ∈ O ∧ ψ (aux_sym_47 γ y) = ψ y
  aux_sym_5344 : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, aux_sym_4942 ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  aux_sym_3679 : ∀ y ∈ O, ∃ γ ∈ D.aux_sym_5807 M, ‖aux_sym_47 γ y‖ ≤ aux_sym_9569 b ‖ψ y‖
structure aux_sym_2504 (M b : ℕ) {r q : ℕ} (O : Set (aux_sym_3583 D.n ℝ)) (ψ : aux_sym_3583 D.n ℝ → V r) (G : aux_sym_3583 D.n ℝ → aux_sym_3528 D.n q) (G' : aux_sym_3583 D.n ℝ → aux_sym_3528 q D.n)
    (S₀ : aux_sym_9930 q) (S₁ : aux_sym_3528 q D.n) : Prop where
  aux_sym_5811 : q ≤ b ∧ ∀ y ∈ O, ∀ i k, aux_sym_2962.complexEventuallyNhdsDef_25 D (G · i k) y ∧ aux_sym_2962.complexEventuallyNhdsDef_25 D (G' · k i) y
  inv : ∀ γ ∈ D.aux_sym_5807 M, (aux_sym_10665.aux_sym_364 D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (aux_sym_47 γ y) = aux_sym_10665.aux_sym_364 D γ * G y ∧ G' (aux_sym_47 γ y) * aux_sym_10665.aux_sym_364 D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ aux_sym_6424 D S₀ S₁ y (G y)
  aux_sym_1508 : ∃ Ω : Fin r → aux_sym_5046 q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → aux_sym_3583 D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : aux_sym_3528 D.n q) i k
  aux_sym_7426 : ∃ Γ : aux_sym_5046 q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * aux_sym_9261 D.L ℂ * G y = Γ.map (eval (ψ y))
  aux_sym_8744 : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ aux_sym_9569 b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ aux_sym_9569 b (‖y‖ + ‖ψ y‖)
def AuxNs573 (M : ℕ) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (aux_sym_3583 D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : aux_sym_3583 D.n ℝ → V r) (G : _ → aux_sym_3528 D.n q), ∃ G' S₀ S₁,
    aux_sym_8442 D M θ ζ b O ψ ∧ aux_sym_2504 D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def AuxStruct325 (M : ℕ) (y : V a → aux_sym_3583 D.n ℝ) (T : Fin a → aux_sym_5527 D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (aux_sym_2849 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (aux_sym_2849 1 a) ∧
    ∀ j, T j ∈ D.aux_sym_5807 M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ aux_sym_2849 1 a, y (z + Pi.single j 1) = aux_sym_47 (T j) (y z)
def aux_sym_4347 (N : Fin a → aux_sym_3583 D.n ℚ) (z : V a) : aux_sym_3583 D.n ℂ := ∑ j, z j • aux_sym_135 (aux_sym_8218 (N j))
def auxDef_2385 (R : ℕ) (N : Fin a → aux_sym_3583 D.n ℚ) : Prop := a ≤ R ∧ AuxNs4330 R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def AuxNs11 (e : aux_sym_3583 D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.aux_sym_1065 (w • aux_sym_135 e) x y
def AuxNs2322 {K : Type} [Field K] (e h f : aux_sym_3583 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def aux_sym_5957 (h : aux_sym_3583 D.n ℝ) (l : ℤ) (w : aux_sym_3583 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def aux_sym_10910 (R : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : aux_sym_5046 D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, aux_sym_9078.aux_sym_7418 (1 / R) ((aux_sym_9078.matrixDef_73 P)ᵀ * D.aux_sym_6532 y * aux_sym_9078.matrixDef_73 P) χ
end

def auxDef_13956 : Prop := auxDef_13075 fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), aux_sym_8442 D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (aux_sym_6279 1000 a) → Set.MapsTo g (aux_sym_6279 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, AuxStruct325 M y T ∧ y 0 = y₁ ∧ ∀ z ∈ aux_sym_2849 1 a, y z ∈ O ∧ ψ (y z) = g (aux_sym_2758 z)
def auxDef_6783 : Prop := ∀ (D : AuxStruct54) M R a (y : V a → aux_sym_3583 D.n ℝ) T, AuxStruct92 D R → a ≤ R → AuxStruct325 M y T → ‖y 0‖ ≤ R → ∃ N, auxDef_2385 (A 1 R) N ∧
  (∀ j, aux_sym_10665.aux_sym_364 D (T j) = D.e2 (aux_sym_135 (aux_sym_8218 (N j))) ∧ aux_sym_4990 (A 1 R) (T j)) ∧ ∀ z ∈ aux_sym_2849 (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def auxDef_2938 : Prop := ∀ (D : AuxStruct54) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.aux_sym_1065 (w • aux_sym_135 e) x y) → AuxNs11 e
def auxDef_10920 : Prop := ∀ (D : AuxStruct54) M R R' a q (y : V a → aux_sym_3583 D.n ℝ) T N (G : _ → aux_sym_3528 D.n q) G' S₀ S₁, AuxStruct92 D R → AuxStruct325 M y T → ‖y 0‖ ≤ R → auxDef_2385 R N →
  (∀ j, aux_sym_10665.aux_sym_364 D (T j) = D.e2 (aux_sym_135 (aux_sym_8218 (N j)))) → AuxNs462 R' G G' (fun j => aux_sym_10665.aux_sym_364 D (T j)) →
  (∀ z ∈ aux_sym_2849 (3 / 4) a, aux_sym_6424 D S₀ S₁ (y z) (G z)) → (∀ j, AuxNs11 (aux_sym_8218 (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.aux_sym_1065 (aux_sym_4347 N fun j => I * (z j).im) x (y z)
def AuxNs249 : Prop := ∀ (D : AuxStruct54) R e, AuxStruct92 D R → ad D.L ℝ e ^ 3 = 0 → AuxNs11 e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.aux_sym_1065 ((I * t) • aux_sym_135 e) x y →
  (∀ v, aux_sym_228 D y (D.pm y *ᵥ D.e2 ((I * t) • aux_sym_135 e) *ᵥ v) ≤ R * aux_sym_228 D x v) ∧ t ^ 2 * aux_sym_228 D y (aux_sym_135 e) ≤ A 1 R
def AuxNs238 : Prop := ∀ (D : AuxStruct54) (R : ℕ) (e h f y : aux_sym_3583 D.n ℝ) (t : ℝ), aux_sym_6058 R → aux_sym_270 D.L R → y ∈ aux_sym_8060 D.L → AuxNs2322 e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, aux_sym_228 D y (D.pm y *ᵥ D.e2 ((I * t) • aux_sym_135 e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, aux_sym_5957 h l w → aux_sym_228 D y (aux_sym_135 w) * (1 + t) ^ l ≤ aux_sym_8248 4 R * ‖w‖ ^ 2
def aux_sym_4730 : Prop := ∀ (D : AuxStruct54) (e h f : aux_sym_3583 D.n ℝ), AuxNs2322 e h f → AuxNs11 e → ∀ x ∈ D.X, ∃ w₁ w₂, aux_sym_5957 h 1 w₁ ∧ aux_sym_5957 h 2 w₂ ∧
  ∀ u y, aux_sym_5957 h 2 u → D.aux_sym_1065 (I • aux_sym_135 u) x y → aux_sym_6671.N.aux_sym_5344 D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def sumDef_87 : Prop := ∀ (D : AuxStruct54) R a (N : Fin a → aux_sym_3583 D.n ℚ), aux_sym_6058 R → aux_sym_270 D.L R → auxDef_2385 R N → (∀ j, AuxNs11 (aux_sym_8218 (N j))) →
  ∃ (h f : Fin a → aux_sym_3583 D.n ℚ) (P : aux_sym_5046 D.n ℤ) (l : Fin a → Fin D.n → ℤ), AuxNs4330 (A 1 R) (Matrix.of h) ∧ AuxNs4330 (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, AuxNs2322 (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, aux_sym_5957 (aux_sym_8218 (h k)) 2 (aux_sym_8218 (N j))) ∧ (∀ j, aux_sym_5957 (aux_sym_8218 (h k)) 0 (aux_sym_8218 (h j))) ∧
        ∀ i, aux_sym_5957 (aux_sym_8218 (h k)) (l k i) (aux_sym_8218 (aux_sym_7755 (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def auxDef_13518 : Prop := ∀ (D : AuxStruct54) R a (N : Fin a → aux_sym_3583 D.n ℚ), AuxStruct92 D R → auxDef_2385 R N → (∀ j, AuxNs11 (aux_sym_8218 (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.aux_sym_1065 (aux_sym_4347 N fun j => I * t j) x y → aux_sym_10910 (A 3 R) y
def auxDef_11804 : Prop := ∀ n R (Q : aux_sym_5046 n ℝ) (U : aux_sym_5046 n ℤ) χ χ', aux_sym_6058 R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → aux_sym_9078.aux_sym_7418 (1 / R) Q χ →
  aux_sym_9078.aux_sym_7418 (1 / R) ((aux_sym_9078.matrixDef_73 U)ᵀ * Q * aux_sym_9078.matrixDef_73 U) χ' → ∀ i j, |U i j| ≤ A 1 R
def auxDef_13361 : Prop := auxDef_13075 fun D M _ _ θ => ∀ R 𝔉 c P, aux_sym_6058 R → D.n ≤ R → aux_sym_4990 R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 M, 𝔉 (aux_sym_47 γ y) ∧ aux_sym_10910 R (aux_sym_47 γ y)) → aux_sym_4729.F.complexDistFinsetDef_2 D θ 𝔉 c → aux_sym_4729.F.complexDistFinsetDef_2 D θ (D.aux_sym_22 P (1 / R)) fun δ e => A 3 R * c δ e
def eventuallyDef_6 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → aux_sym_3583 D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → aux_sym_3528 D.n q) S₀ S₁, aux_sym_6058 b → D.n ≤ b → AuxStruct325 M y T → AnalyticOnNhd ℂ g (aux_sym_8115 a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (aux_sym_8115 a)) →
  (∀ z ∈ aux_sym_8115 a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ aux_sym_6424 D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  continuousCardListDef (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  aux_sym_4729.F.complexDistFinsetDef_2 D θ (· ∈ y '' aux_sym_8115 a) fun δ e => aux_sym_8248 (D.n ^ 2 + 40) (δ + e + b)
def auxDef_6280 : Prop := auxDef_13075 fun D M _ _ θ => ∀ s (ζ : V s) F b, AuxNs4220 ζ F → AuxStruct92 D b → AuxNs573 D M θ ζ b →
  ∀ P, aux_sym_4990 b P → aux_sym_4729.F.complexDistFinsetDef_2 D θ (D.aux_sym_22 P (1 / b)) (aux_decl_357 D.n (aux_sym_17 (aux_sym_8270 F) b))
def auxDef_12162 : Prop := ∀ (D : AuxStruct54) (K : aux_sym_2962.AuxStruct76 D) M b k r (θ : aux_sym_3583 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), aux_sym_6058 b → aux_sym_270 D.L b → aux_sym_2949 D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.AuxStruct153 M k (θ · i)) →
  (∀ j f, D.AuxStruct153 M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ aux_sym_9569 b ‖y‖ ∧ 1 ≤ aux_sym_9569 b ‖y‖ * ‖θ y‖) → let W := aux_sym_2902.aux_decl_357 K.toAuxStruct68 fun i x => θ x (J i)
  D.AuxStruct153 M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → aux_sym_3528 D.n q), ∃ G' S₀ S₁, aux_sym_2504 D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def auxDef_6731 : Prop := ∀ (D : AuxStruct54) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → aux_sym_3528 D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), aux_sym_6058 b → M ∣ M' → O' ⊆ O → aux_sym_2504 D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, aux_sym_2962.complexEventuallyNhdsDef_25 D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ aux_sym_9569 b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → aux_sym_2504 D M' b' O' ψ' G G' S₀ S₁
def auxDef_12761 : Prop := ∀ D : AuxStruct54, ∃ K, ∀ᶠ b in atTop, AuxStruct92 D b ∧ aux_sym_2949 D K b
def auxDef_4933 : Prop := auxDef_13075 fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, AuxNs573 D M θ ζ b
def auxDef_9119 : Prop := auxDef_6280 → auxDef_3632 → auxDef_12761 → auxDef_4933 → aux_sym_6671.auxDef_12687 → aux_sym_6671.auxDef_1901 → auxDef_2017
def auxDef_4500 (F : ℕ → ℕ) : Prop := ∀ D R b, aux_sym_2788 D R → F R ≤ b → AuxStruct92 D b ∧ ∃ K : aux_sym_2962.AuxStruct76 D, auxDef_6426 ℂ b K.B ∧ aux_sym_2949 D K b
def complexDef_412 (F : ℕ → ℕ) : Prop := auxDef_3007 fun D C M R => ∃ ζ : ℂ, aux_sym_1701 (F R) ζ ∧ ∀ b, F R ≤ b → AuxNs573 D M (C.θ M) ![ζ] b

end aux_sym_4729.AuxNs475
