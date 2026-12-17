import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.Matrix.MatrixPrimeFinset4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric
open aux_sym_10665 (aux_sym_4497 aux_decl_156)
open H (complexNormFinsetDef_15 aux_sym_192 aux_sym_8996)
open aux_sym_298 (AuxStruct68)
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
def auxDef_8013 : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → ∀ Q : aux_sym_5046 n ℝ, Q.PosDef → ∃ (P : aux_sym_5527 n) (χ : Fin n → ℝ), aux_sym_7418 (1 / A 1 R) ((matrixDef_73 P.1)ᵀ * Q * matrixDef_73 P.1) χ
def aux_sym_8085 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, aux_sym_6058 R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → matrixDef_73 Z = P' * B * P → aux_sym_7418 (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def complexDerivDistDef_16 : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), aux_sym_6058 R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : AuxStruct54) (R b : ℕ)
def aux_sym_9652 : Set (aux_sym_3583 D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def aux_sym_68 {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def aux_sym_7169 (α : aux_sym_5046 D.n ℚ) : Prop := D.AuxNs199 D α ∧ AuxNs4330 b α
def complexDef_176 : Prop := aux_sym_6662 b (· ∈ aux_sym_8060 D.L) ∧ aux_sym_6662 b (· ∈ D.X) ∧ aux_sym_6662 b (aux_sym_4497 D) ∧ (aux_sym_6662 b fun p : aux_sym_3583 D.n ℂ × aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => D.aux_sym_1065 p.1 p.2.1 p.2.2) ∧
  (aux_sym_6662 b fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (aux_sym_6662 b fun p : aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.aux_sym_9256 p.1 p.2.1) ∧ aux_sym_6662 b fun p : aux_sym_3583 D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = aux_decl_156 D p.1
def auxDef_7777 : Prop := {z ∈ aux_sym_8060 D.L | N.aux_sym_5344 D z = N.aux_sym_5344 D D.y₀}.ncard ≤ b
def auxDef_8609 : Prop := (∀ y ∈ D.X, ∃ P, D.aux_sym_22 P (1 / b) y) ∧ D.aux_sym_22 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.aux_sym_22 P (1 / R) y → D.aux_sym_22 P' (1 / R) y → aux_sym_4990 b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : aux_sym_5527 D.n → Fin b,
    ∀ P P' y y', D.aux_sym_22 P (1 / R) y → D.aux_sym_22 P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.aux_sym_5807 M
def normDef_15 : Prop := (∀ y ∈ D.X, ‖y‖ * aux_decl_156 D y ≤ b ∧ 1 ≤ aux_sym_68 b y * aux_decl_156 D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, aux_sym_4497 D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def normDef_7 : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x)) ∧ (∀ i j, |D.aux_sym_6532 y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.AuxNs120 D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : aux_sym_3583 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ aux_sym_135 x‖
def AuxStruct76 (c : AuxStruct68 D) : Prop := auxDef_6426 ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (aux_sym_68 b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ aux_sym_68 b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ aux_sym_68 b y * ‖x - y‖
def complexDef_282 : Prop := (∃ c, AuxStruct76 D b c) ∧ ∀ c : AuxStruct68 D, auxDef_6426 ℂ R c.B → AuxStruct76 D b c
def normSumDef_3 : Prop := ∃ e ≤ b, ∃ u : D.aux_sym_5807 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.aux_sym_5807 3, aux_decl_156 D (aux_sym_47 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def complexDistNormDef_9 : Prop := ∀ (β : ℂ → aux_sym_3583 D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def primeFinsetCardDef_3 : Prop := ∃ 𝒮 : Finset (aux_sym_5046 D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : aux_sym_5046 D.n (aux_sym_4504.aux_sym_1633 p)), p.Prime →
  Lie.AuxNs120 D.L a → aux_sym_4504.AuxNs3969 N a → ∃ P ∈ 𝒮, ∃ d α, AuxNs6498.aux_sym_10430 D D d α ∧ aux_sym_4504.AuxNs3969 1 (a⁻¹ * aux_sym_4504.aux_sym_4055 p (α * P))
def auxDef_292 : Prop := ∃ z ∈ aux_sym_9652 D b, auxDef_6426 ℝ b z ∧ D.aux_sym_1508 (D.aux_decl_364 z) = ⊥
def normDef_16 : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ aux_sym_9652 D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, aux_sym_7169 D ((b * Q) ^ b) α ∧ ‖y - aux_sym_192 D α x‖ ≤ 1 / Q
variable {D}
structure aux_sym_8737 (a : D.AuxNs3719) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = aux_sym_9652 D ρ
  aux_sym_8744 : ∃ π : Fin 5 → aux_sym_5046 D.n ℚ, (∀ i, AuxNs4330 b (π i)) ∧ (∀ j, π 4 *ᵥ aux_sym_7755 (a.N j) = aux_sym_7755 (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.AuxNs199 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure aux_sym_10149 (a : D.AuxNs3719) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.aux_sym_1065 (a.aux_sym_4347 z) x y ∧ ‖y‖ ≤ aux_sym_68 b z ∧
    ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ≤ aux_sym_68 b z ∧ 1 ≤ aux_sym_68 b z * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_47 γ y ∈ a.set → ‖aux_sym_47 γ y‖ ≤ b * (1 + ‖y‖)
  aux_sym_2728 : ∃ α, aux_sym_7169 D b α ∧ ∀ y ∈ a.set, ‖aux_sym_192 D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, aux_sym_1701 R (ν j)) → ∃ α, aux_sym_7169 D b α ∧ ∀ z x y, D.aux_sym_1065 (a.aux_sym_4347 z) x y → D.aux_sym_1065 (a.aux_sym_4347 fun j => z j + ν j) x (aux_sym_192 D α y)
variable (D)
def auxDef_5549 : Prop := ∀ y, aux_sym_6687 D R y → ∃ a : D.AuxNs3719, aux_sym_8737 b a ∧ y ∈ a.set
def normDef_28 : Prop := ∀ y, aux_sym_6687 D R y → ∀ γ, auxDef_4889 D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖aux_sym_47 γ y‖)
def auxDef_8918 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ a : D.AuxNs3719, aux_sym_8737 b a ∧ aux_sym_47 γ y ∈ a.set
def auxDef_8978 : Prop := ∀ a : D.AuxNs3719, aux_sym_8737 R a → aux_sym_10149 R b a
def normDef_14 : Prop := ∀ k f (s : ℝ), D.AuxStruct153 3 k f → (∀ y ∈ aux_sym_9652 D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * aux_sym_68 b y ^ (k + 1)
def normDef_17 : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.AuxStruct153 3 k f → ∀ x ∈ aux_sym_9652 D R,
  (∀ α, aux_sym_7169 D b α → ‖aux_sym_192 D α x - x‖ ≤ 1 / R → ‖f (aux_sym_192 D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * aux_sym_68 b y
def normExpDef : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.AuxNs3719), aux_sym_8737 R a → D.AuxStruct153 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * aux_sym_68 R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y →
    ∃ α, aux_sym_7169 D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (aux_sym_192 D α y)‖
variable {D} (C : D.AuxNs171)
abbrev aux_sym_7311 : aux_sym_3583 D.n ℝ → ℝ := complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3)
def mvpolyComplexNormDef_14 : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ aux_sym_9652 D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ aux_sym_9652 D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def normDef_39 : Prop := ∀ α, aux_sym_7169 D R α → ∀ k ≤ R, aux_sym_2962.AuxStruct50 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (aux_sym_192 D α y)‖ ^ 2 * aux_decl_156 D (aux_sym_192 D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k)
def auxDef_7349 : Prop := ∀ α, aux_sym_7169 D R α → ∀ y ∈ D.X, (aux_sym_7311 C (aux_sym_192 D α y) / b) ^ b ≤ aux_sym_7311 C y
def normDef_40 : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ aux_sym_68 b y ∧ 1 ≤ aux_sym_68 b y * ‖C.θ 3 y‖
def normExpDef_6 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ a : D.AuxNs3719, aux_sym_8737 b a ∧ aux_sym_47 γ y ∈ a.set ∧ aux_sym_7311 C y ≤ b * Real.exp (-(‖aux_sym_47 γ y‖ / b))
def normExpDef_3 : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ aux_sym_7311 C y
def detComplexDerivDef_4 : Prop := ∀ c : AuxStruct68 D, auxDef_6426 ℂ R c.B → ∀ x ∈ aux_sym_9652 D R, ∀ t i₀, aux_sym_4497 D t → (∀ i, ‖aux_sym_9078.F.aux_sym_138 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (aux_sym_7311 C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => aux_sym_9078.F.aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def normExpDef_2 : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ aux_sym_7311 C y → ∃ γ ∈ D.aux_sym_5807 3, ‖aux_sym_47 γ y‖ ≤ b * (1 + Y)
def normDef_13 : Prop := ∀ k, (∀ i, D.AuxStruct153 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3,
  aux_sym_7311 C y * ((1 + ‖aux_sym_47 γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * aux_decl_156 D y ^ k)) ^ R ≤ b
def auxDef_9874 : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, aux_sym_8996 D q α ∧ aux_sym_7311 C y ≤ b * aux_sym_7311 C (aux_sym_192 D α y) ^ m
def detComplexDerivDef_7 : Prop := ∀ c : AuxStruct68 D, auxDef_6426 ℂ R c.B → ∀ x ∈ aux_sym_9652 D R, ∀ t r, aux_sym_4497 D t → r = (aux_sym_7311 C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖aux_sym_9078.F.aux_sym_138 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => aux_sym_9078.F.aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖aux_sym_9078.F.aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => aux_sym_9078.F.aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def AuxNs1431 (P : AuxStruct54 → ℕ → ℕ → Prop) : Prop := ∀ D R b, aux_sym_2788 D R → F R ≤ b → P D R b
def auxDef_3007 (P : ∀ {D : AuxStruct54}, ℕ → ℕ → D.AuxNs171 → Prop) : Prop := AuxNs1431 F fun D R b => P R b (S.C D)
def auxDef_11151 := AuxNs1431 F fun D _ => complexDef_176 D
def aux_sym_3416 := AuxNs1431 F fun D _ => auxDef_7777 D
def auxDef_13782 := AuxNs1431 F auxDef_8609
def auxDef_3535 := AuxNs1431 F fun D _ => normDef_7 D
def aux_sym_2153 := AuxNs1431 F fun D R b => AuxNs3778 D R b
def auxDef_764 := AuxNs1431 F auxDef_5549
def auxDef_11655 := AuxNs1431 F normDef_28
def auxDef_10560 := AuxNs1431 F fun D _ => normDef_15 D
def auxDef_11976 := AuxNs1431 F complexDef_282
def auxDef_11439 := AuxNs1431 F fun D _ => normSumDef_3 D
def auxDef_8825 := AuxNs1431 F fun D _ => complexDistNormDef_9 D
def auxDef_8557 := AuxNs1431 F fun D _ => primeFinsetCardDef_3 D
def aux_sym_3590 := AuxNs1431 F fun D _ => auxDef_292 D
def aux_sym_10033 := AuxNs1431 F normDef_16
def AuxNs1785 := AuxNs1431 F fun D _ => auxDef_8918 D
def aux_sym_2962 := AuxNs1431 F auxDef_8978
def auxDef_2474 := AuxNs1431 F fun D _ => normDef_14 D
def auxDef_2806 := AuxNs1431 F normDef_17
def auxDef_388 := AuxNs1431 F normExpDef
def auxDef_10406 := auxDef_3007 F S mvpolyComplexNormDef_14
def aux_sym_7685 := auxDef_3007 F S normDef_39
def auxDef_260 := auxDef_3007 F S auxDef_7349
def aux_sym_3030 := auxDef_3007 F S fun _ => normDef_40
def AuxStruct134 := auxDef_3007 F S fun _ => normExpDef_6
def aux_sym_2277 := auxDef_3007 F S fun _ => normExpDef_3
def auxDef_6107 := auxDef_3007 F S detComplexDerivDef_4
def aux_sym_9774 := auxDef_3007 F S fun _ => normExpDef_2
def auxDef_1268 := auxDef_3007 F S normDef_13
def auxDef_5346 := auxDef_3007 F S auxDef_9874
def auxDef_9166 := auxDef_3007 F S detComplexDerivDef_7
theorem AuxNs1431.up {F F' P} (h : AuxNs1431 F P) (l : ∀ R, F R ≤ F' R) : AuxNs1431 F' P := fun D R b s k => h D R b s ((l R).trans k)

end aux_sym_4729.aux_sym_3388
