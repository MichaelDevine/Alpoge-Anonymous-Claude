import Proofs.Polynomial.PolyMatrixDetDefs3

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace aux_sym_5167.AuxNs5692

def AuxNs366 (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], AuxNs1192 L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : AuxNs1192 L e n) (v : AbsoluteValue L ℝ),
    AuxNs5212 v → (∃ t : L, 1 < v t) → P L e n Z v

def AuxNs2278 : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def polyFinsetEvalDef_5 (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T aux_sym_8494 : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ aux_sym_8494, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def complexDef_466 : Prop := polyFinsetEvalDef_5 ℂ
def AuxNs324 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], polyFinsetEvalDef_5 k

def AuxNs417 : Prop := AuxNs366 fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.aux_sym_8048 v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.aux_decl_226 v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.auxDef_1921 v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.aux_sym_8048 v z s) ∧
  v ((taylor z Z.f).coeff (Z.auxDef_1921 v z s + 1)) * s ^ Z.auxDef_1921 v z s = Z.aux_sym_8048 v z s ∧
  v ((derivative Z.f).eval z) = Z.aux_sym_8048 v z 0

def AuxNs1675 : Prop := AuxNs366 fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.aux_sym_8048 v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.aux_sym_8048 v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.aux_sym_8048 v (Z.x t) (Z.aux_sym_6 v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.aux_sym_8048 v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def auxDef_10671 : Prop := AuxNs366 fun _ _ _ n _ Z v => (1 < v Z.aux_sym_199 ∨ ∃ aux_sym_6549, Z.AuxNs423 v aux_sym_6549) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.aux_decl_226 v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.aux_sym_199 → ∃ k, s k < Z.aux_sym_6 v (b k)) ∧
    ∀ aux_sym_6549, Z.AuxNs423 v aux_sym_6549 → aux_sym_6549 (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - aux_sym_6549 (b k)| < ε

def AuxNs471 : Prop := AuxNs366 fun _ _ _ n _ Z v => ∀ aux_sym_6549, Z.AuxNs423 v aux_sym_6549 →
  (∀ a b, v (Z.x a - Z.x b) ≤ aux_sym_6549 a → aux_sym_6549 b = aux_sym_6549 a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ aux_sym_6549 (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < aux_sym_6549 a₀ → (∀ a j, aux_sym_6549 a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < aux_sym_6549 a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < aux_sym_6549 a → v (Z.x a - Z.x b) = Z.aux_sym_6 v a) ∧
    ∀ a, v (Z.aux_sym_199 - 1) ≤ (Z.aux_sym_6 v a / aux_sym_6549 a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), AuxNs5212 v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (aux_sym_270 v B r κ ↔ ∀ β, auxDef_8738 v B β → v (∑ p, r p * β p) ≤ κ)

def zmodSumDef_5 : Prop := AuxNs366 fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ aux_sym_270 v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def AuxNs419 : Prop := AuxNs366 fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → aux_sym_270 v Z.x r M →
  (∀ s < Z.aux_sym_6 v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ aux_decl_45 v Z.x z = s ∧
    v (aux_sym_308 Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def AuxNs253 : Prop := AuxNs366 fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → aux_sym_308 Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => aux_sym_308 Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.AuxNs332 g β → g.degree < e → ∑ p, Z.zmodDef_259 r p * Z.ext g β p = 0

def Lift : Prop := AuxNs366 fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  aux_decl_45 v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * aux_decl_45 v Z.x z ∧
  (aux_decl_45 v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * aux_decl_45 v Z.x z →
    Z.aux_decl_226 v z (aux_decl_45 v Z.x z) = aux_decl_45 v Z.B (Z.f.eval z))

def auxDef_14264 : Prop := AuxNs366 fun _ _ _ _ _ Z v => ∀ r M a s', Z.aux_sym_7087 v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.aux_decl_226 v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def auxDef_9813 : Prop := AuxNs366 fun _ _ _ _ _ Z v => ∀ r M aux_sym_6549, Z.aux_sym_7087 v r M → Z.AuxNs423 v aux_sym_6549 → ∀ a, ¬ Z.Top v r M a (aux_sym_6549 a)
def AuxNs1162 : Prop := AuxNs366 fun _ _ _ _ _ Z v => ∀ r M aux_sym_6549, Z.aux_sym_7087 v r M → Z.AuxNs423 v aux_sym_6549 →
  (∀ a, ¬ Z.Top v r M a (aux_sym_6549 a)) → ∀ a s, s < aux_sym_6549 a → ¬ Z.Top v r M a s
def sumDef_2 : Prop := AuxNs366 fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → aux_sym_270 v Z.B (Z.zmodDef_259 r) κ →
  aux_sym_270 v Z.x r κ

def matrixDetDef : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def polyMatrixDetDef_2 : Prop := AuxNs366 fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.AuxNs332 (g i) (β i) ∧ (g i).degree < e ∧ auxDef_8738 v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.aux_sym_199 ≤ v (Z.aux_sym_199 - 1) * ∏ j, Z.aux_sym_3679 v j

def polyZmodCoeffDef : Prop := AuxNs366 fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.AuxNs332 (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ auxDef_8738 v Z.B (Z.ext (g i) (β i))) →
  v (polyMatrixDetDef_7 Z.f g) ≤ v (Z.aux_sym_199 - 1) * Z.bound v

def auxDef_101 : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : AuxNs4840 L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), AuxNs5212 v → Z.AuxNs2807 v →
  (∀ i, Z.AuxNs332 (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (polyMatrixDetDef_7 Z.f g) ≤ v (Z.aux_sym_199 - 1)

def AuxNs20 : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def auxDef_1214 : Prop := AuxNs366 fun _ _ e n _ Z v => ∀ p ∈ auxDef_10059 e n,
  Z.bound v * v (Z.aux_decl_691 p.2) * Z.aux_sym_5421 v p ≤ 1 ∧ (Z.bound v * v (Z.aux_decl_691 p.2) * Z.aux_sym_5421 v p = 1 → Z.AuxNs458 v p.2)

def auxDef_67 : Prop := AuxNs366 fun _ _ e n _ Z v => ∀ q W, Z.aux_sym_9762 v q W → ∀ p ∈ auxDef_10059 e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.auxDef_2282 v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def aux_sym_318 : Prop := AuxNs366 fun _ _ e n _ Z v => ∀ q W S, Z.aux_sym_9762 v q W → auxDef_10779 e n S →
  W ^ n * v (Z.aux_sym_153 S) ≤ q ^ n ∧ (∀ m, Z.auxDef_2282 v q m → W ^ n * v (Z.aux_sym_153 S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.aux_sym_153 S) * v (Z.x k) ≤ 1

def AuxNs105 : Prop := AuxNs366 fun _ _ e n _ Z v => ∀ q W k, Z.aux_sym_9762 v q W → 1 < v (Z.x k) →
  ∃ p ∈ auxDef_10059 e n, Z.size v W p ≤ q ^ 2

def AuxNs315 : Prop := AuxNs366 fun _ _ e n _ Z v => ∀ q W S k, Z.aux_sym_9762 v q W → auxDef_10779 e n S →
  (W ^ aux_sym_257 e n * v (Z.aux_decl_26 S)) ^ (aux_sym_257 e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (aux_sym_257 e n * (aux_sym_257 e n + 1))

def auxDef_12535 : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, auxDef_10779 e n S

end aux_sym_5167.AuxNs5692
