import Proofs.NumberField.NumberFieldMvpolyFinrank48
import Proofs.NumberField.NumberFieldMvpolyPoly33
import Proofs.NumberField.NumberFieldPlaceMvpoly21
import Proofs.NumberField.NumberFieldFinrankLog6

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht aux_sym_8097)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def auxDef_13735 : Prop := mvpolyFinsetAevalDef_14 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def mvpolyMatrixSumDef_7 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, aux_sym_636 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def auxDef_1953 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  auxDef_13735 𝓛 c a → ∃ v, mvpolyMatrixSumDef_7 𝓛 c a v

def AuxNs3399 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  mvpolyFinsetAevalDef_14 T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def numberFieldDef_146 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.AuxNs32 g → auxDef_13735 𝓛 c a → mvpolyDef_257 g h (a ∘ 𝓛.e) → ∃ (h_step_9654 : AuxNs455 (Fin d) 0) (c' : h_step_9654.γ → k),
    h_step_9654.AuxNs32 ((g + 2) ^ (d + 3)) ∧ auxDef_13735 h_step_9654 c' a ∧ h_step_9654.s + 1 = 𝓛.s ∧ aux_decl_136 c' ≤ aux_decl_136 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def numberFieldSumDef_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.AuxNs32 g → auxDef_13735 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * aux_decl_136 c

def mvpolyMatrixDef_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.AuxNs32 g → auxDef_13735 𝓛 c a →
  mvpolyMatrixSumDef_7 𝓛 c a v → (∀ i, aux_sym_388 g (ξ i)) → mvpolyDef_257 (G g) (G g * aux_decl_136 c) (a ∘ 𝓛.e) ∨ mvpolyPowerSeriesMatrixDef_3 ξ a v

def mvpolyMatrixAevalDef_5 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.AuxNs32 g →
  auxDef_13735 𝓛 c a → mvpolyMatrixSumDef_7 𝓛 c a v → (∀ i, aux_sym_388 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (h_step_9654 : AuxNs455 (Fin 𝓛.s) r) (c' : h_step_9654.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ h_step_9654.s = 𝓛.s ∧ h_step_9654.AuxNs32 (2 * g + 1) ∧
    aux_decl_136 c' = aux_decl_136 c ∧ aux_sym_6738 h_step_9654 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, aux_sym_388 e P ∧ x l = aeval a P

def numberFieldMvpolyFinrankDef_15 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (aux_sym_10132 k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), aux_sym_388 e P → ht (aeval (aux_sym_10132 k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def matrixDef_47 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → matrixDetLogDef (x ∘ f) (V.submatrix id f) g → matrixDetLogDef x V g'

def AuxNs1516 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.AuxNs32 (2 ^ 2 ^ L) →
  auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ 2 ^ auxDef_7008 d n L) k) ≤ ht x₀ →
  mvpolyDef_257 (2 ^ 2 ^ auxDef_7008 d n L) (ht x₀ / (Q + 1)) (aux_sym_10132 k d x₀ ∘ 𝓛.e)

def aux_sym_37 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => aux_sym_217 d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ auxDef_7008 d n L + 1) ^ d * aux_sym_37 d n s (auxDef_7008 d n L + d + 3) + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L

def auxDef_3674 (d n : ℕ) : ℕ := 2 * aux_sym_37 d n d (d + n + 2)
def auxDef_7309 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => auxDef_7008 d n L + d + 3)^[d] (d + n + 2)

def auxDef_11361 : Prop := AuxNs279.AuxNs200 → numberFieldDef_146
def AuxNs698 : Prop := ∀ b G G', AuxNs391.AuxNs57 b G G' → AuxNs5666.AuxNs1919 G → AuxNs5243 b G → numberFieldSumDef_4 b G'
def AuxNs2744 : Prop := AuxNs3399 → ∀ b G G', AuxNs391.AuxNs57 b G G' → numberFieldSumDef_3 G → AuxNs5243 b G →
  mvpolyMatrixDef_3 b G'
def AuxNs4864 : Prop := numberFieldDef_42 → auxDef_8382 → auxDef_1953 → (∀ d, mvpolyMatrixDef_3 d (aux_sym_217 d 3)) → mvpolyMatrixAevalDef_5 →
  numberFieldMvpolyFinrankDef_15 → matrixDef_47 → AuxNs276 → auxDef_12697 → AuxNs1516
def AuxNs4548 : Prop := numberFieldDef_42 → numberFieldDef_146 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d 3)) → numberFieldMvpolyFinrankDef_15 → AuxNs1516 →
  ∀ d n : ℕ, AuxNs3189 d n (auxDef_3674 d n) (auxDef_7309 d n)
def auxDef_3511 : Prop := auxDef_8382 → ∀ d n : ℕ,
  auxDef_3674 d n ≤ aux_sym_8097 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  auxDef_7309 d n ≤ aux_sym_8097 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end aux_sym_5167.AuxNs108
