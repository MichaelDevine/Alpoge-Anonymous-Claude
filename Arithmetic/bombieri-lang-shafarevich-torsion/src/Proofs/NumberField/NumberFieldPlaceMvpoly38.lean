import Proofs.WittVector.WittNumberFieldPlaceDefs3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_7037 aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def matrixDef_226 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def matrixDef_245 (κ : AuxNs38 ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def placeMatrixDetDef_4 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → auxDef_12480 w x v

def placeMatrixDetDef_7 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = matrixDef_226 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (matrixDef_226 x V l b) + 2 * aux_sym_7889 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * aux_sym_7889 F)

def placeFinrankLogDef_5 (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
    (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (aux_sym_6518 w).auxDef_3529 W ∧ (aux_sym_6518 w).real = true ∧ (aux_sym_6518 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(aux_sym_6518 w).e l)) ≤ 1 ∧ w (u true ^ ((aux_sym_6518 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).auxDef_3529 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (aux_sym_6518 w).aux_sym_308 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).aux_sym_308 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def AuxNs2603 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.AuxNs32 g → s + r ≤ g →
  aux_sym_6738 𝓛 c x V A → ∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def AuxNs5225 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
  (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S → placeMatrixDetDef_4 x (fun w => matrixDef_245 (κ₁ w) (u false)) S

def numberFieldPlaceMatrixDef_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  placeMatrixDetDef_4 x Φ S → ¬ numberFieldPlaceMatrixDef_11 x V (J / k) →
  ∃ ν L, placeMatrixDetDef_7 x V Φ ν L ∧ ∀ a, J / k < L a

def AuxNs5585 : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → AuxNs38 (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).auxDef_3529 W) ∧
      ∀ κ' : AuxNs38 (Fin s ⊕ Fin r), κ'.auxDef_3529 W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def numberFieldDef_208 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * aux_sym_7889 F ≤ J

def numberFieldPlaceMatrixDef_18 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → AuxNs38 (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.AuxNs32 g → aux_sym_6738 𝓛 c x V A → G g * (aux_decl_136 c + aux_sym_7889 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ numberFieldPlaceMatrixDef_11 x V (J / k) → (∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S → placeMatrixDetDef_7 x V (fun w => matrixDef_245 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : aux_sym_3711 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.AuxNs4519 W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : AuxNs117 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.AuxNs1035 z D W T e (G g) ∧ P.AuxNs220 z (· ≠ 0) ∧
      P.auxDef_273 z (ht · ≤ G g * J) ∧ (∀ i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.aux_sym_201 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.aux_sym_201 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (z.β j) a b

def AuxNs984 : Prop := numberFieldPlaceMatrixDef_28 → numberFieldPlaceMatrixDef_30
def auxDef_7511 : Prop := auxDef_8382 → numberFieldDef_208
def auxDef_4891 : Prop := auxDef_8382 → AuxNs3435 → numberFieldSumDef_3 (aux_sym_217 0 1) → matrixDef_112 →
  AuxNs277 → AuxNs5585 → numberFieldPlaceMatrixDef_18 (aux_sym_217 0 2)

end aux_sym_5167.AuxNs1036
