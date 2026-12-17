import Proofs.Galois.GaloisMatrixTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open Matrix Module
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 AuxNs1714 aux_sym_7418)
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open aux_sym_3620 (aux_sym_6058)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_655 : Prop := (∀ x, x ∈ aux_sym_6885 ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : aux_sym_6885), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : aux_sym_6885), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : aux_sym_6885), a • x = b → a ∣ b) ∧ ∀ x : aux_sym_6885, (∀ n, IsUnit (x.1 n)) → IsUnit x
def aux_sym_8266 : Prop := AuxNs21 fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, aux_sym_305 (Hom L L' Δ)) ∧ AuxNs4167 L L ∧
  (AuxNs4167 L L' → AuxNs4167 L' L ∧ (∀ L₁ : aux_sym_10109 Γ ι, AuxNs4167 L₁ L → AuxNs4167 L₁ L') ∧ ∀ χ, aux_sym_7951 χ L' → aux_sym_7951 χ L) ∧
  (∀ (L₁ : aux_sym_10109 Γ ι) (L₁' : aux_sym_10109 Γ κ), AuxNs4167 L₁ L → AuxNs4167 L₁' L' → AuxNs4167 (L₁.aux_sym_39 L₁') (L.aux_sym_39 L')) ∧
  ∀ χ E E', AuxNs262 χ L E → AuxNs262 χ L' E' → AuxNs262 χ (L.aux_sym_39 L') (fromBlocks E 0 0 E')
def AuxNs4434 : Prop := AuxNs21 fun L L' => (AuxNs4167 L L' → aux_sym_5787 L' L' → aux_sym_5787 L L) ∧
  (aux_sym_5787 L L → aux_sym_5787 L L' → aux_sym_5787 L' L → aux_sym_5787 L' L' → aux_sym_5787 (L.aux_sym_39 L') (L.aux_sym_39 L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (aux_sym_5787 L L → aux_sym_5787 (L.pow μ) (L.pow μ)) ∧ ∀ χ, aux_sym_7951 χ L → aux_sym_7951 χ (L.pow μ)
def auxDef_3765 : Prop := One fun L => ∀ χ E Δ, AuxNs262 χ L E → AuxStruct17 (L.jᵀ * aux_sym_364 ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def auxDef_9628 : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, aux_sym_7951 χ L → aux_sym_5787 L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def zmodDef_197 : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : aux_sym_10109 Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def aux_sym_4376 : Prop := One fun L => ∀ Δ X, aux_sym_142 L Δ X → AuxNs4428 L Δ X
def auxDef_295 : Prop := AuxNs21 fun L L' => ∀ χ X, aux_sym_7951 χ L → aux_sym_7951 χ L' → AuxNs4428 (L.aux_sym_39 L') ⊤ X → AuxNs3319 L L' X
def auxDef_9964 : Prop := One fun L => ∀ χ X, aux_sym_7951 χ L → AuxNs4428 (L.aux_sym_39 L) ⊤ X → AuxNs5902 L X
def auxDef_11570 : Prop := One fun L => ∀ c X, L.j * L.j = -1 → AuxNs4428 (L.aux_sym_39 (L.aux_sym_2528 c)) ⊥ X → AuxNs104 L c X
def auxDef_6731 : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : aux_sym_10109 Γ ι, AuxNs4167 L₁ L → AuxNs199 L L₁ ⊤ X) → Sub L X
def AuxNs5142 : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → aux_sym_7606 L X

def matrixCardDef_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  aux_sym_7418 (1 / (card ι + 1).factorial) ((aux_sym_364 ℝ γ.1)ᵀ * Q * aux_sym_364 ℝ γ.1) w
def matrixCardDef_7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), aux_sym_6058 R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → aux_sym_7418 c Q w → AuxStruct17 Q U → Proj U N →
    aux_sym_270 (aux_sym_9569 12 R N) (U : Set (Matrix ι ι ℤ))
def auxDef_12687 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, aux_sym_7951 χ L → ∃ (γ : GL ι ℤ) (L₁ : aux_sym_10109 Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ AuxNs262 χ L₁ E ∧ aux_sym_7418 (1 / (card ι + 1).factorial) (L₁.jᵀ * aux_sym_364 ℝ E) w
def auxDef_13383 : Prop := AuxNs21 fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, aux_sym_6058 R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → AuxNs262 χ L E → AuxNs262 χ L' E' → aux_sym_7418 c (L.jᵀ * aux_sym_364 ℝ E) w → aux_sym_7418 c (L'.jᵀ * aux_sym_364 ℝ E') w' →
    Proj (Hom (L.aux_sym_39 L') (L.aux_sym_39 L') Δ) N → aux_sym_270 (aux_sym_9569 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def aux_sym_8992 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), aux_sym_6058 R → card ι + card κ ≤ R → aux_sym_270 X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, AuxNs2553 a δ) → ∃ a ∈ U, ∃ δ ≤ aux_sym_9569 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ aux_sym_9569 1 R X ∧ |a' j i| ≤ aux_sym_9569 1 R X
def auxDef_388 : Prop := AuxNs21 fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, aux_sym_6058 R → card ι + card κ ≤ R → aux_sym_7951 χ L → aux_sym_7951 χ L' →
  aux_sym_142 (L.aux_sym_39 L') Δ X → AuxNs199 L L' Δ (aux_sym_9569 16 R X)
def auxDef_11107 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  aux_sym_6058 R → card ι ≤ R → Q.PosDef → AuxStruct17 Q O.toAddSubgroup → aux_sym_270 X (O : Set (Matrix ι ι ℤ)) → Order (aux_sym_9569 2 R X) O
def auxDef_6686 : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, aux_sym_6058 R → card ι ≤ R → aux_sym_7951 χ L → aux_sym_142 L Δ X → aux_sym_83 L Δ (aux_sym_9569 16 R X)
def AuxNs539 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), aux_sym_6058 R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | aux_sym_270 X (O : Set (Matrix ι ι ℤ)) ∧ aux_sym_305 O.toAddSubgroup}.encard ≤ aux_sym_9569 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | aux_sym_2482 X x}.encard ≤ aux_sym_9569 1 R X
def auxDef_3558 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), AuxNs146 Λ P j →
  aux_sym_364 ℝ γ.1 * j₁ = j * aux_sym_364 ℝ γ.1 → AuxNs146 Λ (P * aux_sym_364 ℂ γ.1) j₁
def AuxNs1720 : Prop := (∀ a b c R X Y, aux_sym_6058 R → a < c → b < c → X ≤ aux_sym_9569 b R Y → aux_sym_9569 a R X ≤ aux_sym_9569 c R Y) ∧
  (∀ a R X, aux_sym_6058 R → X ≤ aux_sym_9569 a R X ∧ aux_sym_9569 a (aux_sym_3620.E 1 R) X = aux_sym_9569 (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ aux_sym_9569 1 R X ∧ X ^ n ≤ aux_sym_9569 1 R X ∧ (aux_sym_3620.E 1 R * X * (aux_sym_3620.E 1 R * X)) ^ 2 ≤ aux_sym_9569 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → aux_sym_9569 99 R d ≤ bound g d

def auxDef_12990 : Prop := ∀ h R (k : AuxStruct297) (τ : aux_sym_3628 h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : aux_sym_9078.aux_sym_5458 h) (𝔥 : aux_sym_9078.Lie h), aux_sym_9078.AuxNs143 (1 / aux_sym_9078.N.aux_sym_27 h) (aux_sym_9078.aux_sym_47 γ.1 τ) ∧ aux_sym_9078.aux_sym_7320.auxDef_751 𝔥 (aux_sym_9078.aux_sym_47 γ.1 τ) ∧
    aux_sym_2859.aux_sym_270 (aux_sym_9078.aux_sym_7320.aux_sym_212 𝔥) (aux_sym_9569 16 R (finrank ℚ k))
def auxDef_3761 : Prop := ∀ h R X (τ : aux_sym_3628 h) (U : Submodule ℚ (AuxNs196 h ℚ)), aux_sym_6058 R → 4 * h ≤ R → τ ∈ aux_sym_5808 h →
  (∀ z ∈ U, aux_sym_9078.aux_sym_2941 z ∧ aux_sym_822 τ * aux_sym_9078.toR z = aux_sym_9078.toR z * aux_sym_822 τ) → aux_sym_2859.aux_sym_270 (U : Set (AuxNs196 h ℚ)) (X : ℕ) →
    aux_sym_2859.aux_sym_270 {z | z ∈ U ∧ (aux_sym_822 τ * aux_sym_9078.toR z).trace = 0} (aux_sym_9569 5 R X)
def auxDef_2683 : Prop := ∀ h R X (τ : aux_sym_3628 h) 𝔥, aux_sym_6058 R → 4 * h ≤ R → aux_sym_9078.aux_sym_7320.auxDef_751 𝔥 τ → aux_sym_2859.aux_sym_270 (aux_sym_9078.aux_sym_7320.aux_sym_212 𝔥) (X : ℕ) →
  aux_sym_2859.aux_sym_270 (aux_sym_9078.aux_sym_7320.aux_sym_212 (aux_sym_9078.aux_decl_364 τ)) (aux_sym_9569 9 R X)
def auxDef_3040 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : aux_sym_3628 h) (j : Matrix ι ι ℝ), aux_sym_6058 R → 4 * h ≤ R →
  aux_sym_1505 j τ → τ ∈ aux_sym_5808 h → (∀ γ : aux_sym_9078.aux_sym_5458 h, aux_sym_1505 j (aux_sym_9078.aux_sym_47 γ.1 τ)) ∧ (Core τ X → ∃ N ≤ aux_sym_9569 4 R X,
    Proj (Hom (.matrixDef_266 j) (.matrixDef_266 j) ⊥) N ∧
      Proj (Hom ((aux_sym_10109.matrixDef_266 j).aux_sym_39 (.matrixDef_266 (-aux_sym_822 τ))) ((aux_sym_10109.matrixDef_266 j).aux_sym_39 (.matrixDef_266 (-aux_sym_822 τ))) ⊥) N)
def matrixDef_260 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    aux_sym_364 ℝ a * j = j' * aux_sym_364 ℝ a → ∀ y, y ∈ aux_sym_5093 j ↔ ∃ x ∈ aux_sym_5093 j', y = aux_sym_364 ℚ a' * x * aux_sym_364 ℚ a
def matrixDef_70 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : aux_sym_3628 h) (j : Matrix ι ι ℝ), Sc h R →
  aux_sym_1505 j τ → Core τ X → AuxStruct228 j (aux_sym_9569 24 R X)

def auxDef_727 : Prop := ∀ (k : AuxStruct297) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : aux_sym_10109 (aux_sym_4831 k) ι)
  (L' : aux_sym_10109 (aux_sym_4831 k) κ), aux_sym_7954 k L → aux_sym_7954 k L' → aux_sym_7954 k (L.aux_sym_39 L')
def auxDef_493 : Prop := ∀ (k : AuxStruct297) (ι : Type) [Fintype ι] [DecidableEq ι] (L : aux_sym_10109 (aux_sym_4831 k) ι) c, complexDef_236 c → aux_sym_7954 k L →
  aux_sym_7954 k (L.aux_sym_2528 c)
def auxDef_7068 : Prop := ∀ (k : AuxStruct297) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : aux_sym_10109 (aux_sym_4831 k) ι),
  (∀ L' : aux_sym_10109 (aux_sym_4831 k) κ, AuxNs4167 L' L → aux_sym_7954 k L → aux_sym_7954 k L') ∧ (aux_sym_7954 k L → aux_sym_7954 k (L.pow κ))
def auxDef_5343 : Prop := ∀ (k : AuxStruct297) (ι : Type) [Fintype ι] [DecidableEq ι] (L : aux_sym_10109 (aux_sym_4831 k) ι), aux_sym_7954 k L →
  ∃ τ : aux_sym_3628 (4 * card ι), Over k τ ∧ aux_sym_1505 L.j τ
def auxDef_9620 : Prop := ∀ k₁ k₂ : AuxStruct297, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : AuxStruct297, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : aux_sym_4831 k →* aux_sym_4831 k, complexDef_236 c

def auxDef_12031 : Prop := AuxNs21 fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : AuxStruct297) (r : aux_sym_4831 k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → complexDef_236 c → aux_sym_8606 k r χ L → aux_sym_8606 k r χ L' →
    aux_sym_5787 L L' → aux_sym_5787 L' L → AuxNs118 L L' r c (aux_sym_9569 60 R (finrank ℚ k))

end aux_sym_9716
