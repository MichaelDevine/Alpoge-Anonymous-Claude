import Proofs.NumberField.NumberFieldRingHomZmod4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

structure AuxNs218 (A : AuxStruct6) (n : ℕ) where
  c₀ : ℝ
  aux_sym_8186 : AuxNs263 A c₀
  W : Finset A.aux_sym_7730
  pmin : ℕ
  aux_sym_8911 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ aux_sym_8911
  lam : ℝ≥0
  κ : ℝ
  fld_2906 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, matrixZmodNnrealDef_2 (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, AuxNs4129 (ζ P.1) (ξ P.1) κ lam
  aux_sym_4644 : ℕ
  aux_sym_9049 : ℝ
  η : ℝ
  one_le : 1 ≤ aux_sym_4644
  fld_2681 : 0 < η

def aux_sym_198 {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def AuxNs3403 {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def aux_sym_7624 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := AuxNs3403 φ ∧ ∀ α v, aux_sym_198 w' α v = aux_sym_198 w α (φ v)
def auxDef_653 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev aux_sym_7357 (A : AuxStruct6) (n : ℕ) (P : A.aux_sym_7730) (𝒜 : Type) : Type := 𝒜 → aux_sym_1797 → ZMod ((P.1 : ℕ) ^ n)
def AuxNs6901 {A : AuxStruct6} {𝒜 σ : Type} (P : A.aux_sym_7730) (w : σ → 𝒜 → A.AuxStruct4) : Prop :=
  AuxNs564 (Matrix.of fun α l => P.2 (w α l))

namespace AuxNs218
variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n)
def card : ℝ := S.W.card / A.dim
def AuxNs1402 (y : A.M.F) : Prop := A.AuxNs12 S.aux_sym_4644 S.aux_sym_9049 y
def aux_sym_9945 : ℝ := 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2
def aux_sym_5341 : ℝ := 12 * (S.aux_sym_9049 + S.aux_sym_9945) / S.η
def aux_sym_79 : ℝ := √(8 * S.aux_sym_4644 * S.η)
def aux_sym_2300 (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.aux_sym_8911))
def AuxNs6603 (m : ℝ) (q : A.aux_sym_7730 → Prop) : Prop :=
  ∃ B : Finset A.aux_sym_7730, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def aux_sym_283 (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (P : A.aux_sym_7730) (E : aux_sym_7357 A n P 𝒜) : (A.aux_sym_81 P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def AuxStruct302 (Z : 𝒜 → auxDef_263) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) Z E p
def AuxNs4076 (P : A.aux_sym_7730) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  AuxNs6901 P w ∧ ∀ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) Z E p →
      dist (A.auxDef_6224 P y) (S.aux_sym_283 w a P E) ≤ e
def AuxNs5071 (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => S.AuxNs4076 P Z w a y e p
def auxDef_200 (I : Finset aux_sym_247) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ (Γ : Type) (E : aux_sym_1797 → Γ) (x : (A.aux_sym_81 P).M.F), Indep E (aux_sym_1256.aux_sym_9859 I) ∧
    (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • x = x) ∧ (∀ g : aux_sym_4202, Indep (aux_decl_574 g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.auxDef_6224 P y) x ≤ e
def auxDef_12039 (F : 𝒜 → auxDef_263) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∀ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.aux_sym_81 P).M.F, (∀ h : aux_sym_4202, (∀ α, aux_decl_574 h (E α) = E α) → h • x = x) ∧ dist (A.auxDef_6224 P y) x ≤ e
def aux_sym_311 (I : Finset aux_sym_247) (F : 𝒜 → auxDef_263) (g : aux_sym_4202) (p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => aux_decl_574 g (E α) ω) (aux_sym_1256.aux_sym_9859 I)
structure AuxNs215 (I : Finset aux_sym_247) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → aux_sym_4202) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.AuxNs1402 y → S.AuxNs1402 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : aux_sym_4202) (y : A.M.F), E.AuxNs96.auxDef_12172 I g → S.AuxNs1402 y → Φ y - a' * aux_sym_2804 y.aux_sym_2728 ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.AuxNs1402 y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * aux_sym_2804 y.aux_sym_2728 + a₁ * ε
end AuxNs218

variable {A : AuxStruct6} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def aux_decl_973 (S : AuxNs218 A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * aux_decl_156 σ n S.κ x y * b y
def aux_sym_1573 (S : AuxNs218 A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end aux_sym_5167.aux_sym_10058.AuxNs4887
