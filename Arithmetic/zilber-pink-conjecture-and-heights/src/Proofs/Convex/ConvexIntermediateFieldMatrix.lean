import Proofs.Scheme.SchemeIntermediateFieldNumberField5
import Proofs.Matrix.MatrixLinIndepSubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Lie
open Matrix Complex
variable {n : ℕ} (L : MatrixSumStruct n)

def aux_sym_1028 (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, aux_sym_1028 L R x y ∈ U
def AuxNs120 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def aux_sym_9137 (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def aux_decl_65 (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (aux_sym_9137 L J * (1 - ad L ℝ b ^ 2)).PosDef}
def AuxNs3026 (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def aux_sym_6817 (J b : Fin n → ℝ) : Fin n → ℂ := aux_sym_135 b + I • aux_sym_135 (aux_sym_1028 L ℝ J b)
def aux_sym_1440 (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure AuxStruct153 (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  aux_sym_4253 : ∀ a a', a ≠ a' → aux_sym_1028 L ℝ (c a) (c a') = 0 ∧ aux_sym_1028 L ℝ (c a) (aux_sym_1028 L ℝ (c a') J) = 0
  aux_sym_7837 : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def auxDef_12162 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  AuxStruct153 L J b t c ∧ (b ∈ aux_decl_65 L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, aux_sym_1028 L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def aux_sym_8163 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, Set.BijOn (AuxNs3026 L J) (aux_decl_65 L J) (aux_sym_94 L J) ∧ Convex ℝ (aux_decl_65 L J) ∧
  Bornology.IsBounded (aux_decl_65 L J) ∧ IsClosed (aux_sym_94 L J) ∧ Module.finrank ℝ (pp L J) = 2 * aux_sym_3558 L J ∧
  (∀ J' ∈ aux_sym_94 L J, ∃ Y ∈ pp L J, AuxNs120 L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ aux_decl_65 L J, AuxNs120 L (aux_sym_1440 L (aux_sym_6817 L J b)) ∧ (∀ B, AuxNs564 L J J B → AuxNs564 L J (AuxNs3026 L J b) (aux_sym_1440 L (aux_sym_6817 L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, aux_sym_1028 L ℝ J x ∈ U) → (AuxNs3026 L J b - J ∈ U ↔ b ∈ U)
def AuxNs2224 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, aux_sym_94 D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ aux_decl_65 D.L y,
  D.co y (AuxNs3026 D.L y b) = aux_sym_6817 D.L y b ∧ D.aux_sym_1065 (aux_sym_6817 D.L y b) y (AuxNs3026 D.L y b)
def AuxNs6120 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ b ∈ aux_decl_65 L J, ∀ s (t : Fin s → ℝ) c, AuxStruct153 L J b t c → ∀ B, AuxNs564 L J J B →
  ((aux_sym_1440 L (aux_sym_6817 L J b) * of B)ᴴ * aux_sym_9261 L ℂ * (aux_sym_1440 L (aux_sym_6817 L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ aux_sym_9261 L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * aux_sym_9261 L ℂ * of B).det
def AuxNs3165 : Prop := ∀ n (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K], (aux_sym_8060 L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, AuxNs120 L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive aux_decl_482 (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : aux_decl_482 ϖ 0
  | s (m : ι → ℤ) (i : ι) : aux_decl_482 ϖ m → aux_decl_482 ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def AuxNs153 (v : ι → ℤ) : Prop := ∃ i m, aux_decl_482 A (A i) m ∧ v = Pi.single i 1 - m
def auxDef_4564 (μ : ι → ℤ) : Prop := ∀ v, AuxNs153 A v → |v ⬝ᵥ μ| ≤ 1
def auxDef_6007 (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ auxDef_4564 Aᵀ ϖ
def aux_sym_5425 (μ μ' : ι → ℤ) : Prop := ∃ m, aux_decl_482 Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def AuxNs21 (ϖ μ : ι → ℤ) : Prop := ∀ m m', aux_decl_482 A ϖ m → aux_decl_482 A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure aux_sym_7490 : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, auxDef_6007 A ϖ ∧ ∀ μ ∈ 𝓜, AuxNs21 A ϖ μ
end
open CartanMatrix in
def matrixDef_135 : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), aux_sym_7490 M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def matrixDef_312 : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), aux_sym_7490 M → (∀ μ ∈ 𝓜, auxDef_4564 M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def aux_sym_3590 (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure AuxNs2409 (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  aux_sym_1814 : aux_sym_7490 A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, aux_sym_1028 L ℂ (aux_sym_1028 L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → aux_sym_1028 L ℂ (e i) (f j) = 0)
  aux_sym_4448 : ∀ (σ : ℂ ≃+* ℂ) i, aux_sym_1028 L ℂ (aux_sym_135 J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, aux_sym_1028 L ℂ (σ ∘ aux_sym_1028 L ℂ (e i) (f i)) (aux_sym_1028 L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  aux_sym_407 : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    aux_sym_1028 L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def AuxNs2409.aux_sym_142 {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : AuxNs2409 L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, aux_sym_1028 L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ aux_sym_1028 L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def AuxNs46 : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, aux_sym_1028 L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def AuxNs79 {m : ℕ} (L' : MatrixSumStruct m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def aux_sym_833 {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def auxDef_10986 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, AuxNs46 L → ∃ J' ∈ aux_sym_94 L J, ∃ E r A, aux_sym_3590 E ∧
  ∃ P : AuxNs2409 L J' E (r := r) A ⊤, ∀ σ, auxDef_4564 A (P.μ σ)
def auxDef_10730 : Prop := ∀ m (L' : MatrixSumStruct m), ∀ J' ∈ aux_sym_8060 L', ∀ E' r A (P' : AuxNs2409 L' J' E' (r := r) A ⊤) E, aux_sym_3590 E' → aux_sym_3590 E → E' ≤ E →
  ∃ (n : ℕ) (L : MatrixSumStruct n) (φ : Matrix (Fin n) (Fin m) ℤ), AuxNs79 L L' φ ∧ aux_sym_833 φ *ᵥ J' ∈ aux_sym_8060 L ∧
    ∃ P : AuxNs2409 L (aux_sym_833 φ *ᵥ J') E A ⊤, P.aux_sym_142 ∧ P.μ = P'.μ
def auxDef_899 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ E r A (P : AuxNs2409 L J E (r := r) A ⊤), aux_sym_3590 E → P.aux_sym_142 →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, aux_sym_5425 A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ aux_sym_94 L J, ∃ P' : AuxNs2409 L J' E A ⊤, P'.aux_sym_142 ∧ P'.μ = μ
def auxDef_10081 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ E r A (P : AuxNs2409 L J E (r := r) A ⊤), aux_sym_3590 E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 L J g m))
structure AuxNs3273 (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  aux_sym_6069 : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : AuxNs2409 L J E A U), 3 ≤ r ∧ P.aux_sym_142 ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, AuxNs153 A v ∧ AuxNs153 A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ AuxNs153 A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, AuxNs120 L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ aux_sym_94 L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def auxDef_5371 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ E r A (P : AuxNs2409 L J E (r := r) A ⊤), aux_sym_3590 E → P.aux_sym_142 → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ aux_sym_94 L J, ∃ U₁ U₂, AuxNs3273 L J' E U₁ ∧ AuxNs3273 L J' E U₂ ∧ ∃ y, aux_sym_1028 L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def matrixDef_56 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ E r A U (P : AuxNs2409 L J E (r := r) A U), aux_sym_3590 E →
  ∃ (m : ℕ) (L' : MatrixSumStruct m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ aux_sym_8060 L', AuxNs79 L L' φ ∧ ad L ℝ (J - aux_sym_833 φ *ᵥ J') * aux_sym_833 φ = 0 ∧
    (∀ x, aux_sym_7755 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + aux_sym_833 φ *ᵥ (y - J')) '' aux_sym_94 L' J' = {x ∈ aux_sym_94 L J | x - J ∈ aux_sym_4713 U} ∧
    (∃ q : ℚ, 0 < q ∧ (aux_sym_833 φ)ᵀ * aux_sym_9261 L ℝ * aux_sym_833 φ = q • aux_sym_9261 L' ℝ) ∧ ∃ P' : AuxNs2409 L' J' E A ⊤, P'.μ = P.μ ∧ (P.aux_sym_142 → P'.aux_sym_142)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def aux_sym_35 (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def aux_decl_114 (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | auxDef_4564 b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def aux_sym_22 (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | aux_sym_35 x = ⊤}
end
def auxDef_2306 (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def aux_sym_7671 : Prop := auxDef_2306 fun {𝔤 _ _ H _} b => ∀ 𝔥, aux_sym_22 H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ aux_decl_114 b 𝔥, μ ≠ 0) → ¬ Ab b.A (aux_decl_114 b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, aux_sym_35 x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ aux_sym_35 x
def auxDef_229 : Prop := auxDef_2306 fun {𝔤 _ _ _ r} b => ∀ ϖ, auxDef_6007 b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ aux_decl_482 b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def AuxStruct11 : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def aux_sym_5538 : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (MatrixSumStruct n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, AuxStruct11 L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end aux_sym_6671.Lie
