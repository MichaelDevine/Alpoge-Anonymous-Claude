import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.IntermediateField.IntermediateFieldPolyMatrix26
import Proofs.Matrix.MatrixDetTraceDefs8
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly155

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix MvPolynomial
open aux_sym_6671.Lie (AuxNs2409 aux_sym_3590 AuxNs79 aux_sym_833 auxDef_4564 aux_sym_5425)
open aux_sym_6671.Top (aux_sym_6424 AuxStruct28 aux_sym_10258 AuxNs4126)
open aux_sym_6671.W (aux_sym_816 aux_sym_1372 auxDef_194 aux_sym_8415)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985 MatrixStruct4 AuxStruct249)
abbrev Sc := ℕ → ℕ
abbrev aux_sym_5908 := ℂ ≃+* ℂ
abbrev aux_sym_3535 (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def auxDef_13805 (X : Sc → Prop) : Prop := ∀ F, AuxStruct114 F → X (aux_sym_8270 F)

section
variable (R : ℕ) {n : ℕ}
def aux_sym_8288 {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, aux_sym_1701 R (x i)
def aux_sym_10453 {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, aux_sym_1701 R (M i j)
def aux_sym_9112 (L : MatrixSumStruct n) : Prop := aux_sym_6058 R ∧ aux_sym_270 L R
def aux_sym_5784 (U : aux_sym_5898 n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | aux_sym_8288 R x}
def AuxNs367 (E : aux_sym_6424) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | aux_sym_1701 R z}
def aux_sym_5458 {L : MatrixSumStruct n} {J E r U} {A : aux_sym_3535 r} (P : AuxNs2409 L J E A U) : Prop := AuxNs367 R E ∧ ∀ i, aux_sym_8288 R (P.e i) ∧ aux_sym_8288 R (P.f i)
def aux_sym_4890 {L : MatrixSumStruct n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.aux_sym_96 L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ aux_sym_8288 R Q.h ∧ ∀ k, aux_sym_10453 R (Q.ρ (Pi.single k 1))
variable (D : AuxStruct54)
def AuxNs1705 (E : aux_sym_6424) (P : AuxStruct28 D E → Prop) : Prop := aux_sym_2788 D R ∧ AuxNs367 R E ∧ ∃ p : AuxStruct28 D E, P p ∧ ∀ j, aux_sym_5458 R (p.P j)
def AuxNs3660 (U₀ : aux_sym_5898 D.n) : Prop := aux_sym_5784 R U₀ ∧ Top.AuxNs781 D U₀ ∧ ∃ E, AuxNs1705 R D E AuxStruct28.AuxNs366 ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ AuxNs4126 r (Module.finrank ℚ U₀) E
def AuxNs3581 : Prop := aux_sym_2788 D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : aux_sym_3535 r) (P : AuxNs2409 D.L J E A ⊤), aux_sym_3590 E ∧ P.aux_sym_142 ∧ Aᵀ = A ∧ 2 ≤ r ∧ aux_sym_5458 R P
def AuxNs3992 (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) : Prop := aux_sym_2788 D R ∧ AuxNs6498.aux_sym_6058 D c 𝔱 ∧ aux_sym_5784 R 𝔱 ∧ aux_sym_8288 R c
def AuxNs6845 (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : Prop := aux_sym_10278.AuxNs200 D y t ∧ AuxNs3581 R D ∧ aux_sym_8288 R y ∧ ∀ i, AuxNs4330 R (t i)
def AuxNs3941 (t : aux_sym_5046 D.n ℚ) (H : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : aux_sym_3583 D.n ℝ) : Prop := MatrixStruct4 D t H φ c ∧ aux_sym_2788 H R ∧ AuxNs4330 R φ ∧ aux_sym_8288 R c
variable {D} {m k : ℕ} (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ)
def AuxNs6530 (y : aux_sym_3583 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : aux_sym_5046 m ℚ) : Prop := aux_sym_10278.AuxNs882 ρ ψ a y φ e ∧ AuxNs4330 R e ∧
  ∃ Ψ : aux_sym_5046 m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, AuxNs30 R (Ψ i j)) ∧ ∀ g G : aux_sym_5046 m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * aux_sym_9701 ψ * g = aux_sym_9701 ψ → g * (1 - aux_sym_9701 e) = 1 - aux_sym_9701 e → (∀ c ∈ AuxNs4985 ρ a φ, aux_sym_9701 e * c * aux_sym_9701 e * g = g * (aux_sym_9701 e * c * aux_sym_9701 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {aux_sym_9701 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * aux_sym_9701 e = g * aux_sym_9701 e ∧
      Gᵀ * aux_sym_9701 ψ * G = aux_sym_9701 ψ ∧ (∀ c ∈ AuxNs4985 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * aux_sym_4416 ρ x = aux_sym_4416 ρ x' * G) ∧
      ∀ x, ∃ x', G * aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x) = aux_sym_4416 ρ (aux_sym_9701 φ *ᵥ x') * G
structure AuxNs3194 (y : aux_sym_3583 D.n ℝ) (z : aux_sym_5046 m ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (e : Fin 2 → aux_sym_5046 m ℚ) : Prop where
  aux_sym_10990 : AuxStruct249 ρ ψ a y z t e ∧ AuxNs6845 R D y t
  sz : m ≤ R ∧ (∀ i, AuxNs4330 R (ρ i)) ∧ AuxNs4330 R ψ ∧ AuxNs4330 R a ∧ aux_sym_10453 R z ∧ ∀ i, AuxNs4330 R (e i)
  sub : ∀ i, ∃ H φ c y' t', AuxNs3941 R D (t i) H φ c ∧ AuxNs6845 R H y' t' ∧ ∀ j, ∃ H' φ' c' e', AuxNs3941 R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ AuxNs4985 ρ a φ, b * aux_sym_9701 e' = aux_sym_9701 e' * b) ∧ AuxNs6530 R ρ ψ a (aux_sym_816 φ y' + c) (φ * φ') e'
variable (D)
def aux_sym_2857 (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : Prop := ∃ m ρ ψ a z e, AuxNs3194 (m := m) R ρ ψ a y z t e
def AuxNs363 : Prop := ∃ y t, aux_sym_2857 R D y t
end
variable (F : Sc)

def aux_sym_556 : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : aux_sym_6424), aux_sym_6058 R → Fintype.card σ ≤ R → aux_sym_10453 R M → aux_sym_8288 R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ aux_sym_8288 (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ aux_sym_8288 (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ aux_sym_8288 (F R) y
def aux_sym_8373 : Prop := ∀ (D : AuxStruct54) R (U V : aux_sym_5898 D.n), aux_sym_9112 R D.L → (aux_sym_13 U ≤ Submodule.span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 R x} → aux_sym_5784 (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → aux_sym_5784 (F R) U) ∧ (∀ y, D.aux_sym_3590 y → aux_sym_8288 R y → aux_sym_5784 (F R) (D.aux_decl_364 y)) ∧ (aux_sym_5784 R U → (aux_sym_5784 R V → aux_sym_5784 (F R) (U ⊓ V)) ∧
    aux_sym_5784 (F R) (D.aux_sym_5619 U) ∧ aux_sym_5784 (F R) (D.aux_sym_1508 U) ∧ (∀ N, D.AuxNs313 U N → ∃ N' ≤ F R, D.AuxNs313 U N') ∧ (∀ y, D.aux_sym_7570 U y → U ≤ D.aux_sym_5619 U → aux_sym_8288 (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ aux_sym_10453 (F R) φ ∧ ∀ x, aux_sym_7755 x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def auxDef_3761 : Prop := ∀ (D : AuxStruct54) R k N (j : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_5046 k ℂ) (v : Fin N → aux_sym_3583 D.n ℚ), aux_sym_6058 R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, aux_sym_10453 R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : AuxStruct54) (β : _) (β' : _), D'.AuxNs199 D β ∧ D.AuxNs199 D' β' ∧ β * β' = 1 ∧ aux_sym_816 β D'.y₀ = D.y₀ ∧ aux_sym_9112 (F R) D'.L ∧
    (∀ x, aux_sym_10453 R (j x) → aux_sym_8288 (F R) (β' *ᵥ x)) ∧ (∀ i, aux_sym_10453 (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ aux_sym_7755 z)
def auxDef_6380 : Prop := ∀ (D D' : AuxStruct54) β J E r (A : aux_sym_3535 r) U (P : AuxNs2409 D.L J E A U), D.AuxNs199 D' β →
  ∃ P' : AuxNs2409 D'.L (aux_sym_816 β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.aux_sym_142 → P'.aux_sym_142) ∧ ∀ i, P'.e i = aux_sym_9701 β *ᵥ P.e i ∧ P'.f i = aux_sym_9701 β *ᵥ P.f i

def aux_sym_8800 : Prop := ∀ (D : AuxStruct54) R J E r (A : aux_sym_3535 r) U (P : AuxNs2409 D.L J E A U), aux_sym_9112 R D.L → J ∈ D.X → aux_sym_3590 E → aux_sym_5458 R P →
  r ≤ D.n ∧ aux_sym_8288 (F R) P.c ∧ aux_sym_5784 (F R) U ∧ (J ∈ aux_sym_4713 U → aux_sym_8288 (F R) J)
def auxDef_380 : Prop := ∀ (D : AuxStruct54) R J E r (A : aux_sym_3535 r) U (P : AuxNs2409 D.L J E A U) 𝔱 E₀, aux_sym_9112 R D.L → D.aux_sym_7570 𝔱 J → D.aux_sym_5619 𝔱 = 𝔱 → aux_sym_5784 R 𝔱 → AuxNs367 R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : AuxNs2409 D.L J E₀ A U, aux_sym_5458 (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def auxDef_3777 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → Top.auxDef_13952 D → (∃ 𝔱, AuxNs3992 (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, AuxNs6498.aux_sym_6058 D D.y₀ 𝔱 → AuxNs3992 (F R) D D.y₀ 𝔱) ∧
  (∃ E, AuxNs1705 (F R) D E AuxStruct28.AuxNs366) ∧ ∀ E (p : AuxStruct28 D E), p.AuxNs366 → 0 < D.n → AuxNs1705 (F R) D E AuxStruct28.AuxNs366
def AuxNs3028 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → aux_sym_6662 (F R) (· ∈ D.X)
def auxDef_11570 : Prop := ∀ (D : AuxStruct54) R (O : Set (aux_sym_3583 D.n ℝ)), aux_sym_2788 D R → IsOpen O → aux_sym_6662 R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.aux_sym_7570 𝔱 y ∧ D.aux_sym_5619 𝔱 = 𝔱 ∧ aux_sym_5784 (F R) 𝔱 ∧ aux_sym_8288 (F R) y
def auxDef_10986 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → Lie.AuxNs46 D.L → ∃ J ∈ D.X, ∃ E r A, aux_sym_3590 E ∧ ∃ P : AuxNs2409 D.L J E (r := r) A ⊤,
  (∀ σ, auxDef_4564 A (P.μ σ)) ∧ aux_sym_5458 (F R) P ∧ aux_sym_8288 (F R) J
def auxDef_5044 (Q : ∀ (D : AuxStruct54) (E : aux_sym_6424) {r : ℕ} (A : aux_sym_3535 r), AuxNs2409 D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) E r (A : aux_sym_3535 r) (P : AuxNs2409 D.L D.y₀ E A ⊤) R, aux_sym_2788 D R → aux_sym_3590 E → aux_sym_5458 R P → Q D E A P R
def aux_sym_605 : Prop := auxDef_5044 fun D E _ A P R => P.aux_sym_142 → ∀ (σ₀ : aux_sym_5908) i, ∃ J ∈ D.X, ∃ P' : AuxNs2409 D.L J E A ⊤, P'.aux_sym_142 ∧ aux_sym_5458 (F R) P' ∧ aux_sym_8288 (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.aux_sym_360 E σ σ₀ → P'.μ σ = P.μ σ
def auxDef_899 : Prop := auxDef_5044 fun D E r A P R => P.aux_sym_142 → ∀ μ : aux_sym_5908 → Fin r → ℤ, (∀ σ, aux_sym_5425 A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : AuxNs2409 D.L J E A ⊤, P'.aux_sym_142 ∧ P'.μ = μ ∧ aux_sym_5458 (F R) P' ∧ aux_sym_8288 (F R) J
def auxDef_4207 : Prop := ∀ F, AuxStruct114 F → aux_sym_605 F → auxDef_899 (aux_sym_17 (aux_sym_8270 F))
def auxDef_10730 : Prop := auxDef_5044 fun D E' _ A P' R => ∀ E, aux_sym_3590 E → E' ≤ E → AuxNs367 R E → ∃ (D' : AuxStruct54) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), aux_sym_2788 D' (F R) ∧
  aux_sym_10453 (F R) φ ∧ AuxNs79 D'.L D.L φ ∧ D'.y₀ = aux_sym_833 φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.auxDef_2239 D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : AuxNs2409 D'.L D'.y₀ E A ⊤, P.aux_sym_142 ∧ P.μ = P'.μ ∧ aux_sym_5458 (F R) P
def aux_sym_10158 : Prop := auxDef_5044 fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.aux_sym_96 D.L D.y₀ E s, aux_sym_4890 (F R) Q
def aux_sym_10523 : Prop := auxDef_5044 fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, aux_sym_10258 D D' α 0 ∧ AuxNs4330 (F R) α ∧ AuxNs1705 (F R) D' E fun _ => True
def auxDef_10081 : Prop := auxDef_5044 fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : aux_sym_2281.aux_sym_280 D.L D.y₀ g m,
  (∀ i, AuxNs4330 (F R) (c.ρ i)) ∧ (∀ i, AuxNs4330 (F R) (c.z i)) ∧ aux_sym_8288 (F R) c.t

def auxDef_6731 : Prop := ∀ (D H : AuxStruct54) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, aux_sym_9112 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → aux_sym_5784 R (LinearMap.range φ.mulVecLin) → aux_sym_8288 R y → ad D.L ℝ (y - aux_sym_816 φ H.y₀) * aux_sym_4062 φ = 0 →
  ∃ (H' : AuxStruct54) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.AuxNs199 H β ∧ aux_sym_816 β H'.y₀ = H.y₀ ∧ aux_sym_2788 H' (F R) ∧ aux_sym_10453 (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, aux_sym_7755 x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def auxDef_650 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → ∃ m ≤ F R, ∃ (H : Fin m → AuxStruct54) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.AuxNs46 (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ aux_sym_2788 (H j) (F R) ∧ AuxNs4330 (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0
def auxDef_13684 : Prop := ∀ R m (H : Fin m → AuxStruct54), aux_sym_6058 R → m ≤ R → (∀ j, aux_sym_2788 (H j) R) → ∃ (D : AuxStruct54) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  aux_sym_2788 D (F R) ∧ (∀ j, AuxNs4330 (F R) (ι j)) ∧ D.y₀ = ∑ j, aux_sym_4062 (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, aux_sym_3583 (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, aux_sym_3583 (H j).n ℝ, ∑ j, aux_sym_4062 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, aux_sym_3590 E → (∀ j, ∃ p : AuxStruct28 (H j) E, p.AuxNs366) → ∃ p : AuxStruct28 D E, p.AuxNs366
def auxDef_10264 : Prop := ∀ R (s : Finset aux_sym_6424) n, aux_sym_6058 R → n ≤ R → (∀ E ∈ s, aux_sym_3590 E ∧ AuxNs367 R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ aux_sym_3590 E ∧ AuxNs367 (F R) E ∧
  AuxNs4126 r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def auxDef_407 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → ∃ D' α z U₀, aux_sym_10258 D D' α z ∧ AuxNs3660 (F R) D' U₀ ∧ AuxNs4330 (F R) α ∧ aux_sym_8288 (F R) z ∧
  ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ aux_sym_4713 U₀
def auxDef_6091 : Prop := ∀ F, AuxStruct114 F → aux_sym_8800 F → auxDef_3777 F → auxDef_10986 F → auxDef_899 F → auxDef_10730 F → aux_sym_10523 F → auxDef_6731 F → auxDef_650 F → auxDef_13684 F → auxDef_10264 F → auxDef_407 (aux_sym_8270 F)
def auxDef_5371 : Prop := ∀ (D : AuxStruct54) R, auxDef_194 D → aux_sym_10278.aux_sym_6058 D → AuxNs3581 R D → ∃ y t m ϱ ψ a z e, AuxNs3194 (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (aux_sym_1372 ψ * NormedSpace.exp ((Real.pi / 2) • aux_sym_5183.aux_sym_4731 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ aux_sym_1701 (F R) q ∧ ∀ i, ∀ y ∈ D.X, aux_sym_816 (t i) y = y →
    ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → ((∑ k, v k • aux_sym_1372 (ϱ k)) ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)
def matrixLinearMapDef_6 : Prop := ∀ (D₁ : AuxStruct54) R, aux_sym_2788 D₁ R → auxDef_194 D₁ → (¬ ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D₁.L D₁.y₀ g m)) →
  ∃ (D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, AuxNs3660 (F R) D (LinearMap.range ι.mulVecLin) ∧ AuxNs363 (F R) D ∧ aux_sym_8415 D₁ D ι 1 X ∧ AuxNs4330 (F R) ι
def auxDef_2022 : Prop := ∀ F, AuxStruct114 F → auxDef_10986 F → auxDef_899 F → auxDef_10730 F → auxDef_10264 F → auxDef_5371 F → matrixLinearMapDef_6 (aux_sym_8270 F)
def primeDef_121 : Prop := ∀ R D U₀, AuxNs3660 R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y

def aux_sym_10087 : Prop := ∀ D c 𝔱 R, AuxNs3992 R D c 𝔱 → (∀ U, AuxNs6498.finrankDef_2 c 𝔱 U → aux_sym_5784 (F R) U) ∧ {U | AuxNs6498.finrankDef_2 c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (aux_sym_3583 D.n ℂ), (∀ i, aux_sym_8288 (F R) (e i)) ∧ ∀ i, (∀ h ∈ aux_sym_13 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : aux_sym_5046 D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ aux_sym_13 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end aux_sym_4729.aux_sym_5021
