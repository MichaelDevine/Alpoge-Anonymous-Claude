import Proofs.Polynomial.PolyMatrixSubmoduleIff4
import Proofs.MvPolynomial.MvpolyMatrixDet237
import Proofs.Matrix.MatrixFinrankSubmodule17

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix MvPolynomial Finset
open aux_sym_6671.Lie (AuxNs2409 aux_sym_3590)
open aux_sym_6671.Top (aux_sym_6424 aux_sym_10258)
open aux_sym_6671.W (aux_sym_816 auxDef_194 aux_sym_8415)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
open aux_sym_6671.LT.M (AuxStruct41)
def aux_sym_10637 (F G : Sc) : Prop := AuxStruct114 F ∧ ∀ R, aux_sym_8270 F R ≤ G R
def AuxStruct292 (F G : Sc) : Prop := AuxStruct114 F ∧ ∀ R, aux_sym_17 (aux_sym_8270 F) R ≤ G R
variable (F : Sc)
def auxDef_2013 : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], aux_sym_6058 R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, AuxNs30 R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → aux_sym_8288 (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, aux_sym_10453 R M → x ≠ 0 → M *ᵥ x = l • x → aux_sym_1701 (F R) l
def auxDef_10206 : Prop := ∀ R (E : aux_sym_6424), aux_sym_6058 R → AuxNs367 R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : AuxStruct41 E, K.d ≤ F R ∧ aux_sym_8288 (F R) K.a ∧ aux_sym_8288 (F R) K.b) ∧
  (∀ (K : AuxStruct41 E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, aux_sym_1701 (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (aux_sym_3590 E → (∀ E' : aux_sym_6424, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → AuxNs367 (F R) E') ∧
    (∃ α ∈ E, aux_sym_1701 (F R) α ∧ star α = -α ∧ ∀ σ τ : aux_sym_5908, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, aux_sym_1701 (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : aux_sym_5908, σ θ = ρ θ → LT.A.aux_sym_360 E σ ρ) ∧
      ∃ T : Finset aux_sym_5908, #T ≤ F R ∧ (∀ ρ : aux_sym_5908, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def submoduleComplexDef_29 : Prop := ∀ (D : AuxStruct54) 𝔱 y, D.aux_sym_7570 𝔱 y → D.aux_sym_5619 𝔱 = 𝔱 →
  let W := fun (l : aux_sym_3583 D.n ℚ → ℂ) (x : aux_sym_3583 D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ aux_sym_13 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ aux_sym_13 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def complexDef_167 : Prop := ∀ (D : AuxStruct54) R (U : aux_sym_5898 D.n), aux_sym_9112 R D.L → aux_sym_5784 R U → U ≤ D.aux_sym_5619 U → ∀ x ∈ aux_sym_13 U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → aux_sym_8288 (F R) x
def matrixDef_336 : Prop := ∀ n m (L : MatrixSumStruct n) (L' : MatrixSumStruct m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : aux_sym_3535 r) U (P : AuxNs2409 L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → aux_sym_4062 α * ad L ℝ J = ad L' ℝ J' * aux_sym_4062 α → (∀ i, aux_sym_9701 α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : AuxNs2409 L' J' E A U', P'.μ = P.μ ∧ (P.aux_sym_142 → P'.aux_sym_142) ∧ ∀ i, P'.e i = aux_sym_9701 α *ᵥ P.e i ∧ P'.f i = aux_sym_9701 α *ᵥ P.f i
def matrixLinearMapDef_8 : Prop := ∀ (D H : AuxStruct54) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, aux_sym_9112 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → aux_sym_5784 R (LinearMap.range φ.mulVecLin) → aux_sym_8288 R y → ad D.L ℝ (y - aux_sym_816 φ H.y₀) * aux_sym_4062 φ = 0 →
  ∃ (H' : AuxStruct54) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.AuxNs199 H β ∧ H.AuxNs199 H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ aux_sym_816 β H'.y₀ = H.y₀ ∧
    aux_sym_2788 H' (F R) ∧ aux_sym_10453 (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, aux_sym_7755 x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def auxDef_3916 : Prop := ∀ R m (H : Fin m → AuxStruct54), aux_sym_6058 R → m ≤ R → (∀ j, aux_sym_2788 (H j) R) → ∃ D ι π, Top.U.aux_sym_9779 D H ι π ∧ aux_sym_2788 D (F R) ∧
  ∀ j, AuxNs4330 (F R) (ι j) ∧ AuxNs4330 (F R) (π j)
def auxDef_6186 : Prop := auxDef_5044 fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, aux_sym_10258 D D' α 0 ∧ AuxNs4330 (F R) α ∧ aux_sym_2788 D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : AuxNs2409 D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.aux_sym_142 ∧ (∃ σ, P'.μ σ ≠ 0) ∧ aux_sym_5458 (F R) P'
def aux_sym_5127 : Prop := aux_sym_10087 F ∧ ∀ D c 𝔱 R, AuxNs3992 R D c 𝔱 → {U | AuxNs6498.finrankDef_2 c 𝔱 U}.encard ≤ F R
open aux_sym_6671.aux_sym_5183 hiding aux_sym_10453 aux_sym_2857 in
def auxDef_8355 : Prop := auxDef_13530 fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, aux_sym_6058 R → r ≤ R → #s ≤ R → aux_sym_8288 R h → aux_sym_9729 A 𝓜 I I' β → ∃ K K', aux_sym_10453 (F R) K ∧
  aux_sym_10453 (F R) K' ∧ (∀ I₁, I ⊆ I₁ → aux_decl_474 E h ν (𝔪 I₁) K K') ∧ (∀ C, aux_sym_1951 (𝔪 I) C → C * K = K * C) ∧ aux_sym_10369 ν (𝔪 I) (fun i => aux_sym_10408 s (I' i) (π i)) K K' ∧
  ∀ col, aux_sym_2849 A 𝓜 ϖ s col I' β π → aux_sym_5183.aux_sym_2857 (fun i => aux_sym_10408 s (I' i) (π i)) K'
def auxDef_3867 (R : ℕ) (D : AuxStruct54) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : aux_sym_2281.aux_sym_280 D.L D.y₀ g m, (∀ i, AuxNs4330 R (c.ρ i)) ∧ (∀ i, AuxNs4330 R (c.z i)) ∧ aux_sym_8288 R c.t
def auxDef_479 : Prop := matrixLinearMapDef_6 F ∧ ∀ (D : AuxStruct54) R, aux_sym_2788 D R → auxDef_194 D → (∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) → auxDef_3867 (F R) D
end aux_sym_4729.aux_sym_5021
