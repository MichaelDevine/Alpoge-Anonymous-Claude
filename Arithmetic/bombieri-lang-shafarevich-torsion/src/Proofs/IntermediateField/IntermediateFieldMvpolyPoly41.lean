import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Top
open Matrix Complex MvPolynomial

abbrev aux_sym_6424 := IntermediateField ℚ ℂ
structure AuxStruct28 (D : AuxStruct54) (E : aux_sym_6424) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → aux_sym_5898 D.n
  P : ∀ j, Lie.AuxNs2409 D.L D.y₀ E (A j) (U j)
  cm : Lie.aux_sym_3590 E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.aux_sym_5619 (U j)
  aux_sym_7902 : ∀ j, (P j).aux_sym_142 ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def AuxStruct28.AuxNs366 {D : AuxStruct54} {E : aux_sym_6424} (p : AuxStruct28 D E) : Prop :=
  ∀ j σ μ, Lie.aux_sym_5425 (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def auxDef_13952 (D : AuxStruct54) : Prop := ∃ E, ∃ p : AuxStruct28 D E, p.AuxNs366
def AuxNs4126 (r n : ℕ) (E : aux_sym_6424) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def AuxNs781 (D : AuxStruct54) (U₀ : aux_sym_5898 D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : aux_sym_5046 D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def AuxNs3660 (D : AuxStruct54) (U₀ : aux_sym_5898 D.n) : Prop := AuxNs781 D U₀ ∧ ∃ E, ∃ p : AuxStruct28 D E, p.AuxNs366 ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ AuxNs4126 r (Module.finrank ℚ U₀) E
structure aux_sym_10258 (D D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : aux_sym_3583 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  aux_sym_5619 : ad D'.L ℝ z * aux_sym_4062 α = 0 ∧ D'.aux_sym_1508 (D'.aux_decl_364 z) = ⊥
  mem : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0
def finrankDef_42 (S : aux_sym_10109) (D : AuxStruct54) (O : Set (aux_sym_3583 D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  ∃ N, D.AuxStruct232 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def auxDef_6147 (S : aux_sym_10109) : Prop := ∀ D U₀, AuxNs3660 D U₀ → finrankDef_42 S D (aux_sym_4713 U₀)

def auxDef_12031 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : MatrixSumStruct n)
  (e : 𝔤 ≃ₗ[ℚ] aux_sym_3583 n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def auxDef_650 : Prop := ∀ D : AuxStruct54, ∃ (m : ℕ) (F : Fin m → AuxStruct54) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.AuxNs46 (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0
def aux_sym_10523 : Prop := ∀ (D : AuxStruct54) E r A (P : Lie.AuxNs2409 D.L D.y₀ E (r := r) A ⊤), Lie.aux_sym_3590 E → P.aux_sym_142 → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, aux_sym_10258 D D' α z ∧ Nonempty (AuxStruct28 D' E)
def auxDef_10264 : Prop := ∀ (s : Finset aux_sym_6424) (n : ℕ), (∀ E ∈ s, Lie.aux_sym_3590 E) → ∃ (r : ℕ) (E : aux_sym_6424), r.Prime ∧ 3 < r ∧ Lie.aux_sym_3590 E ∧ AuxNs4126 r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def auxDef_13684 : Prop := ∀ (m : ℕ) (F : Fin m → AuxStruct54), ∃ (D : AuxStruct54) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, aux_sym_3583 (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, aux_sym_3583 (F j).n ℝ, ∑ j, aux_sym_4062 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.aux_sym_3590 E → (∀ j, ∃ p : AuxStruct28 (F j) E, p.AuxNs366) → ∃ p : AuxStruct28 D E, p.AuxNs366
def AuxStruct134 : Prop := ∀ (D : AuxStruct54) E', Nonempty (AuxStruct28 D E') → ∃ n : ℕ, ∀ E, Lie.aux_sym_3590 E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, aux_sym_10258 D D' α 0 ∧ AuxNs781 D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : AuxStruct28 D' E, p.AuxNs366
def auxDef_407 : Prop := ∀ D : AuxStruct54, ∃ D' α z U₀, aux_sym_10258 D D' α z ∧ AuxNs3660 D' U₀ ∧ ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ aux_sym_4713 U₀
def auxDef_6091 : Prop := Lie.aux_sym_8163 → Lie.AuxNs2224 → Lie.auxDef_10986 → Lie.auxDef_10730 → Lie.matrixDef_312 → auxDef_650 → aux_sym_10523 → auxDef_10264 → auxDef_13684 → AuxStruct134 → auxDef_407

def auxDef_11671 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : aux_sym_6424) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : aux_sym_6424) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def finrankDef_59 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171) α z, aux_sym_10258 D D' α z → ∃ c : ℕ, ∀ y k η, C.AuxStruct101 k y → C.AuxNs211 k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.AuxStruct101 k' (aux_sym_4062 α *ᵥ y + z) ∧
    C'.AuxNs211 k' (aux_sym_4062 α *ᵥ y + z) (c * (η + 1))
def auxDef_12990 : Prop := ∀ (D D' : AuxStruct54) α z, aux_sym_10258 D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.AuxStruct232 (aux_sym_4062 α *ᵥ y + z) N' →
  ∃ N, D.AuxStruct232 y N ∧ N ≤ (N' + 2) ^ c
def aux_decl_906 : Prop := auxDef_407 → finrankDef_59 → auxDef_12990 → ∀ S, auxDef_6147 S → auxDef_37 S

end aux_sym_6671.Top
