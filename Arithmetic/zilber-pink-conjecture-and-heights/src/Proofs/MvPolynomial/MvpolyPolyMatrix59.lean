import Mathlib
import Proofs.Matrix.MatrixDetSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev aux_sym_8611 (g : ℕ) := Fin g ⊕ Fin g
abbrev aux_sym_6959 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev complexDef_360 (g : ℕ) := aux_sym_6959 g → ℂ
def sym (v : complexDef_360 g) : aux_sym_3628 g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def aux_sym_1184 (τ : aux_sym_3628 g) : complexDef_360 g := fun p => τ p.1.1 p.1.2
def aux_sym_7103 (g : ℕ) : Set (complexDef_360 g) := {v | sym v ∈ aux_sym_5808 g}
def auxDef_2809 (γ : aux_sym_5458 g) (v : complexDef_360 g) : complexDef_360 g := aux_sym_1184 (aux_sym_47 γ.1 (sym v))
def aux_sym_5531 (τ : aux_sym_3628 g) : AuxNs196 g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def aux_sym_10930 (v : complexDef_360 g) : AuxNs196 g ℝ := aux_sym_5531 (sym v)
def auxDef_7669 {R : Type} [CommRing R] (a : AuxNs196 g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def aux_sym_2041 (R : Type) [CommRing R] (γ : aux_sym_5458 g) : AuxNs196 g R := γ.1.map (Int.cast : ℤ → R)
def auxDef_13176 (R : Type) [CommRing R] (γ : aux_sym_5458 g) (b : AuxNs196 g R) : AuxNs196 g R := aux_sym_2041 R γ * b * aux_sym_2041 R γ⁻¹
def pp (J : AuxNs196 g ℝ) : Submodule ℝ (AuxNs196 g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : aux_sym_3628 g) (a : AuxNs196 g ℂ) : aux_sym_3628 g := fromCols (1 : aux_sym_3628 g) (-τ) * a * fromRows τ (1 : aux_sym_3628 g)
def matrixDef_79 (J : AuxNs196 g ℝ) : Prop :=
  J * J = -1 ∧ auxDef_7669 J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def AuxNs285 (J : AuxNs196 g ℝ) (U : Submodule ℝ (AuxNs196 g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def aux_sym_2134 {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def subgroupFinsetSumDef_2 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (aux_sym_5458 g)) (a : AuxNs196 g ℚ) : Prop :=
  ∃ (s : Finset (aux_sym_5458 g)) (c : aux_sym_5458 g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : AuxNs196 g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (auxDef_13176 R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def matrixDef_329 (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def aux_sym_1133 (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def aux_sym_2369 (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def AuxNs14 : Set ℂ := {u | 0 < u.im}
def aux_sym_10288 (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def mvpolyMatrixDef_2 {p : Type} (Hp : p → p → MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ) (J : AuxNs196 g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure MvpolyMatrixLinearMapStruct (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : aux_sym_5458 g →* Matrix p p ℤ
  aux_sym_9310 : AuxNs196 g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ
  pos : ∀ v ∈ aux_sym_7103 g, (mvpolyMatrixDef_2 Hp (aux_sym_10930 v)).PosDef
  inv : ∀ γ, ∀ v ∈ aux_sym_7103 g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * mvpolyMatrixDef_2 Hp (aux_sym_10930 (auxDef_2809 γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = mvpolyMatrixDef_2 Hp (aux_sym_10930 v)
  aux_sym_1508 : ∀ v ∈ aux_sym_7103 g, ∀ w : complexDef_360 g, aux_sym_1133 ℝ (fun y => mvpolyMatrixDef_2 Hp (aux_sym_10930 y)) v w = mvpolyMatrixDef_2 Hp (aux_sym_10930 v) * aux_sym_9310 (aux_sym_1133 ℝ aux_sym_10930 v (I • w))

structure AuxNs2909 (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (aux_sym_5458 g)
  Ω : Set (complexDef_360 g)
  x : complexDef_360 g → m → ℂ
  isOpen : IsOpen Ω
  aux_sym_8917 : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  aux_sym_940 : ∀ γ ∈ Γ, ∀ v ∈ Ω, auxDef_2809 γ v ∈ Ω ∧ x (auxDef_2809 γ v) = x v
  aux_sym_5420 : AnalyticOnNhd ℂ x Ω
  aux_sym_8220 : ∀ v ∈ Ω, ∃ f : aux_sym_6959 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, auxDef_2809 γ v ∈ K'

def aux_sym_7206 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def AuxNs1017 {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, aux_sym_7206 P (ξ w) (φ w) = 0
def complexDef_202 {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := AuxNs1017 D id φ
def mvpolyComplexEventuallyDef_8 {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure AuxNs4271 {m : Type} [Fintype m] (U : AuxNs2909 g m) (v1 : complexDef_360 g) where
  aux_sym_5986 : complexDef_360 g → AuxNs196 g ℂ
  μ : complexDef_360 g → ℂ
  f : aux_sym_6959 g → m
  W : Set (complexDef_360 g)
  B : aux_sym_6959 g → complexDef_360 g → AuxNs196 g ℂ
  complex_fld_14 : matrixDef_329 ℂ aux_sym_5986 U.Ω
  aux_sym_2144 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ aux_sym_5986 (auxDef_2809 γ v) = κ • (aux_sym_2041 ℂ γ * aux_sym_5986 v)
  flag : ∀ v ∈ U.Ω, (aux_sym_5986 v).toBlocks₁₂ = sym v * (aux_sym_5986 v).toBlocks₂₂
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  aux_sym_7565 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  complex_fld_19 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (aux_sym_5986 v).det ≠ 0
  complex_fld_8 : ∀ k, matrixDef_329 ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, aux_sym_1133 ℂ (fun y => (μ y)⁻¹ • aux_sym_5986 y) v w =
    ((μ v)⁻¹ • aux_sym_5986 v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  aux_sym_9447 : ∀ j, AuxNs1017 W (fun v p => U.x v (f p)) (fun v => U.x v j)
  aux_sym_5550 : ∀ k i j, AuxNs1017 W (fun v p => U.x v (f p)) (fun v => B k v i j)

structure AuxNs2290 (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev AuxNs473 (g : ℕ) (e : Type) := complexDef_360 g × (e → ℂ)
abbrev aux_sym_953 (g : ℕ) (d e : Type) := (d → ℂ) × AuxNs473 g e
def aux_sym_5466 {e : Type} (γ : aux_sym_5458 g) (q : AuxNs473 g e) : AuxNs473 g e := (auxDef_2809 γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def aux_sym_9970 (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ e)) (w : d → ℂ) (q : AuxNs473 g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, aux_sym_7206 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def aux_sym_4316 (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ e)) : Set (aux_sym_953 g d e) :=
  {p | ∃ σ : (d → ℂ) → AuxNs473 g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, aux_sym_9970 U Q w (σ w)}
structure MvpolySubgroupComplexStruct6 (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  aux_sym_940 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, aux_sym_5466 γ p.2) ∈ S
  loc : ∀ aux_sym_6643, MvPolynomial.eval aux_sym_6643 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → AuxNs473 g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball aux_sym_6643 r) ∧ ∀ w ∈ Metric.ball aux_sym_6643 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball aux_sym_6643 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = aux_sym_5466 γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure AuxStruct325 (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) (g' : ℕ) where
  pr : complexDef_360 g → complexDef_360 g'
  π : Γ →* aux_sym_5458 g'
  aux_sym_5420 : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ aux_sym_7103 g'
  aux_sym_2144 : ∀ γ : Γ, ∀ p ∈ S, pr (auxDef_2809 γ.1 p.2.1) = auxDef_2809 (π γ) (pr p.2.1)
structure AuxNs2788 (S : Set (complexDef_360 g)) (Γ : Subgroup (aux_sym_5458 g)) (𝔫 : LieSubalgebra ℚ (AuxNs196 g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, auxDef_7669 a
  diff : ∀ v ∈ S, ∀ v' ∈ S, aux_sym_10930 v - aux_sym_10930 v' ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (AuxNs196 g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, aux_sym_10930 v - aux_sym_10930 v' ∈ submoduleDef_92 (𝔪 : Set (AuxNs196 g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, AuxNs285 (aux_sym_10930 v) (submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)))
  span : ∀ a ∈ 𝔫, subgroupFinsetSumDef_2 ℚ Γ a
def aux_sym_165 {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := aux_sym_1133 ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def aux_sym_2804 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def complexDef_221 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def aux_sym_4554 {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ complexDef_221 𝔥 fun b => c * b * c⁻¹}

def finrankComplexEventuallyDef {ι : Type} (α : ℂ → complexDef_360 g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (AuxNs196 g ℚ), (∀ a ∈ 𝔫, auxDef_7669 a) ∧
    AuxNs285 (aux_sym_10930 (α 0)) (submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_10930 (α u) - aux_sym_10930 (α 0) ∈ submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))) ∧
    ∃ s : Finset (aux_sym_6959 g ⊕ ι), mvpolyComplexEventuallyDef_8 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ)) ⊓ pp (aux_sym_10930 (α 0))) + 2 ≤ 2 * s.card

def complexAnalyticEventuallyDef_22 : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 g m) (α : ℂ → complexDef_360 g) (C : AuxNs4271 U (α 0)), U.Ω ⊆ aux_sym_7103 g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → finrankComplexEventuallyDef α (fun u p => U.x (α u) (C.f p))
def auxDef_11167 : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
    (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ (g' : ℕ) (X : AuxStruct325 S Γ g'),
      ∃ 𝔫, AuxNs2788 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end aux_sym_9078.aux_sym_5475
