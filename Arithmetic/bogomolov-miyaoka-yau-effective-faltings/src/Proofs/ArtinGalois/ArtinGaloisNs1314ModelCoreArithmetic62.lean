import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4
import Proofs.CoreArithmetic.ParshinAbsExistsPred42

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def coreArithmeticDef_62 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (IsMultiplicativeSpectrumPoint F ρ)) (Λ : Set (F × F))
    (p l : IsMultiplicativeSpectrumPoint F ρ) (u ξ z m : F) : Prop where
  IsMvpolyPolyMvpolyLePred2 : ξ ∈ V
  submoduleDef_176 : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ coreArithmeticDef_62 V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, rho κ g ∈ coreArithmeticDef_62 V (u * ξ) Λ
  log_fld_4 : rho κ p ∈ coreArithmeticDef_62 V m Λ
  sub : ∀ v ∈ G', v ∈ coreArithmeticDef_62 V u {p} ⊔ coreArithmeticDef_62 V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ coreArithmeticDef_62 V (u * ξ) E

section CoreArithmeticNs3170

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (MatrixLinearBaseNs Ω F ρ))

def IsAbsExistsPred290 : Set (F × F) := {ω | ∃ i ∈ d, ω = matrixDef_2 E.a E.X.D i.φ}

def ConvexMeasureNs1206 (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : IsMultiplicativeSpectrumPoint F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = mvpoly_poly_ideal_mem_lem_34 d V ∧ sumDef_8 d V ^ 3 * absDef_436 t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ core_arithmetic_mem_lem_4 b d ∧
  (∃ c : Ω, ∃ p₀ ∈ sum_eq_lem_1098 d, p = c • p₀) ∧ Loc V N E.κ (up F '' core_arithmetic_mem_lem_4 b d) (subsetLogPrice d) (subsetLogPrice d')
    (IsAbsExistsPred290 E d) (up F p) l u ξ z m

def ArtinGaloisNs2626 : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d') V

variable (L) in
structure PolynomialRingsNs232 : Prop where
  adm : ConvexMeasureNs1540 E n d
  fill : ArtinGaloisNs2626 d d ∧ ArtinGaloisNs2626 d d'
  coreArithmeticDef_826 : ∀ V, MatrixLinearNs622 b V → ConvexMeasureNs1206 t E N b d d' V
  prop_fld_1032 : ∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def CoreArithmeticNs3170 (y : ℝ) : Prop :=
  PolynomialRingsNs232 L t E n N b d d' ∧ ∃ z μ 𝒱, IsSubmoduleMatrixDetExistsPred4 E b d z y ∧ Count2 t E n b d μ 𝒱 (N ^ 2 * z)

def IsArtinGaloisMemPred46 (i : MatrixLinearBaseNs Ω F ρ) : Prop := ∀ V : ValuationSubring F, MatrixLinearNs622 b V → i.g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V

end CoreArithmeticNs3170

section Model

variable {S : MatrixLinearNs2202 L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758)

def sumDef_256 (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genus Ω F - 2) * drop (expDef_2 b (IsAbsExistsPred42 X b M P ω))
  (expDef_2 b (IsAbsExistsPred42 X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, matrixLinearDef_900 (b ω) ^ 2 / M.mvpolyPolySuppDef β

structure WittSubspaceWeightsNs (ω : Ω) (N : ℕ) (k : S.CoreArithmeticNs3758 → ℕ) : Prop where
  matrix_linear_eq_lem_3368 : ∀ β, k (S.matrix_linear_eq_lem_3368 β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) ^ k β

structure CoreArithmeticNs2712 (ω : Ω) (io : S.CoreArithmeticNs3758 → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def ArtinGaloisNs1958 (β : S.CoreArithmeticNs3758) (V : ValuationSubring F) : Prop := (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) ∧ matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / matrixDef_400 M P β ∈ V

def mvpoly_poly_coeff_ne_zero_lem (io : S.CoreArithmeticNs3758 → Fin ρ) (la : Fin ρ → Ω) (β : S.CoreArithmeticNs3758) : Fin ρ → Ω :=
  if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def linearRecurrenceDef (la : Fin ρ → Ω) : Set (IsMultiplicativeSpectrumPoint F ρ) := .range fun j => up F (Pi.single j (la j))

structure ArtinGaloisStruct40 (τ : Ω) (lam : S.CoreArithmeticNs3758 → Fin ρ → F) (G : S.CoreArithmeticNs3758 → F) (k : S.CoreArithmeticNs3758 → ℕ) (io : S.CoreArithmeticNs3758 → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (MatrixLinearBaseNs Ω F ρ)) : Prop where
  submodule_eq_lem_354 : (∀ i ∈ d, i.c = 1) ∧ (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  core_arithmetic_eq_lem_15082 : ∃ d₀, CombinatoricsGraphNs1102 X M P τ lam G d₀ ∧ (∀ V, mvpoly_poly_ideal_mem_lem_34 d V = mvpoly_poly_ideal_mem_lem_34 d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, ArtinGaloisNs1958 M P β V → sumDef_8 d V = V.valuation (G β * matrixDef_400 M P β ^ k β / M.gen X β)
  sec : ∀ β V, ArtinGaloisNs1958 M P β V → ∀ g ∈ subsetLogPrice d, g - g.2 • (lam β, 1) ∈
    coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (insert ((matrixDef_400 M P β ^ 2)⁻¹ • up F (mvpoly_poly_coeff_ne_zero_lem P io (1 : Fin ρ → Ω) β)) (linearRecurrenceDef F la))
  fill : ∀ β V, ArtinGaloisNs1958 M P β V → coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (linearRecurrenceDef F la) ≤ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V ⊓ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d') V
  sub : ∀ β V, ArtinGaloisNs1958 M P β V →
    polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d') V = coreArithmeticDef_62 V (G β) {up F (mvpoly_poly_coeff_ne_zero_lem P io la β)} ⊔ coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β) (linearRecurrenceDef F la)

end Model

section IsLinearRecurrenceExistsPred22

variable {K : Type} [Field K] [Algebra Ω K]

def AbelianHeightsNs130 (D : ArtinGaloisNs28 K) : Prop := ∃ S : Finset K, ∀ V, MatrixLinearNs1896.matrix_linear_le_lem_4 D V = S.sup V.valuation

structure CoreArithmeticNs228 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (IsMultiplicativeSpectrumPoint K r)) (Ψ : Finset K) (N : ℕ) (D PolynomialRingsNs2010 PolynomialRingsNs1076 : ArtinGaloisNs28 K) : Prop where
  val_fld_1726 : MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin r → Ω))
  prop_fld_1032 : IsMatrixExistsPred56 ν κ
  pos : 0 < N
  loc : ∀ b V, MatrixLinearNs622 b.1 V → ∃ u θ x z m p l, GeneralPosition D V u ∧ GeneralPosition PolynomialRingsNs2010 V θ ∧ GeneralPosition (-PolynomialRingsNs1076) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (matrixDef_2 A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ V, MatrixLinearNs622 b.1 V → GeneralPosition PolynomialRingsNs1076 V 1

variable (L Ω) in
def Sub (G G' : Finset (IsMultiplicativeSpectrumPoint K r)) (D D' : ArtinGaloisNs28 K) : Prop := ∀ V, Over L Ω V → ∀ u u', GeneralPosition D V u → GeneralPosition D' V u' →
  ∀ w : IsMultiplicativeSpectrumPoint K r, u' • w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G' V ↔ w.2 = 0 ∧ u • w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V

end IsLinearRecurrenceExistsPred22

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
