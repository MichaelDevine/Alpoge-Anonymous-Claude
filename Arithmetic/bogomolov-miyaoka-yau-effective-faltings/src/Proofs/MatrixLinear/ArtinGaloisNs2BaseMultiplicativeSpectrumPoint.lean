import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86
import Proofs.CoreArithmetic.ParshinAbsExistsPred282

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev IsMultiplicativeSpectrumPoint (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : IsMultiplicativeSpectrumPoint F ρ := (fun j => algebraMap Ω F (e j), 0)

def rho (κ : Fin ρ → Ω) (g : IsMultiplicativeSpectrumPoint F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def matrixDef_2 (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def WittSubspaceNs8 (E P : Set (Fin ρ → Ω)) (G : Set (IsMultiplicativeSpectrumPoint F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def matrix_linear_eq_lem_192 (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  submoduleDef_78 ν (.span Ω (ε '' {j | j ≤ i})) - submoduleDef_78 ν (.span Ω (ε '' {j | j < i}))

variable (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0)

def IsMatrixExistsPred56 (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def CoreArithmeticNs1322 (ε : Matrix (Fin r) (Fin r) Ω) (m : ArtinGaloisDefsNs6 L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ MatrixLinearNs1310 b.1 (ν b) (m b * ε)

def IsLogPrimeEqPred (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : ArtinGaloisDefsNs6 L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def General {t : Ω} (ν : ArtinGaloisDefsNs6 L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section IsLinearRecurrenceExistsPred22

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure MatrixLinearStruct40 (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (IsAbelianHeightsLePred24 Ω c) = 0
  mvpolyPolyDerivDef_50 : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure PolynomialRingsNs1658 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (IsMultiplicativeSpectrumPoint K r)) (D PolynomialRingsNs2010 PolynomialRingsNs1076 : ArtinGaloisNs28 K) : Prop where
  val_fld_1726 : MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, MatrixLinearNs622 b.1 V → ∃ u θ x, GeneralPosition D V u ∧ GeneralPosition PolynomialRingsNs2010 V θ ∧ GeneralPosition (-PolynomialRingsNs1076) V x ∧ x ∈ V ∧
    WittSubspaceNs8 {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ V, MatrixLinearNs622 b.1 V → GeneralPosition PolynomialRingsNs1076 V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, GeneralPosition D V u → ∀ g ∈ G,
    rho κ g ∈ Submodule.span V ((fun f => u • matrixDef_2 A A' f) '' Ψ)

def IsMatrixEqPred64 (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (IsMultiplicativeSpectrumPoint K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def IsMatrixLinearLePred8 (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) (H : ArtinGaloisNs28 K) : Prop := ∀ E, EffectiveForm L Ω E → 0 ≤ B H E

variable (L) in
structure CoreArithmeticNs1444 (t : Ω) (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) (D PolynomialRingsNs2010 PolynomialRingsNs1076 : ArtinGaloisNs28 K) (z : ℝ) : Prop where
  val_fld_5248 : IsMatrixLinearLePred8 L Ω B D
  val_fld_2798 : IsMatrixLinearLePred8 L Ω B PolynomialRingsNs2010
  artin_galois_prop_of_ideal_lem_22 : B (convex_measure_eq_lem_120 K t) (convex_measure_eq_lem_120 K t) = 0
  fL : 0 < B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010
  matrixDef_200 : 0 ≤ B PolynomialRingsNs2010 PolynomialRingsNs2010
  IsArtinGaloisExistsPred252 : B (convex_measure_eq_lem_120 K t) PolynomialRingsNs1076 = 0
  PolynomialRingsNs1028 : B D PolynomialRingsNs1076 = 0
  MatrixLinearNs1342 : B PolynomialRingsNs2010 PolynomialRingsNs1076 = 0
  coreArithmeticDef_2528 : -z ≤ B PolynomialRingsNs1076 PolynomialRingsNs1076

end IsLinearRecurrenceExistsPred22

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure MatrixLinearBaseNs where
  g : IsMultiplicativeSpectrumPoint F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def MatrixLinearBaseNs.matrix_linear_le_lem_2338 (c : Ω) (i : MatrixLinearBaseNs Ω F ρ) : MatrixLinearBaseNs Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def MatrixLinearBaseNs.matrix_linear_eq_lem_120 (j : CoreArithmeticValuesNs2 Ω F F) (i : MatrixLinearBaseNs Ω F ρ) : MatrixLinearBaseNs Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def MatrixLinearBaseNs.complex_analytic_eq_lem_4 (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : MatrixLinearBaseNs Ω F ρ) : MatrixLinearBaseNs Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def SchemesCurvesNs732 (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : ArtinGaloisDefsNs6 L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ IsAbsExistsPred188 X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, IsAbsExistsPred188 X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def matrixLinearDef_392 (X : Frame Ω F) (μ : Place Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (core_arithmetic_eq_lem_300 Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def complexAnalyticDef_2 (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def complex_analytic_eq_lem_4 (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : Place Ω F, E.X.tensor_liouville_le_lem_2 y (E.complexAnalyticDef_2 y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ConvexMeasureNs256 d E.a
  pair : ∀ j, E.κ j = sumDef_80 E.X E.a (η j)
  reg : ∀ y : Place Ω F, y.suppSumProdDef (E.X.K y) (E.a y.polynomial_rings_exists_lem_18 / E.X.D y.polynomial_rings_exists_lem_18 - ∑ j, E.κ j • E.complexAnalyticDef_2 y.R j)
  forms : ∀ a j, E.Ξ a j = ξ a (η j)
  can : SchemesCurvesNs732 L t E.X E.l E.k

variable (L) in
structure ArtinGaloisNs22 (t : Ω) (j : CoreArithmeticValuesNs2 Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section CoreArithmeticNs3170

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (MatrixLinearBaseNs Ω F ρ))

def subsetLogPrice : Finset (IsMultiplicativeSpectrumPoint F ρ) := d.image MatrixLinearBaseNs.g

def sum_eq_lem_1098 : Finset (Fin ρ → Ω) := d.image MatrixLinearBaseNs.e

def mvpoly_poly_ideal_mem_lem_34 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def sumDef_8 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def absDef_436 (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def core_arithmetic_mem_lem_4 : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (sum_eq_lem_1098 d : Set (Fin ρ → Ω))}

structure ConvexMeasureNs1540 : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → mvpoly_poly_ideal_mem_lem_34 d V ^ 3 = E.l.sup V.valuation ^ n ∧
    sumDef_8 d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.complexAnalyticDef_2 V j) ≤ mvpoly_poly_ideal_mem_lem_34 d V

def ConvexMeasureNs1206 (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = mvpoly_poly_ideal_mem_lem_34 d V ∧ x ∈ V ∧
  WittSubspaceNs8 (core_arithmetic_mem_lem_4 b d) (sum_eq_lem_1098 d) (subsetLogPrice d) V u x σ ∧
    V.valuation σ ^ 3 * absDef_436 t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def IsSubmoduleAbsExistsPred42 (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, rho E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixDef_2 E.a E.X.D i''.φ}

variable (L) in
structure PolynomialRingsNs232 : Prop where
  adm : ConvexMeasureNs1540 E n d
  coreArithmeticDef_826 : ∀ V, MatrixLinearNs622 b V → ConvexMeasureNs1206 t E b d V
  log : ∀ V, MatrixLinearNs622 b V → IsSubmoduleAbsExistsPred42 E d V
  prop_fld_1032 : ∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def IsSubmoduleMatrixDetExistsPred4 (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ core_arithmetic_mem_lem_4 b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ core_arithmetic_mem_lem_4 b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * genus Ω F - 2) * (matrixLinearDef_900 (b m'.det) - matrixLinearDef_900 (b m.det)) + 3 * z ≤ y

def IsValIffPred2 (μ : Place Ω F → ℝ) : Prop := ∀ (y : Place Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.suppSumProdDef 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ matrixLinearDef_900 (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * mvpoly_poly_ideal_mem_lem_34 d V) ^ 3 * E.l.sup V.valuation ≤ sumDef_8 d V ^ 3 * absDef_436 t E V

structure Count2 (μ : Place Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  conjecture_proved_entry : ∀ V ∈ 𝒱, MatrixLinearNs622 b V
  depth : IsValIffPred2 t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = sumDef_8 d V) → matrixLinearDef_392 E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = mvpoly_poly_ideal_mem_lem_34 d V) → matrixLinearDef_392 E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → matrixLinearDef_392 E.X μ 3 q ≤ 0

variable (L) in
def CoreArithmeticNs3170 (y : ℝ) : Prop := PolynomialRingsNs232 L t E n b d ∧ ∃ z μ 𝒱, IsSubmoduleMatrixDetExistsPred4 E b d z y ∧ Count2 t E n b d μ 𝒱 z

def CombinatoricsGraphNs12 (i : MatrixLinearBaseNs Ω F ρ) : Prop :=
  (∀ V, MatrixLinearNs622 b V → i.g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V ∧ V.valuation i.s ≤ mvpoly_poly_ideal_mem_lem_34 d V) ∧
    i.e ∈ Submodule.span b.integer (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end CoreArithmeticNs3170

section Model

variable {S : MatrixLinearNs2202 L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758)

def sumDef_256 (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genus Ω F - 2) * drop (expDef_2 b (IsAbsExistsPred282 X b M P))
  (expDef_2 b (IsAbsExistsPred282 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.mvpolyPolySuppDef β

def matrixDef_400 (β : S.CoreArithmeticNs3758) : F := if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then M.par β else 1

structure ContainsSpecialLinear (n : ℕ) (G : S.CoreArithmeticNs3758 → F) : Prop where
  complex_analytic_eq_lem_98 : AbsStruct16 M G
  matrix_eq_of_mvpoly_poly_lem_14 : log_height_le_lem_26 M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < artinGaloisDef_464 M G i

structure CombinatoricsGraphNs42 (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.CoreArithmeticNs3758 → Fin ρ) : Prop where
  on : MatrixLinearNs1310 b (IsAbsExistsPred188 X 2 b) fun j => (w j)⁻¹ • η j
  ball : MatrixLinearNs1310 b (expDef_2 b (IsAbsExistsPred282 X b M P)) η
  edge : ∀ β ∈ P, S.matrix_linear_eq_lem_3368 β ∉ P
  matrix_linear_eq_lem_3368 : ∀ β, io (S.matrix_linear_eq_lem_3368 β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.CoreArithmeticNs16 β, ∃ a' ∈ M.CoreArithmeticNs16 β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a'

structure Frames2 (io : S.CoreArithmeticNs3758 → Fin ρ) (f : Fin ρ → F) (lam : S.CoreArithmeticNs3758 → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.suppSumProdDef 0 ((E.complexAnalyticDef_2 y.R j - lam β j) / M.gen E.X β)
  sum_ne_zero_of_abs_lem : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  jump : ∀ β j, lam (S.matrix_linear_eq_lem_3368 β) j = lam β j +
    if (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) else 0

def matrixLinearDef_1624 (lam : S.CoreArithmeticNs3758 → Fin ρ → F) (β : S.CoreArithmeticNs3758) : IsMultiplicativeSpectrumPoint F ρ := (matrixDef_400 M P β / M.gen X β) • (lam β, 1)

def CoreArithmeticNs230 (lam : S.CoreArithmeticNs3758 → Fin ρ → F) (G : S.CoreArithmeticNs3758 → F) (β : S.CoreArithmeticNs3758) (g : IsMultiplicativeSpectrumPoint F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.CoreArithmeticNs16 β) ∧ g = G β • ((o, 0) + a • matrixLinearDef_1624 X M P lam β + a' • matrixLinearDef_1624 X M P lam (S.matrix_linear_eq_lem_3368 β))

structure IsMatrixNormSumLePred (τ : Ω) (lam : S.CoreArithmeticNs3758 → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.CoreArithmeticNs16 β
  keep : ∀ β, ∀ o ∈ M.CoreArithmeticNs16 β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.CoreArithmeticNs16 β

structure CombinatoricsGraphNs1102 (τ : Ω) (lam : S.CoreArithmeticNs3758 → Fin ρ → F) (G : S.CoreArithmeticNs3758 → F) (d : Finset (MatrixLinearBaseNs Ω F ρ)) : Prop where
  submodule_eq_lem_354 : (∀ i ∈ d, i.c = 1) ∧ (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) → mvpoly_poly_ideal_mem_lem_34 d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) → polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {matrixLinearDef_1624 X M P lam β, matrixLinearDef_1624 X M P lam (S.matrix_linear_eq_lem_3368 β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.convexMeasureDef_14, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.convexMeasureDef_14, ∃ i ∈ d, i.φ ∈ M.CoreArithmeticNs16 β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.CoreArithmeticNs16 β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.CoreArithmeticNs16 β

end Model

end Arithmetic2.Parshin.ArtinGaloisNs2
