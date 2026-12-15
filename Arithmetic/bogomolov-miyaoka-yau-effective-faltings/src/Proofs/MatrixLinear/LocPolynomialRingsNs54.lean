import Proofs.ArtinGalois.ValMatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

structure PolynomialRingsNs54 : Prop where
  matrix_linear_eq_lem_7804 : ArtinGaloisNs206
  loc : CoreArithmeticNs2030
  laurent : Local2.PolyCoeffNatDegStruct
  gauge : MatrixLinearNs2608.IsSubadditiveTensorNorm
  val_fld_2492 : CombinatoricsGraphNs342.IsArtinGaloisNeZeroPred12
  val_fld_968 : CombinatoricsGraphNs342.IsArtinGaloisExistsPred556
  absAbsDef_24 : CombinatoricsGraphNs342.ArtinGaloisStruct240
  val_fld_5496 : CombinatoricsGraphNs342.ArtinGaloisStruct532
  val_fld_2468 : CombinatoricsGraphNs342.IsArtinGaloisEqPred1562
  val_fld_2584 : CombinatoricsGraphNs342.IsArtinGaloisEqPred364
  absDef_474 : CombinatoricsGraphNs342.IsArtinGaloisEqPred1114
  drop : CombinatoricsGraphNs342.CoreArithmeticNs162
  rings : CoreArithmeticNs12.SchemesCurvesNs112
  one : CoreArithmeticNs12.IsMatrixLinearIffPred58
  deg : CoreArithmeticNs12.IsAbsSumNeZeroPred4
  mul : CoreArithmeticNs12.IsMatrixLinearNeZeroPred12
  val_fld_6154 : CoreArithmeticNs12.IsMatrixLinearExistsPred236
  artin_galois_exists_of_abs_lem_6 : CoreArithmeticNs12.IsAbsExistsPred364
  val : Val.CoreArithmeticNs134

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def core_arithmetic_mem_lem_4 (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ IsAbsExistsPred188 X n b q ≤ 1}

def IsAbsExistsPred158 : Set F := {φ | ∃ a ∈ core_arithmetic_mem_lem_4 X b 7, ∃ a' ∈ core_arithmetic_mem_lem_4 X b 7, φ = a * X.D a' - a' * X.D a}

def prods_2 (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

def IsMatrixLinearExistsPred226 (β : S.CoreArithmeticNs3758) (a : F) : Prop := ∃ a₁ ∈ M.CoreArithmeticNs16 β, ∃ a₂ ∈ M.CoreArithmeticNs16 β, a = M.par β * a₁ + M.par (S.matrix_linear_eq_lem_3368 β) * a₂

def convex_measure_eq_lem_128 (n : ℕ) (β : S.CoreArithmeticNs3758) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def MatrixLinearNs1664 (β : S.CoreArithmeticNs3758) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.nat_deg_exists_lem y = if β ∈ S.convexMeasureDef_14 then 1 else 0

def MatrixLinearNs2836 (S : MatrixLinearNs2202 L) (E : Finset S.CoreArithmeticNs3758) : Prop := E ⊆ S.coreArithmeticDef_324 ∧ ∀ β ∈ S.coreArithmeticDef_324, β ∈ E ↔ S.log_eventually_lem_8 β ∉ E

structure CoreArithmeticNs1322 (T : Set S.ι) (l : ℝ) : Prop where
  val_fld_3960 : S.CoreArithmeticStruct336 T
  two : ∀ i ∈ T, S.val i = 2
  mvpoly_poly_eq_lem_416 : S.IsCoreArithmeticEqZeroPred4
  alt : ∀ γ ∈ S.convexMeasureDef_14, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.convexMeasureDef_14, ∀ γ' ∈ S.convexMeasureDef_14, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.matrix_linear_eq_lem_3368 γ).1 ∈ T ↔ (S.matrix_linear_eq_lem_3368 γ').1 ∉ T)
  len : ∀ γ ∈ S.coreArithmeticDef_324, if (S.matrix_linear_eq_lem_3368 γ).1 ∈ T then l < M.mvpolyPolySuppDef γ else M.mvpolyPolySuppDef γ = l

structure CombinatoricsGraphNs1036 (E : Finset S.CoreArithmeticNs3758) (μ : Ω) : Prop where
  val_fld_652 : S.IsMatrixLinearIffPred42
  det_eq_lem_278 : MatrixLinearNs2836 S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.mvpolyPolySuppDef (S.log_eventually_lem_8 β) = matrixLinearDef_900 (b μ) ∧ matrixLinearDef_900 (b μ) < M.mvpolyPolySuppDef β

structure MatrixLinearStruct222 (E : Finset S.CoreArithmeticNs3758) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ core_arithmetic_mem_lem_4 X b k ∧ t ∈ core_arithmetic_mem_lem_4 X b k ∧ s ≠ 0
  node : ∀ β ∈ S.convexMeasureDef_14, IsMatrixLinearExistsPred226 M β (s * M.gen X β ^ k) ∧ IsMatrixLinearExistsPred226 M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M k β s) = 1 ∧ β.2.suppSumProdDef 2 (convex_measure_eq_lem_128 X M k β t)
  short : ∀ β ∈ S.coreArithmeticDef_324, β ∉ E → β.2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M k β s) = 1 ∧ β.2.nat_deg_exists_lem (convex_measure_eq_lem_128 X M k β t) = 1
  smooth : ∀ β ∉ S.convexMeasureDef_14, 0 < S.d β.1 → β.2.val (convex_measure_eq_lem_128 X M k β s) ≠ 0 ∨ β.2.val (convex_measure_eq_lem_128 X M k β t) ≠ 0

def CoreArithmeticNs3540 (β : S.CoreArithmeticNs3758) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.CoreArithmeticNs16 β, ∃ v ∈ M.CoreArithmeticNs16 β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem matrix_linear_iff_lem_74 (P : Finset S.CoreArithmeticNs3758) (η : F) :
    η ∈ IsAbsExistsPred282 X b M P ↔ η ∈ core_arithmetic_mem_lem_4 X b 2 ∧ ∀ β ∈ P, IsMatrixLinearExistsPred226 M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section SchemesCurvesNs758

variable {b} {A B : Set F}

theorem convex_measure_eq_of_zmod_lem_380 (A : Set F) : polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem submodule_mem_lem_82 {a : F} (h : a ∈ A) : a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A := by
  rw [convex_measure_eq_of_zmod_lem_380]; exact Submodule.subset_span h

theorem sum_eq_zero_lem_160 : (0 : F) ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A := by
  rw [convex_measure_eq_of_zmod_lem_380]; exact Submodule.zero_mem _

theorem combinatorics_graph_eq_lem_6112 {a a' : F} (h : a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) (h' : a' ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) : a + a' ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A := by
  rw [convex_measure_eq_of_zmod_lem_380] at *; exact Submodule.add_mem _ h h'

theorem convex_measure_eq_of_zmod_lem_578 {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) : c • a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A := by
  rw [convex_measure_eq_of_zmod_lem_380] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem sum_mem_lem_1400 {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) :
    ∑ i ∈ s, a i ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A := by
  rw [convex_measure_eq_of_zmod_lem_380] at *; exact Submodule.sum_mem _ h

theorem matrix_linear_prop_lem_2428 (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (matrix_linear_le_lem_250 : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) : p a := by
  rw [convex_measure_eq_of_zmod_lem_380] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact matrix_linear_le_lem_250 x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem matrix_linear_mem_lem_68 (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B) {a : F} (h : a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) :
    f a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B :=
  matrix_linear_prop_lem_2428 (fun a => f a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B) (by simpa using sum_eq_zero_lem_160) hf
    (fun _ _ h h' => by simpa using combinatorics_graph_eq_lem_6112 h h') (fun _ _ hc h => by simpa using convex_measure_eq_of_zmod_lem_578 hc h) h

theorem matrix_linear_subset_lem_68 (hAB : A ⊆ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B) : polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A ⊆ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B := fun _ h => matrix_linear_mem_lem_68 .id hAB h

end SchemesCurvesNs758

end Arithmetic2.Parshin.Loc
