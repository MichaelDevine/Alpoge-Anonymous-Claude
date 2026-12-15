module
public import Proofs.CoreArithmetic.MatrixLinearNs1650LogAbsLt
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticNe

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

variable {X : WittSubspaceNs304} {R : ConvexMeasureNs2052} {δ : ℝ} {a b c : ℕ → ℕ}

section PolynomialRingsNs1928
variable {τ : Fin 7 → ℝ≥0} (W : CoreArithmeticNs1734 X R τ) (s : CoreArithmeticNs3364)
private theorem CoreArithmeticNs1734.core_arithmetic_eq_lem_1684 (x : CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [CoreArithmeticNs1734.ev, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050]
private theorem CoreArithmeticNs1734.core_arithmetic_eq_lem_3864 (x y : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [CoreArithmeticNs1734.ev, ArtinGaloisJoinNs.core_arithmetic_eq_lem_19058, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768]

private theorem CoreArithmeticNs1734.polynomial_rings_eq_of_mvpoly_poly_lem_64 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : convexMeasureDef_58))) := by
  simp [CoreArithmeticNs1734.ev, up, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050]; rfl
private theorem CoreArithmeticNs1734.core_arithmetic_eq_lem_15908 (x y : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [CoreArithmeticNs1734.polynomial_rings_eq_of_mvpoly_poly_lem_64, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]
private theorem CoreArithmeticNs1734.core_arithmetic_eq_lem_9078 (x y : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [CoreArithmeticNs1734.polynomial_rings_eq_of_mvpoly_poly_lem_64, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768]
private theorem core_arithmetic_eq_lem_14324 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up convexMeasureDef_58 (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem core_arithmetic_le_lem_6750 (γ : ℝ) : up convexMeasureDef_58 (PolynomialRingsPointsNs.o γ) = .atom (.t 0 {6} γ) := by
  show ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t (fun l => ((0 : ArtinGaloisNs1088 ℤ) l : convexMeasureDef_58)) {6} γ) = _
  congr

private theorem CoreArithmeticNs1734.core_arithmetic_le_lem_4518 (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.coreArithmeticDef_30 x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.coreArithmeticDef_30 x₀ l)) := by
  simp only [CoreArithmeticNs1734.polynomial_rings_eq_of_mvpoly_poly_lem_64]; exact (ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010 _).1 le_rfl

private theorem CoreArithmeticNs1734.core_arithmetic_le_lem_4922 (t : WittSubspaceNs122 R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [CoreArithmeticNs3364.M]
  refine W.corner t _ fun β => (((ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002 W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]; exact inf_le_right

private def ArtinGaloisNs22 {n : ℕ} (x : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.MatrixLinearProductsNs
private theorem abs_iff_lem_14 {α : Type} (q : α → Prop) (x y : ArtinGaloisJoinNs α) : (x ⊓ y).CoreArithmeticNs186 q ↔ x.CoreArithmeticNs186 q ∧ y.CoreArithmeticNs186 q := Iff.rfl
private theorem core_arithmetic_eq_lem_4740 {n : ℕ} (β : WittSubspaceNs122 n) (α : ℝ) : ArtinGaloisNs22 (CoreArithmeticNs3364.convex_measure_eq_lem_7024 n β α : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [CoreArithmeticNs3364.convex_measure_eq_lem_7024] using congrFun h β⟩
private theorem core_arithmetic_ne_zero_lem_424 {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : WittSubspaceNs122 n, β.core_arithmetic_mem_lem_6 = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem core_arithmetic_prop_lem_2362 {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    ArtinGaloisNs22 (s.core_arithmetic_prop_lem_2 n ω γ : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := core_arithmetic_ne_zero_lem_424 hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [CoreArithmeticNs3364.core_arithmetic_prop_lem_2] using congrFun h β)⟩
private theorem core_arithmetic_eq_lem_21384 (n : ℕ) : (s.M n : ArtinGaloisJoinNs (CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) n)).CoreArithmeticNs186 ArtinGaloisNs22 := by
  simp only [CoreArithmeticNs3364.M, ArtinGaloisJoinNs.abs_iff_lem_158, ArtinGaloisJoinNs.core_arithmetic_iff_lem_948, List.mem_map, Finset.mem_toList]
  refine ⟨core_arithmetic_eq_lem_4740 _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨core_arithmetic_eq_lem_4740 _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem core_arithmetic_eq_lem_21146 {n : ℕ} (hn : 0 < n) : (s.CoreArithmeticNs16 n : ArtinGaloisJoinNs (CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) n)).CoreArithmeticNs186 ArtinGaloisNs22 := by
  refine (abs_iff_lem_14 _ _ _).2 ⟨core_arithmetic_eq_lem_21384 s n, ?_⟩
  simp only [ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, ArtinGaloisJoinNs.core_arithmetic_iff_lem_948, List.mem_map, Finset.mem_toList]
  exact ⟨core_arithmetic_prop_lem_2362 s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact core_arithmetic_eq_lem_4740 _ _⟩

private theorem CoreArithmeticNs1734.core_arithmetic_mem_lem_1204 {z} (hz : ConvexMeasureNs1540 R τ z) {x : ArtinGaloisJoinNs (CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n)} (hx : x.CoreArithmeticNs186 ArtinGaloisNs22) :
    x.eval W.val ∈ W.Tight z := by
  refine ArtinGaloisJoinNs.CoreArithmeticNs186.core_arithmetic_le_lem_10 W.val (W.prop_fld_1666 z hz) (W.prop_fld_892 z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.convex_measure_mem_lem_66 ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem CoreArithmeticNs1734.core_arithmetic_mem_lem_182 (hn : 0 < R.n) {z} (hz : ConvexMeasureNs1540 R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.sum_ne_zero_of_abs_lem R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := core_arithmetic_ne_zero_lem_424 hn l
  exact W.convex_measure_mem_lem_66 (s.sum_ne_zero_of_abs_lem R.n z T θ) hz (.inl fun h => by simpa [CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, hβ, hl] using congrFun h β)
private theorem convex_measure_eq_lem_3344 (hτ : ∀ l, 0 < τ l) : ConvexMeasureNs1540 R τ 0 := by
  convert tendsto_eq_lem_498 R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g)
include hu hg

private theorem CoreArithmeticNs1734.core_arithmetic_le_lem_4464 {S S' : W.𝔏} (h : S ≤ S') : W.primeDef_258 u g S S' ≤ 0 :=
  (W.convex_measure_le_lem_498 u g S S' hu hg).trans (by rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h, mul_zero])

end PolynomialRingsNs1928

section
variable {τ : Fin 7 → ℝ≥0} (W : CoreArithmeticNs1734 X R τ) (s : CoreArithmeticNs3364) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem CoreArithmeticNs1734.core_arithmetic_mem_lem_492 {z} (hz : ConvexMeasureNs1540 R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.core_arithmetic_eq_lem_1684]; simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]
  exact W.prop_fld_1666 z hz _ (W.prop_fld_892 z hz _ (W.core_arithmetic_mem_lem_1204 hz (core_arithmetic_eq_lem_21384 s _)) _ (W.core_arithmetic_mem_lem_182 s hn hz hT θ)) _
    (W.core_arithmetic_mem_lem_1204 hz (core_arithmetic_eq_lem_21146 s hn))

set_option linter.unusedSectionVars false in
theorem CoreArithmeticNs1734.core_arithmetic_mem_lem_444 {z} (hz : ConvexMeasureNs1540 R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.core_arithmetic_eq_lem_1684]; simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]
  exact W.prop_fld_1666 z hz _ (W.prop_fld_892 z hz _ (W.core_arithmetic_mem_lem_1204 hz (core_arithmetic_eq_lem_21384 s _)) _
    (W.core_arithmetic_mem_lem_1204 (x := .atom _) hz (core_arithmetic_prop_lem_2362 s hn hω γ))) _ (W.core_arithmetic_mem_lem_1204 hz (core_arithmetic_eq_lem_21146 s hn))

theorem CoreArithmeticNs1734.core_arithmetic_mem_lem_892 {x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))} (hx : x.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : ConvexMeasureNs1540 R τ 0 := convex_measure_eq_lem_3344 hτ
  rw [W.polynomial_rings_eq_of_mvpoly_poly_lem_64]
  refine ArtinGaloisJoinNs.CoreArithmeticNs186.core_arithmetic_le_lem_10 _ (W.prop_fld_1666 0 h0) (W.prop_fld_892 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.core_arithmetic_mem_lem_492 s hτ hn (tendsto_eq_lem_498 R hτ y) h.1 θ
    rwa [W.convex_measure_eq_lem_7500] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.core_arithmetic_mem_lem_444 s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem CoreArithmeticNs1734.core_arithmetic_le_lem_2182 {u g z} (θ : ℝ) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R)
    (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : ConvexMeasureNs1540 R τ z) (e : z 6 = IsAbelianHeightsLePred24 u) :
    W.primeDef_258 u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (PolynomialRingsPointsNs.o (g + θ)))) ≤ 0 := by
  have h0 : ConvexMeasureNs1540 R τ 0 := convex_measure_eq_lem_3344 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.convex_measure_le_lem_744.le
  have core_arithmetic_eq_lem_18972 : (s.sum_ne_zero_of_abs_lem R.n (0 : ArtinGaloisNs1088 convexMeasureDef_58) {6} (g + θ)) =
      ⟨0, (s.sum_ne_zero_of_abs_lem R.n z {6} θ).s, 0, (s.sum_ne_zero_of_abs_lem R.n z {6} θ).β - g * s.N⟩ := by
    simp only [CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, CoreArithmeticModNs.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.sum_ne_zero_of_abs_lem R.n z {6} θ).s (s.sum_ne_zero_of_abs_lem R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [CoreArithmeticNs3364.sum_ne_zero_of_abs_lem])
  rw [← core_arithmetic_eq_lem_18972] at hcon
  rw [core_arithmetic_le_lem_6750, W.core_arithmetic_eq_lem_1684, W.core_arithmetic_eq_lem_1684]; simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]
  set M := (s.M R.n).eval W.val
  set O := (s.CoreArithmeticNs16 R.n).eval W.val
  set A := W.val (s.sum_ne_zero_of_abs_lem R.n z {6} θ)
  set B := W.val (s.sum_ne_zero_of_abs_lem R.n (0 : ArtinGaloisNs1088 convexMeasureDef_58) {6} (g + θ))
  have core_arithmetic_eq_lem_10966 : ∀ z, ConvexMeasureNs1540 R τ z → M ∈ W.Tight z := fun z hz => W.core_arithmetic_mem_lem_1204 hz (core_arithmetic_eq_lem_21384 s _)
  have artinGaloisDef_970 : A ∈ W.Tight z := W.core_arithmetic_mem_lem_182 s hn hz (Finset.singleton_nonempty 6) θ
  have matrix_linear_le_lem_412 : B ∈ W.Tight 0 := W.core_arithmetic_mem_lem_182 s hn h0 (Finset.singleton_nonempty 6) _
  have linear_recurrence_eq_lem_486 := W.convex_measure_le_lem_1374 u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.prop_fld_892 z hz _ (core_arithmetic_eq_lem_10966 z hz) _ artinGaloisDef_970) _ (W.core_arithmetic_mem_lem_1204 hz (core_arithmetic_eq_lem_21146 s hn))
  have linear_recurrence_eq_lem_500 := CoreArithmeticNs1734.core_arithmetic_le_lem_4464 hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have linear_recurrence_eq_lem_320 := W.convex_measure_le_lem_3112 u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have linear_recurrence_eq_lem_844 := CoreArithmeticNs1734.core_arithmetic_le_lem_4464 hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have linear_recurrence_eq_lem_372 := W.convex_measure_le_lem_662 u _ 0 (M ⊓ A) hu hg' h0 _ (core_arithmetic_eq_lem_10966 0 h0) _ matrix_linear_le_lem_412
  have core_arithmetic_le_of_matrix_zmod_lem := CoreArithmeticNs1734.core_arithmetic_le_lem_4464 hu hg' (inf_le_left : M ⊓ A ≤ M)
  have core_arithmetic_eq_lem_21820 := W.convex_measure_le_lem_3112 u _ (M ⊓ A) A B hu hg'
  have core_arithmetic_eq_lem_17608 := CoreArithmeticNs1734.core_arithmetic_le_lem_4464 hu hg' (inf_le_right : M ⊓ A ≤ A)
  have h_eventually_hyp_128 : W.primeDef_258 u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem CoreArithmeticNs1734.core_arithmetic_le_lem_6164 (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.CoreArithmeticNs16 R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.core_arithmetic_eq_lem_1684]
    cases a <;> simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.core_arithmetic_eq_lem_3864 s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [CoreArithmeticNs1734.ev, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem CoreArithmeticNs1734.norm_iff_lem {u g z} (θ : ℝ) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R)
    (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : ConvexMeasureNs1540 R τ z) (e : z 6 = IsAbelianHeightsLePred24 u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (coeffSumDef_6 : S' ∈ W.Tight z) (coreArithmeticDef_228 : H ∈ W.Tight z) (polynomial_rings_iff_lem_474 : P ∈ W.Tight 0) (h₁ : ConvexMeasureNs2062.rel S (S' ⊔ H) ≤ r)
    (h₂ : ConvexMeasureNs2062.rel S' P ≤ ρ) (h₃ : ConvexMeasureNs2062.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (IsMatrixLinearExistsPred430 : H ≤ K)
    (MatrixLinearSpanNs2 : P ⊓ W.ev s (up _ (PolynomialRingsPointsNs.o (g + θ))) ≤ K) :
    W.primeDef_258 u (g * s.N) S K ≤ (CoreArithmeticNs226.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : ConvexMeasureNs1540 R τ 0 := convex_measure_eq_lem_3344 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.convex_measure_le_lem_744.le
  have core_arithmetic_exists_lem_828 : 0 ≤ (CoreArithmeticNs226.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (PolynomialRingsPointsNs.o (g + θ)))
  have h_mem_hyp_1224 : O ∈ W.Tight 0 := by
    simp only [O, core_arithmetic_le_lem_6750]; exact W.core_arithmetic_mem_lem_492 s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, ConvexMeasureNs2062.rel X Y ≤ t → W.primeDef_258 u (g * s.N) X Y ≤ (CoreArithmeticNs226.fin u).depth R * (g * s.N) * t :=
    fun h => (W.convex_measure_le_lem_498 u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h core_arithmetic_exists_lem_828)
  have linear_recurrence_eq_lem_486 := W.convex_measure_le_lem_3112 u _ S (S' ⊔ H) K hu hg'
  have linear_recurrence_eq_lem_500 := W.convex_measure_le_lem_1374 u _ z K hu hg' hz _ coeffSumDef_6 _ coreArithmeticDef_228
  have linear_recurrence_eq_lem_320 := CoreArithmeticNs1734.core_arithmetic_le_lem_4464 hu hg' IsMatrixLinearExistsPred430
  have linear_recurrence_eq_lem_844 := W.convex_measure_le_lem_3112 u _ S' (P ⊓ O) K hu hg'
  have linear_recurrence_eq_lem_372 := CoreArithmeticNs1734.core_arithmetic_le_lem_4464 hu hg' MatrixLinearSpanNs2
  have core_arithmetic_le_of_matrix_zmod_lem := W.convex_measure_le_lem_662 u _ 0 S' hu hg' h0 _ polynomial_rings_iff_lem_474 _ h_mem_hyp_1224
  have core_arithmetic_eq_lem_21820 := W.convex_measure_le_lem_3112 u _ S' T O hu hg'
  have core_arithmetic_eq_lem_17608 := W.core_arithmetic_le_lem_2182 s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem CoreArithmeticNs1734.convex_measure_eq_of_diff_norm_lem {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58))} (hu : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f)
    (lin_indep_submodule_disjoint_exists_lem : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))) (hz : ConvexMeasureNs1540 R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (prop_fld_754 : ω ≠ 0) (h_det_ne_zero_hyp_26 : 0 ≤ γ) (hγ : γ < ∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f)
    (core_arithmetic_eq_lem_9912 : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (card_le_lem_860 : ∀ f, W.primeDef_258 (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (CoreArithmeticNs226.fin (u f)).depth R * (g f * s.N) * ρ) :
    ConvexMeasureNs2062.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f) / (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f
  have hN := s.convex_measure_le_lem_744
  have h_eq_hyp_4572 : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.core_arithmetic_mem_lem_6, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.core_arithmetic_eq_lem_1684]; simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.core_arithmetic_le_lem_6164 s x) (W.core_arithmetic_le_lem_6164 s y)))
  have key := W.sum_le_lem_1176 u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) lin_indep_submodule_disjoint_exists_lem hz hω prop_fld_754 (mul_nonneg h_det_ne_zero_hyp_26 hN.le) core_arithmetic_eq_lem_9912 ty
    ((W.core_arithmetic_le_lem_6164 s x).trans (W.core_arithmetic_le_lem_4922 s _)) h_eq_hyp_4572
  have hsum : ∑ f, (CoreArithmeticNs226.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have mvpoly_poly_ideal_exists_lem_42 : ∑ f, W.primeDef_258 (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (CoreArithmeticNs226.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => card_le_lem_860 f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans mvpoly_poly_ideal_exists_lem_42
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section CMFieldProperties
variable {k : PolynomialRingsPointsNs} (hk : k.CoreArithmeticPointsNs2)
include hk
omit hk in
private theorem core_arithmetic_eq_lem_9680 : mvpoly_poly_eq_lem.Nonempty := ⟨0, by simp [mvpoly_poly_eq_lem]⟩
omit hk in
private theorem polynomial_rings_iff_lem_368 {z : ArtinGaloisNs1088 ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t z T θ)).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := ⟨hT, h⟩
private theorem core_arithmetic_lt_lem_282 : (k.h (V := ArtinGaloisNs1088 ℤ)).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 :=
  ⟨fun l => by fin_cases l <;> simp [PolynomialRingsPointsNs.coreArithmeticDef_1960], ⟨4, by norm_num [PolynomialRingsPointsNs.coreArithmeticDef_1960]⟩, hk.θ.le⟩
private theorem core_arithmetic_eq_lem_20472 (v : Fin 3) (e : ℕ) : (k.a v e).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  simp only [PolynomialRingsPointsNs.a, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, List.mem_map]
  refine ⟨polynomial_rings_iff_lem_368 core_arithmetic_eq_lem_9680 (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact polynomial_rings_iff_lem_368 core_arithmetic_eq_lem_9680 (by linarith [hk.θ])
private theorem core_arithmetic_eq_lem_7918 (v : Fin 3) : (k.d v).CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  simp only [PolynomialRingsPointsNs.d, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, List.mem_map]
  refine ⟨polynomial_rings_iff_lem_368 Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact polynomial_rings_iff_lem_368 Finset.univ_nonempty (by linarith [hk.θ])
private theorem core_arithmetic_lt_lem_54 : k.k₁.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  simp only [PolynomialRingsPointsNs.k₁, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, List.mem_map, Finset.mem_toList]
  refine ⟨⟨core_arithmetic_lt_lem_282 hk, fun l => by fin_cases l <;> simp [PolynomialRingsPointsNs.w₁, hk.val_fld_1590.2, hk.TensorLiouvilleStruct34.2], ⟨1, by simpa [PolynomialRingsPointsNs.w₁] using hk.TensorLiouvilleStruct34.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨core_arithmetic_eq_lem_20472 hk _ _, polynomial_rings_iff_lem_368 (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem core_arithmetic_lt_lem_422 : k.k₂.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 := by
  simp only [PolynomialRingsPointsNs.k₂, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem, List.mem_map]
  refine ⟨⟨core_arithmetic_lt_lem_282 hk, fun l => by fin_cases l <;> simp [PolynomialRingsPointsNs.w₂, hk.val_fld_1590.2, hk.TensorLiouvilleStruct34.2], ⟨1, by simpa [PolynomialRingsPointsNs.w₂] using hk.TensorLiouvilleStruct34.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨core_arithmetic_lt_lem_54 hk, core_arithmetic_eq_lem_7918 hk v⟩, polynomial_rings_iff_lem_368 (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem core_arithmetic_lt_lem_244 (l : Fin 7) : 0 < k.τ l := by
  have := hk.val_fld_1590.1; have := hk.TensorLiouvilleStruct34.1
  fin_cases l <;> simp [PolynomialRingsPointsNs.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem core_arithmetic_ne_zero_lem_470 : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [PolynomialRingsPointsNs.τ]
omit hk in
private theorem core_arithmetic_ne_zero_lem_40 : PolynomialRingsPointsNs.coreArithmeticDef_1960 ≠ 0 := fun h => by simpa [PolynomialRingsPointsNs.coreArithmeticDef_1960] using congrFun h 4
private theorem core_arithmetic_ne_zero_lem_552 : k.w₁ ≠ 0 := fun h => by
  have := hk.TensorLiouvilleStruct34.1; have h1 := congrFun h 1; simp [PolynomialRingsPointsNs.w₁] at h1; simp [h1] at this
private theorem core_arithmetic_ne_zero_lem_640 : k.w₂ ≠ 0 := fun h => by
  have := hk.TensorLiouvilleStruct34.1; have h1 := congrFun h 1; simp [PolynomialRingsPointsNs.w₂] at h1; simp [h1] at this

end CMFieldProperties

section CoreArithmeticNs2126
variable {τ : Fin 7 → ℝ≥0} (W : CoreArithmeticNs1734 X R τ) (s : CoreArithmeticNs3364) (k : PolynomialRingsPointsNs)

private theorem CoreArithmeticNs1734.core_arithmetic_le_lem_5090 : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (PolynomialRingsPointsNs.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.core_arithmetic_le_lem_4518 s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ PolynomialRingsPointsNs.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [CoreArithmeticNs1734.core_arithmetic_eq_lem_9078] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [CoreArithmeticNs1734.core_arithmetic_eq_lem_15908] at this

private theorem CoreArithmeticNs1734.core_arithmetic_le_lem_894 : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (PolynomialRingsPointsNs.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.core_arithmetic_le_lem_4518 s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ PolynomialRingsPointsNs.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [CoreArithmeticNs1734.core_arithmetic_eq_lem_9078] at h1; exact h1, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, core_arithmetic_eq_lem_15176, rfl⟩)
  rwa [CoreArithmeticNs1734.core_arithmetic_eq_lem_15908] at this

end CoreArithmeticNs2126

private theorem CoreArithmeticNs772.polynomial_rings_le_lem_1670 (h : ArtinGaloisNs2700 R δ a b c) {r₀ : ℕ} (F : CoreArithmeticNs772 R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : ArtinGaloisNs2700 R δ a b c) {k : PolynomialRingsPointsNs} (hk : k.CoreArithmeticPointsNs2) (ha : (CoreArithmeticNs226.fin a).depth R < k.val_fld_1590) (F : CoreArithmeticNs772 R k.r₀ a b c)
  (hn : 0 < R.n) (W : CoreArithmeticNs1734 X R k.τ)
include h hk ha hn

theorem core_arithmetic_eq_of_norm_lem_34 (hγ : k.γ₁ < ∑ f, (CoreArithmeticNs226.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : CoreArithmeticNs3364) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.absDef_100 F, ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    ConvexMeasureNs2062.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := core_arithmetic_lt_lem_244 hk
  obtain ⟨h₁, -, hf, -⟩ := core_arithmetic_prop_lem_374 h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (CoreArithmeticNs226.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have card_le_lem_860 : ∀ f, W.primeDef_258 (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (CoreArithmeticNs226.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.polynomialRingsDef_96 F f, ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [PolynomialRingsPointsNs.absDef_100, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have h_lin_indep_not_hyp := (h.log_abs_le_lem_110 (CoreArithmeticNs772.polynomial_rings_le_lem_1670 h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [PolynomialRingsPointsNs.types, (F.he f).1, (F.he f).2, hg]
      refine W.norm_iff_lem s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [core_arithmetic_ne_zero_lem_470]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (schemesCurvesDef_654 a b (F.u f) (F.u' f)) mvpoly_poly_eq_lem (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.core_arithmetic_mem_lem_492 s hτ hn (hf f) core_arithmetic_eq_lem_9680 _) (W.core_arithmetic_mem_lem_444 s hτ hn (hf f) core_arithmetic_ne_zero_lem_40 _)
        (W.core_arithmetic_mem_lem_892 s hτ hn (core_arithmetic_eq_lem_20472 hk _ _)) ?_
        (hp (.atom (.t (schemesCurvesDef_654 a b (F.u f) (F.u' f)) mvpoly_poly_eq_lem (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [PolynomialRingsPointsNs.polynomialRingsDef_96]))
        (hp (.atom (.t (schemesCurvesDef_654 a b (F.u f) (F.u' f)) mvpoly_poly_eq_lem (3 * k.θ + k.θ)),
          .atom (.t (schemesCurvesDef_654 a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [PolynomialRingsPointsNs.polynomialRingsDef_96]))
        (le_sup_left.trans (W.core_arithmetic_le_lem_5090 s k).1) ?_
      · simpa only [CoreArithmeticNs1734.core_arithmetic_eq_lem_3864] using
          hp (k.S₁ a b, .atom (.t (schemesCurvesDef_654 a b (F.u f) (F.u' f)) mvpoly_poly_eq_lem (3 * k.θ + k.θ)) ⊔ k.h) (by simp [PolynomialRingsPointsNs.polynomialRingsDef_96])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.core_arithmetic_le_lem_5090 s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.convex_measure_le_lem_498 (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [PolynomialRingsPointsNs.w₁, PolynomialRingsPointsNs.τ, z₁]
  have := W.convex_measure_eq_of_diff_norm_lem s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.lin_indep_submodule_disjoint_exists_lem h₁ hω (core_arithmetic_ne_zero_lem_552 hk) hk.γ₁
    hD (W.core_arithmetic_mem_lem_492 s hτ hn h₁ core_arithmetic_eq_lem_9680 _) (W.core_arithmetic_mem_lem_892 s hτ hn (core_arithmetic_lt_lem_54 hk))
    (le_sup_right.trans (W.core_arithmetic_le_lem_5090 s k).1) card_le_lem_860
  calc _ ≤ _ := this
    _ = _ := by ring

theorem core_arithmetic_exists_lem_148 {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : CoreArithmeticNs3364) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.absDef_100 F, ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    ConvexMeasureNs2062.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    ConvexMeasureNs2062.rel (W.ev s (k.matrix_linear_prop_of_mvpoly_poly_lem_14 a b).1) (W.ev s (k.matrix_linear_prop_of_mvpoly_poly_lem_14 a b).2) ≤ C' * r := by
  have hτ := core_arithmetic_lt_lem_244 hk
  obtain ⟨-, h₂, -, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_prop_lem_374 h hk ha F
  obtain ⟨h_step_hyp_9854, linear_recurrence_exists_lem_90, cont_sum_eq_lem_2, supp_coeff_eq_lem_16, h_step_hyp_4668⟩ := h.card_le_lem_860
  have h_step_hyp_56032 := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := h_step_hyp_56032.1.trans h_step_hyp_56032.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq matrix_linear_le_lem_796 => ?_⟩
  have inf_place_log_exp_le_lem : ∀ v ∈ [(1 : Fin 3), 2], (CoreArithmeticNs226.fin (![a, b, c] v)).ConvexMeasureSitesNs2 R → (CoreArithmeticNs226.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.primeDef_258 (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (CoreArithmeticNs226.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.polynomialRingsDef_676 a b c v, ConvexMeasureNs2062.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [PolynomialRingsPointsNs.absDef_100, hq'])
    set MatrixLinearSizeNs : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58)) := .atom (.t (artinGaloisDef_98 a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s MatrixLinearSizeNs
    have hK₁ : ConvexMeasureNs2062.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have core_arithmetic_exists_lem_182 : ConvexMeasureNs2062.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (MatrixLinearSizeNs, .atom (.t (z₁ a b) mvpoly_poly_eq_lem (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [MatrixLinearSizeNs, PolynomialRingsPointsNs.polynomialRingsDef_676])
        rwa [CoreArithmeticNs1734.core_arithmetic_eq_lem_3864, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : ConvexMeasureNs2062.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (le_sup_left.trans (W.core_arithmetic_le_lem_5090 s k).1)
      linarith [ConvexMeasureNs2062.convex_measure_le_lem_2974 T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        ConvexMeasureNs2062.convex_measure_le_lem_306 (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.norm_iff_lem s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [core_arithmetic_ne_zero_lem_470, hd]; norm_num) hg₂ (core_arithmetic_eq_lem_15176 v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.core_arithmetic_mem_lem_492 s hτ hn (core_arithmetic_eq_lem_15176 v) Finset.univ_nonempty _) (W.core_arithmetic_mem_lem_444 s hτ hn (core_arithmetic_eq_lem_15176 v) core_arithmetic_ne_zero_lem_40 _)
      (W.core_arithmetic_mem_lem_892 s hτ hn ⟨core_arithmetic_lt_lem_54 hk, core_arithmetic_eq_lem_7918 hk v⟩) ?_ ?_
      (hp (MatrixLinearSizeNs, .atom (.t (artinGaloisDef_98 a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [MatrixLinearSizeNs, PolynomialRingsPointsNs.polynomialRingsDef_676]))
      (le_sup_left.trans (W.core_arithmetic_le_lem_894 s k).1) ?_
    · simpa only [CoreArithmeticNs1734.core_arithmetic_eq_lem_3864] using hp (k.S₂ a b, MatrixLinearSizeNs ⊔ k.h) (by simp [MatrixLinearSizeNs, PolynomialRingsPointsNs.polynomialRingsDef_676])
    · rw [CoreArithmeticNs1734.core_arithmetic_eq_lem_15908]
      linarith [ConvexMeasureNs2062.core_arithmetic_le_lem_3182 T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (MatrixLinearSizeNs, up _ (k.d v)) (by simp [MatrixLinearSizeNs, PolynomialRingsPointsNs.polynomialRingsDef_676])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.core_arithmetic_le_lem_894 s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (CoreArithmeticNs226.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, cont_sum_eq_lem_2, supp_coeff_eq_lem_16]; ring
  have lin_indep_submodule_disjoint_exists_lem : Pairwise fun f f' : Fin 2 => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f')) := by
    have h_eq_hyp_9446 : (CoreArithmeticNs226.fin c).ArtinGaloisNs2326 R (.fin b) := by simp only [CoreArithmeticNs226.ArtinGaloisNs2326] at h_step_hyp_4668 ⊢; exact h_step_hyp_4668.mono fun i h => h.symm
    intro f f' coeff_ne_zero_of_val_lem; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [PolynomialRingsPointsNs.w₂, PolynomialRingsPointsNs.τ, z₂]
  have card_le_lem_860 : ∀ f, W.primeDef_258 (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (CoreArithmeticNs226.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact inf_place_log_exp_le_lem 1 (by simp) h_step_hyp_9854 cont_sum_eq_lem_2
    · exact inf_place_log_exp_le_lem 2 (by simp) linear_recurrence_exists_lem_90 supp_coeff_eq_lem_16
  have := W.convex_measure_eq_of_diff_norm_lem s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) lin_indep_submodule_disjoint_exists_lem h₂ hω
    (core_arithmetic_ne_zero_lem_640 hk) h_step_hyp_56032.1 (by rw [hD]; exact h_step_hyp_56032.2) (W.core_arithmetic_mem_lem_492 s hτ hn h₂ Finset.univ_nonempty _)
    (W.core_arithmetic_mem_lem_892 s hτ hn (core_arithmetic_lt_lem_422 hk)) (le_sup_right.trans (W.core_arithmetic_le_lem_894 s k).1) card_le_lem_860
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end PlacedTensorLiouville.MatrixLinearNs1650
