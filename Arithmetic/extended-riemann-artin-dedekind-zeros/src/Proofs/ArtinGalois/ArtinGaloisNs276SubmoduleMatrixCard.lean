module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def IsSubmoduleMatrixCardExistsPred (h : Ext L) (K : Finset CombinatoricsGraphNs16) : Set h.W.M.F := {x | ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs26 K x}

def artinGaloisDef_1328 (h : Ext L) (K : Finset CombinatoricsGraphNs16) : Set h.W.M.F := {x | ConvexMeasureConeNs26 K x}

theorem artin_galois_prop_lem_1392 (K : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs22 (IsSubmoduleMatrixCardExistsPred h K) where
  zero := ⟨fun p _ => (CoreArithmeticNs3666.convex_measure_eq_zero_lem_578 p).le, (closed_disjoint_abs_exists_lem K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (closed_disjoint_abs_exists_lem K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.convex_measure_prop_lem_88 h).2.1 x y hx.1 hy.1, (closed_disjoint_abs_exists_lem K).1.box x hx.2 y hy.2⟩

theorem artin_galois_mem_lem_1288 (K : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs22 (artinGaloisDef_1328 h K) := (closed_disjoint_abs_exists_lem K).1

theorem disjoint_eq_zero_lem_4 {K K' : Finset CombinatoricsGraphNs16} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ IsSubmoduleMatrixCardExistsPred h K) : x ∈ IsSubmoduleMatrixCardExistsPred h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem artin_galois_prop_of_prime_zmod_lem_20 {K K' : Finset CombinatoricsGraphNs16} (hd : Disjoint K K') : ∀ x ∈ IsSubmoduleMatrixCardExistsPred h K, ∀ y ∈ artinGaloisDef_1328 h K', tensorLiouvilleDef_126 x y = 0 := by
  haveI := h.artin_galois_eq_lem_1964
  intro x hx y hy
  exact convex_measure_eq_zero_of_disjoint_lem_2 hd hx.1 hx.2 hy

theorem sum_prod_mem_of_mvpoly_poly_lem {K K' : Finset CombinatoricsGraphNs16} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ IsSubmoduleMatrixCardExistsPred h K)
    (hx' : x' ∈ IsSubmoduleMatrixCardExistsPred h K) (hy : y ∈ artinGaloisDef_1328 h K') (hy' : y' ∈ artinGaloisDef_1328 h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  convex_measure_eq_lem_2002 (artin_galois_prop_lem_1392 K) (artin_galois_mem_lem_1288 K') (artin_galois_prop_of_prime_zmod_lem_20 hd) hx hx' hy hy'

theorem artin_galois_eq_lem_1818 (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]

theorem convex_measure_mem_lem_478 (g : convexMeasureDef_312) (x : h.W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  unfold norm_integral_eq_of_measurable_lem
  conv_lhs => rw [← convex_measure_eq_zero_lem_972 (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure CoreArithmeticNs822 (h : Ext L) (I' : Finset CombinatoricsGraphNs16) (y : h.W.M.F) where
  σ : ℕ → convexMeasureDef_312
  J : ℕ → Finset CombinatoricsGraphNs16
  abs_eq_zero_fld : ∀ j, ConvexMeasureConeNs26 (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun j j' => Disjoint (J j) (J j')
  core_arithmetic_eq_lem_22754 : ∀ j, ∃ K : Finset CombinatoricsGraphNs16, Renaming (σ j).1 K ∧ Disjoint I' K

theorem disjoint_exists_lem_62 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {y : h.W.M.F} (hy : ConvexMeasureConeNs26 I y) :
    Nonempty (CoreArithmeticNs822 h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := disjoint_exists_lem_14 (I := I') (I₁ := I) hd.symm ∅
  have matrix_eq_zero_lem_168 : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.core_arithmetic_eq_lem_5888 j)
  refine ⟨⟨σ, J, fun j => ?_, matrix_eq_zero_lem_168, hc.lin_indep_submodule_disjoint_exists_lem, fun j => ⟨I ∪ J j, (CombinatoricsGraphNs702.renaming (hc.convex_measure_eq_lem_6174 j)).1, ?_⟩⟩⟩
  · have := ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (by rwa [Finset.empty_union]) (hc.convex_measure_eq_lem_6174 j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.disjoint_fld, (matrix_eq_zero_lem_168 j).symm⟩

namespace CoreArithmeticNs822
variable {I' : Finset CombinatoricsGraphNs16} {y : h.W.M.F} (F : CoreArithmeticNs822 h I' y)

theorem polynomial_rings_exists_lem {X : Type} [MulAction convexMeasureDef_312 X] {x : X} (hx : ConvexMeasureConeNs26 I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.core_arithmetic_eq_lem_22754 j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset CombinatoricsGraphNs16 := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := MatrixLinearNs370.abs_eq_zero_lem_246 F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem artin_galois_eq_zero_lem_536 : F.P 0 = 0 := rfl

theorem artin_galois_eq_lem_10510 (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem artin_galois_subset_lem_52 (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem artin_galois_subset_lem_24 (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [artin_galois_subset_lem_52]; exact Finset.subset_union_right

theorem disjoint_subset_lem (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [artin_galois_subset_lem_52]; exact Finset.subset_union_left

theorem disjoint_eq_lem_10 (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem disjoint_eq_lem_34 (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.lin_indep_submodule_disjoint_exists_lem (Finset.mem_range.1 hj).ne

theorem artin_galois_mem_lem_714 (n : ℕ) : norm_integral_eq_of_measurable_lem (F.c n) = norm_integral_eq_of_measurable_lem y := convex_measure_mem_lem_478 _ _

theorem artin_galois_mem_lem_470 (n : ℕ) : F.c n ∈ artinGaloisDef_1328 h (F.J n) := F.abs_eq_zero_fld n

variable (h_le_hyp_5110 : ConvexMeasureConeNs14 y)
include h_le_hyp_5110

theorem matrix_linear_mem_lem_932 (n : ℕ) : F.c n ∈ IsSubmoduleMatrixCardExistsPred h (F.J n) := ⟨h_le_hyp_5110.g (F.σ n), F.abs_eq_zero_fld n⟩

theorem abs_mem_lem_258 (n : ℕ) : F.P n ∈ IsSubmoduleMatrixCardExistsPred h (F.K n) := by
  induction n with
  | zero => exact (artin_galois_prop_lem_1392 _).zero
  | succ n ih =>
    rw [artin_galois_eq_lem_10510]
    exact (artin_galois_prop_lem_1392 _).box _ (disjoint_eq_zero_lem_4 (F.artin_galois_subset_lem_24 n) ih) _ (disjoint_eq_zero_lem_4 (F.disjoint_subset_lem n) (F.matrix_linear_mem_lem_932 h_le_hyp_5110 n))

theorem abs_eq_lem_1446 (n : ℕ) : norm_integral_eq_of_measurable_lem (F.P n) ^ 2 = n * norm_integral_eq_of_measurable_lem y ^ 2 := by
  induction n with
  | zero => simp [artin_galois_eq_zero_lem_536, norm_integral_eq_of_measurable_lem]
  | succ n ih =>
    have := (sum_prod_mem_of_mvpoly_poly_lem (F.disjoint_eq_lem_34 n) (F.abs_mem_lem_258 h_le_hyp_5110 n) (F.abs_mem_lem_258 h_le_hyp_5110 n) (F.artin_galois_mem_lem_470 n) (F.artin_galois_mem_lem_470 n)).2.1
    rw [← convex_measure_eq_zero_lem_266, artin_galois_eq_lem_10510]
    change tensorLiouvilleDef_126 (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266, ih, F.artin_galois_mem_lem_714]
    push_cast; ring

variable {z : h.W.M.F} (hz : ConvexMeasureConeNs26 I' z)
include hz

theorem artin_galois_eq_lem_5620 (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.disjoint_eq_lem_10 (n + 1)
  have e := (sum_prod_mem_of_mvpoly_poly_lem hd (disjoint_eq_zero_lem_4 (F.artin_galois_subset_lem_24 n) (F.abs_mem_lem_258 h_le_hyp_5110 n)) (disjoint_eq_zero_lem_4 (F.disjoint_subset_lem n) (F.matrix_linear_mem_lem_932 h_le_hyp_5110 n))
    ((artin_galois_mem_lem_1288 I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← artin_galois_eq_lem_10510]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← convex_measure_mem_lem_142, one_smul]

theorem artin_galois_eq_lem_1082 (n : ℕ) : tensorLiouvilleDef_126 (F.s z n) (F.a z n) = n * norm_integral_eq_of_measurable_lem z ^ 2 := by
  have hd := F.disjoint_eq_lem_10 (n + 1)
  have e := (sum_prod_mem_of_mvpoly_poly_lem hd (disjoint_eq_zero_lem_4 (F.artin_galois_subset_lem_24 n) (F.abs_mem_lem_258 h_le_hyp_5110 n)) (disjoint_eq_zero_lem_4 (F.disjoint_subset_lem n) (F.matrix_linear_mem_lem_932 h_le_hyp_5110 n))
    ((artin_galois_mem_lem_1288 I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, artin_galois_prop_of_prime_zmod_lem_20 (F.disjoint_eq_lem_34 n) _ (F.abs_mem_lem_258 h_le_hyp_5110 n) _ (F.artin_galois_mem_lem_470 n), convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.disjoint_eq_lem_10 (n + 1)
  have e := (sum_prod_mem_of_mvpoly_poly_lem hd (disjoint_eq_zero_lem_4 (F.disjoint_subset_lem n) (F.matrix_linear_mem_lem_932 h_le_hyp_5110 n)) (disjoint_eq_zero_lem_4 (F.artin_galois_subset_lem_24 n) (F.abs_mem_lem_258 h_le_hyp_5110 n))
    (artin_galois_mem_lem_1288 I').zero ((artin_galois_mem_lem_1288 I').smul t z hz)).2.2
  rw [convex_measure_eq_lem_2852, artin_galois_eq_lem_1818] at e
  rw [e, convex_measure_eq_lem_5090 (F.c n), artin_galois_eq_lem_10510]

theorem artin_galois_eq_lem_9828 (n : ℕ) (t : ℝ≥0) : ConvexMeasureConeNs26 (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (closed_disjoint_abs_exists_lem _).1.box _ ((F.abs_mem_lem_258 h_le_hyp_5110 n).2.mono Finset.subset_union_left) _
    (((artin_galois_mem_lem_1288 I').smul t z hz).mono Finset.subset_union_right)

theorem artin_galois_eq_lem_10428 (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * norm_integral_eq_of_measurable_lem y ^ 2 := by
  have e := (sum_prod_mem_of_mvpoly_poly_lem (F.disjoint_eq_lem_10 N) (F.abs_mem_lem_258 h_le_hyp_5110 N) (artin_galois_prop_lem_1392 _).zero
    ((artin_galois_mem_lem_1288 I').smul (N : ℝ≥0) z hz) ((artin_galois_mem_lem_1288 I').smul (N : ℝ≥0) z hz)).1
  rw [artin_galois_eq_lem_1818, dist_self] at e
  unfold s
  rw [e, ← F.abs_eq_lem_1446 h_le_hyp_5110 N]
  simp [norm_integral_eq_of_measurable_lem]

omit h_le_hyp_5110 in
theorem artin_galois_eq_lem_1032 (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [convex_measure_eq_lem_3814, F.polynomial_rings_exists_lem hz]; rfl

omit h_le_hyp_5110 hz in
theorem artin_galois_le_lem_368 (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, artin_galois_eq_zero_lem_536, artin_galois_eq_lem_1818]
  simp

omit h_le_hyp_5110 hz in
theorem artin_galois_prop_lem_1726 {z : h.W.M.F} {r o : ℝ} (h_le_hyp_2508 : PolynomialRingsNs1660 h r o y) (h_norm_le_hyp_36 : PolynomialRingsNs1660 h r o z) {n : ℕ} (hn : 1 ≤ n) :
    PolynomialRingsNs1660 h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := h_le_hyp_2508
  obtain ⟨z₀, hz₀, h_norm_lt_hyp_44⟩ := h_norm_le_hyp_36
  set Q : ℕ → h.W.M.F := MatrixLinearNs370.abs_eq_zero_lem_246 fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, ConvexMeasureExactNs (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at this
      simpa [hQ, MatrixLinearNs370.abs_eq_zero_lem_246] using this
    | succ k ih =>
      have hk : ConvexMeasureExactNs (F.σ k • y₀) r := by
        rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact ConvexMeasureBasicNs2.galois_le_lem_8 h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have h_step_hyp_19510 : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [artin_galois_eq_zero_lem_536, hQ, MatrixLinearNs370.abs_eq_zero_lem_246]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            convex_measure_eq_lem_7224 _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have core_arithmetic_le_lem_1142 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := convex_measure_eq_lem_7224 _ _ _ _
        _ ≤ n * o + n * o := by
            rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
            have := h_step_hyp_19510 n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end CoreArithmeticNs822

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276
