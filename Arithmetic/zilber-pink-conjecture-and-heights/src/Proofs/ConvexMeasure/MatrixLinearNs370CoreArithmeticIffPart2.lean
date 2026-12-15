module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart32
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {Γ Δ : Type}

def core_arithmetic_iff_lem_206 {q : ℕ} (X : towerBound → ZMod q) : towerBound → ℤ := fun ω => ((X ω).val : ℤ)
def matrixLinearDef_666 (m : ℕ) (V : towerBound → ℤ) : towerBound → ZMod m := fun ω => (V ω : ZMod m)
def mvpolyPolyDef_12 {q : ℕ} (X : towerBound → ZMod q) (V : towerBound → ℤ) : towerBound → ZMod q := fun ω => X ω + (V ω : ZMod q)
def ConvexMeasureNs1482 (s : Sc) {m : ℕ} [NeZero m] (E : towerBound → ZMod m) (V : towerBound → ℤ) : Prop :=
  MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def ArtinGaloisNs1154 (s : Sc) (n C₀ : ℕ) (V : towerBound → ℤ) : Prop := Loc V ∧ ∀ p : PolynomialRingsNs922 C₀ s.J,
  ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def ConvexMeasureNs40 (J z : ℝ) (L : towerBound → ℤ) : Prop :=
  ∃ I, ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I ∧ ∀ A : Set ℤ, |convexMeasureDef_588 I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def expDef (z : ℝ) (l : ℕ) : towerBound → ℤ :=
  fun ω => core_arithmetic_iff_lem_206 (artinGaloisDef_50 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def expDef_64 (z : ℝ) (l : ℕ) : CombinatoricsGraphNs16 := val_iff_lem_8 (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  val_fld_4726 : ℕ
  val_fld_2586 : ℕ
  ne : val_iff_lem_8 q val_fld_4726 ≠ val_iff_lem_8 q' val_fld_2586
  g : ℕ → convexMeasureDef_312
  g_add : ∀ v v', g (v + v') = g v * g v'
  core_arithmetic_eq_lem_22754 : ∀ v, Renaming (g v).1 {val_iff_lem_8 q val_fld_4726, val_iff_lem_8 q' val_fld_2586}
  mvpolyPolyDef_502 : ∀ v : ℕ, convex_measure_eq_lem_1760 (g v) (artinGaloisDef_50 q val_fld_4726) = mvpolyPolyDef_12 (artinGaloisDef_50 q val_fld_4726) fun ω => v * core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' val_fld_2586) ω
  mvpolyPolyDef_312 : ∀ v, convex_measure_eq_lem_1760 (g v) (artinGaloisDef_50 q' val_fld_2586) = artinGaloisDef_50 q' val_fld_2586
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : towerBound → ZMod q := artinGaloisDef_50 q B.val_fld_4726
abbrev Y : towerBound → ZMod q' := artinGaloisDef_50 q' B.val_fld_2586
abbrev I : Finset CombinatoricsGraphNs16 := {val_iff_lem_8 q B.val_fld_4726, val_iff_lem_8 q' B.val_fld_2586}
theorem deriv_norm_eventually_lem [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B.X B.Y) := by
  exact convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 h _, ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 h' _, ConvexMeasureNs72.combinatorics_graph_le_lem_1764 B.ne⟩
theorem combinatorics_graph_eq_lem_6060 (h : 2 ≤ q) (h' : 2 ≤ q') :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B.X B.Y) (IsPrimeLePred116 B.I) ∧ IsConvexMeasureEqPred184 (IsPrimeLePred116 B.I) (mvpoly_poly_eq_lem_28 B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (ConvexMeasureNs72.coreArithmeticDef_646 h B.val_fld_4726).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (ConvexMeasureNs72.coreArithmeticDef_646 h' B.val_fld_2586).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem polynomial_rings_exists_lem_66 {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {val_fld_4726 val_fld_2586 : ℕ} (ne : val_iff_lem_8 q val_fld_4726 ≠ val_iff_lem_8 q' val_fld_2586) :
    ∃ B : Box q q', B.val_fld_4726 = val_fld_4726 ∧ B.val_fld_2586 = val_fld_2586 := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨val_fld_4726, val_fld_2586, ne, fun v => ConvexMeasureNs72.combinatoricsGraphDef_266 h ne v,
    fun v v' => by rw [Nat.cast_add, ConvexMeasureNs72.combinatorics_graph_eq_lem_4796], fun v => ConvexMeasureNs72.combinatorics_graph_eq_lem_2804 h ne v,
    fun v => ConvexMeasureNs72.combinatorics_graph_eq_lem_6000 h ne v, fun v => ConvexMeasureNs72.combinatorics_graph_eq_lem_2360 h ne v⟩, rfl, rfl⟩
theorem convex_measure_exists_lem_64 (q : ℕ) (I : Finset CombinatoricsGraphNs16) : ∃ l, val_iff_lem_8 q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem zmod_le_lem_72 (q l : ℕ) :
    DependsOn (artinGaloisDef_50 q l) (({val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  exact ConvexMeasureNs72.zmod_le_lem_72 q l
theorem convex_measure_exists_lem_20 (q l : ℕ) (I : Finset CombinatoricsGraphNs16) :
    ∃ (g : convexMeasureDef_312) (l' : ℕ), val_iff_lem_8 q l' ∉ I ∧ convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) = artinGaloisDef_50 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := disjoint_exists_lem_6 {val_iff_lem_8 q l} I
  have hm : convexMeasureDef_94 τ (val_iff_lem_8 q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (val_iff_lem_8 q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem disjoint_exists_lem_30 [Fintype Γ] {Z : towerBound → Δ} {V E₀ : towerBound → Γ} (hV : Loc V) (h₀ : MatrixLinearNs1134 E₀)
    (hi : Indep E₀ Z)
    (I : Finset CombinatoricsGraphNs16) : ∃ (E : towerBound → Γ) (U : Finset CombinatoricsGraphNs16), Disjoint I U ∧ MatrixLinearNs1134 E ∧ Indep E Z ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ card_abs_prod_le_lem (fun ω => E₀ ω ≠ V ω) ∧ IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z V) (IsPrimeLePred116 U)) := by
  exact ConvexMeasureNs72.disjoint_exists_lem_30 hV h₀ hi I
theorem ConvexMeasureNs1482.convex_measure_eq_lem_1760 {s : Sc} {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V)
    (hV : Loc V) (g : convexMeasureDef_312) :
    ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g V) := by
  exact ⟨h.1.convex_measure_eq_lem_1760 g, (convex_measure_eq_lem_3330 g (A := fun ω => E ω ≠ matrixLinearDef_666 m V ω)
    (ConvexMeasureNs72.convex_measure_eq_lem_6678 h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem convex_measure_ne_lem_50 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X V) ω ≠ core_arithmetic_iff_lem_206 X ω + V ω) ≤ m / q := by
  exact ConvexMeasureNs72.convex_measure_ne_lem_50 hX hi hm
theorem supp_abs_exists_lem {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : towerBound → ZMod q} {Z : towerBound → Δ}
    (hX : MatrixLinearNs1134 X) (hi : Indep X Z) : ∃ (E : towerBound → ZMod m) (Q : towerBound → Fin (q / m)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Q) ∧
      Indep (mvpoly_poly_eq_lem_28 E Q) Z ∧
      card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := ConvexMeasureNs72.convex_measure_eq_lem_3700 (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (ConvexMeasureNs72.zmodDef_224 (q / m)).symm
  exact ⟨E, fun ω => (ConvexMeasureNs72.zmodDef_224 _).symm (K ω), hE.comp (convex_measure_eq_lem_4216 e),
    ConvexMeasureNs72.convex_measure_eq_lem_6492 hi' fun _ _ h => congrArg e h, hτ⟩
private theorem convex_measure_le_lem_814 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, s.J ^ 20 ≤ s.ArtinGaloisStruct12 n C₀ ∧
    ∀ p : PolynomialRingsNs922 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [convex_measure_le_lem_2348 n h, convex_measure_eventually_lem_42 1] with s hs matrix_eq_zero_lem_168
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) matrix_eq_zero_lem_168]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem convex_measure_le_lem_1580 {J a q : ℝ} (matrix_eq_zero_lem_168 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h_step_hyp_48100 : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left h_step_hyp_48100 ha]
private theorem zmod_ne_lem_22 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (q : ℕ) [NeZero q]
    (X : towerBound → ZMod q)
    (c : ℤ), s.ArtinGaloisStruct12 n C₀ ≤ q → MatrixLinearNs1134 X → ∀ p : PolynomialRingsNs922 C₀ s.J, ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (fun ω => core_arithmetic_iff_lem_206 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [convex_measure_le_lem_814 n h, convex_measure_eventually_lem_42 2] with s hb matrix_eq_zero_lem_168 q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := convex_measure_le_lem_1580 matrix_eq_zero_lem_168 m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := ConvexMeasureNs72.abs_le_lem_580 (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (convex_measure_eq_lem_4216 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem zmod_le_lem_88 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (q : ℕ) [NeZero q]
    (X : towerBound → ZMod q),
    s.ArtinGaloisStruct12 n C₀ ≤ q → MatrixLinearNs1134 X → ArtinGaloisNs1154 s n C₀ (core_arithmetic_iff_lem_206 X) := by
  filter_upwards [zmod_ne_lem_22 n h, convex_measure_eventually_lem_42 0] with s hs matrix_eq_zero_lem_168 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 matrix_eq_zero_lem_168) 5])⟩
theorem ArtinGaloisNs1154.hat : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {n C₀ : ℕ} {V : towerBound → ℤ}, ArtinGaloisNs1154 s n C₀ V → ∀ p : PolynomialRingsNs922 C₀ s.J,
    ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), ConvexMeasureNs1482 s E V := by
  filter_upwards [convex_measure_eventually_lem_42 2] with s matrix_eq_zero_lem_168 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos matrix_eq_zero_lem_168, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem convex_measure_le_lem_1010 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_lem_2518, convex_measure_le_lem_3066 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ matrix_eq_zero_lem_168 τ N h0 hτ hN
  have ConvexMeasureNs1902 : 0 < s.J := by linarith
  have convexMeasureDef_642 := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 ConvexMeasureNs1902.le
  have core_arithmetic_le_lem_4728 : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 core_arithmetic_le_lem_4728 (by norm_num))
  have := ConvexMeasureNs72.log_le_lem_1468 h0 (hτ1.trans (pow_le_one₀ i0 core_arithmetic_le_lem_4728))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 ConvexMeasureNs1902.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ ConvexMeasureNs1902.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.convexMeasureDef_126 c ^ 2) ^ 2 := by
    rw [Sc.convexMeasureDef_126, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ ConvexMeasureNs1902, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact matrix_eq_zero_lem_168
  calc _ ≤ s.lam ^ c * s.convexMeasureDef_126 c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) convexMeasureDef_642.le
    _ = s.convexMeasureDef_126 c := by rw [Sc.convexMeasureDef_126, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ convexMeasureDef_642.ne', one_mul]
theorem ConvexMeasureNs40.core_arithmetic_eq_lem_236 {J z : ℝ} {L : towerBound → ℤ} (h : ConvexMeasureNs40 J z L) : Loc L := by
  exact h.imp fun _ h => convex_measure_iff_lem_274.2 h.1
open Classical in
private theorem convex_measure_iff_lem_352 {J z : ℝ} {L : towerBound → ℤ} : ConvexMeasureNs40 J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |card_abs_prod_le_lem (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, convex_measure_iff_lem_274.2 hI⟩, fun A => ?_⟩
    rw [← e, abs_eq_lem_698 fun _ _ e' => congrArg (· ∈ A) (convex_measure_iff_lem_274.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, convex_measure_iff_lem_274.1 hI, fun A => ?_⟩
    rw [e, ← abs_eq_lem_698 fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem polynomial_rings_le_lem_734 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem exp_mem_lem_8 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : card_abs_prod_le_lem (fun ω => expDef z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (polynomial_rings_le_lem_734 hz) l
  simp only [expDef, core_arithmetic_iff_lem_206, sub_eq_add_neg]
  rw [ConvexMeasureNs72.core_arithmetic_mem_of_zmod_lem_6 hX (ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [card_abs_prod_le_lem, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem exp_zmod_eventually_lem (z : ℝ) (l : ℕ) : Loc (expDef z l) := by
  exact Loc.comp ⟨_, ConvexMeasureNs72.zmod_le_lem_72 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem exp_abs_le_lem_14 {J z : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : ConvexMeasureNs40 J z (expDef z l) := by
  exact convex_measure_iff_lem_352.2 ⟨exp_zmod_eventually_lem z l, fun A => by
    rw [exp_mem_lem_8 hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 matrix_eq_zero_lem_168) 5⟩
set_option linter.unusedVariables false in
theorem exp_abs_le_lem_26 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : towerBound) : |(expDef z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((artinGaloisDef_50 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [expDef, core_arithmetic_iff_lem_206, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (artinGaloisDef_50 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem convex_measure_eventually_lem_32 (z : ℝ) (l : ℕ) :
    DependsOn (expDef z l) (({expDef_64 z l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (ConvexMeasureNs72.zmod_le_lem_72 _ l e)
theorem ConvexMeasureNs40.submoduleDef_50 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (z : ℝ) (L : towerBound → ℤ),
    s.CoreArithmeticNs2686 n C₀ ≤ z → ConvexMeasureNs40 s.J z L → ArtinGaloisNs1154 s n C₀ L := by
  filter_upwards [zmod_ne_lem_22 n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := convex_measure_iff_lem_352.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.ArtinGaloisStruct12 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (artinGaloisDef_50 _ 0) ⌊Real.exp z⌋₊ hq (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (polynomial_rings_le_lem_734 z0) 0) p
  exact (ConvexMeasureNs72.convex_measure_ne_lem_80 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) (V := matrixLinearDef_666 ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := ConvexMeasureNs72.abs_ne_lem_44 E (matrixLinearDef_666 _ (expDef z 0)) fun c => ((), c) ∈ A
      rw [← exp_mem_lem_8 z0 0] at a
      rw [ConvexMeasureNs72.convex_measure_eq_lem_6512 hE (ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [matrixLinearDef_666, expDef, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem ConvexMeasureNs40.conj {J z : ℝ} {L L' : towerBound → ℤ} (h : ConvexMeasureNs40 J z L) (h' : ConvexMeasureNs40 J z L') :
    ∃ g : convexMeasureDef_312, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := convex_measure_iff_lem_352.1 h
  obtain ⟨hL', h₂⟩ := convex_measure_iff_lem_352.1 h'
  exact (ConvexMeasureNs72.convex_measure_ne_lem_110 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def IsLogExpEventuallyPred (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem log_ne_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.CoreArithmeticNs2686 n C₀ ≤ z →
    expDef_64 (z / 2 + s.CoreArithmeticNs2686 n C₀) l ≠ expDef_64 (z - Real.log (IsLogExpEventuallyPred z)) l' →
    let X := expDef (z / 2 + s.CoreArithmeticNs2686 n C₀) l
    let Y := expDef (z - Real.log (IsLogExpEventuallyPred z)) l'
    let L := fun ω => X ω + IsLogExpEventuallyPred z * Y ω
    ConvexMeasureNs40 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : convexMeasureDef_312,
      card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PolynomialRingsNs922 C₀ s.J, ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E ∧ Indep E L ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [convex_measure_le_lem_814 n h, convex_measure_le_lem_2348 n h, convex_measure_le_lem_2518] with s hb hD ⟨t2, IsMatrixLinearExistsPred212, h_log_hyp_242⟩ z l l' hz coeff_ne_zero_of_val_lem
  intro X Y L
  have CoreArithmeticNs820 : (2 : ℝ) ≤ s.J := by linarith
  have h_le_hyp_2328 : (2 : ℝ) ≤ s.J ^ 20 := CoreArithmeticNs820.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_le_hyp_14784 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have constantZero : (0 : ℝ) < s.ArtinGaloisStruct12 n C₀ := by linarith [hb.1]
  have coreArithmeticDef_430 : Real.exp (s.CoreArithmeticNs2686 n C₀) = s.ArtinGaloisStruct12 n C₀ := Real.exp_log constantZero
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have h_coeff_ne_zero_hyp_14 : (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← coreArithmeticDef_430, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (IsLogExpEventuallyPred z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.CoreArithmeticNs2686 n C₀)⌋₊ + 1) / IsLogExpEventuallyPred z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, WittSubspaceNs1172, h₁, h₂⟩, polynomialRingsDef_92, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := ConvexMeasureNs72.combinatorics_graph_le_lem_2792 (D := s.ArtinGaloisStruct12 n C₀) (Q := IsLogExpEventuallyPred z)
    (B := ⌊Real.exp (z - Real.log (IsLogExpEventuallyPred z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) h_coeff_ne_zero_hyp_14
    (by rw [Real.exp_add, coreArithmeticDef_430]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := convex_measure_iff_lem_102.2
    ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (by omega) l, ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (by omega) l', ConvexMeasureNs72.combinatorics_graph_le_lem_1764 coeff_ne_zero_of_val_lem⟩
  have s1 := (convex_measure_le_lem_1580 CoreArithmeticNs820 zero_le_one (q := s.ArtinGaloisStruct12 n C₀) (by linarith [hb.1]) constantZero).2
  have d0 : 0 ≤ 1 / (s.ArtinGaloisStruct12 n C₀ : ℝ) := one_div_nonneg.2 constantZero.le
  simp only [div_eq_mul_inv] at f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 s1 d0
  refine ⟨convex_measure_iff_lem_352.2 ⟨ConvexMeasureNs72.convex_measure_eq_lem_6678 (exp_zmod_eventually_lem _ l) (exp_zmod_eventually_lem _ l') fun a b => a + IsLogExpEventuallyPred z * b,
    fun S => (ConvexMeasureNs72.abs_le_lem_2016 hk hu h₁ h₂ S).trans ?_⟩, fun v core_arithmetic_eq_lem_15176 => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := ConvexMeasureNs72.abs_ne_lem_40 hu v
    have s2 := (convex_measure_le_lem_1580 CoreArithmeticNs820 (by linarith : (0 : ℝ) ≤ s.J) (q := s.ArtinGaloisStruct12 n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) constantZero).2
    have := mul_le_mul (core_arithmetic_eq_lem_15176.trans h_log_hyp_242) linear_recurrence_eq_lem_836 (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have witt_subspace_eq_lem_2272 := (convex_measure_le_lem_1580 CoreArithmeticNs820 m0 (q := s.ArtinGaloisStruct12 n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_le_hyp_14784 m0]) constantZero).2
    obtain ⟨E, hE, hi, hτ⟩ := ConvexMeasureNs72.zmod_ne_lem_12 hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_le_hyp_2328 m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) polynomialRingsDef_92
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this witt_subspace_eq_lem_2272 ⊢
    linarith
end PlacedTensorLiouville.MatrixLinearNs370
