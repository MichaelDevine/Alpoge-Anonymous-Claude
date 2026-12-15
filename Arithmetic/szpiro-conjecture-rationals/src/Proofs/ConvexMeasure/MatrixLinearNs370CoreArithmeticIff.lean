module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart13
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44
import Proofs.CoreArithmetic.ConvexMeasureNs72ConvexMeasureNe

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
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def expDef (z : ℝ) (l : ℕ) : towerBound → ℤ := fun ω => core_arithmetic_iff_lem_206 (artinGaloisDef_50 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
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
theorem deriv_norm_eventually_lem [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B.X B.Y) :=
  convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 h _, ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 h' _, ConvexMeasureNs72.combinatorics_graph_le_lem_1764 B.ne⟩
theorem combinatorics_graph_eq_lem_6060 (h : 2 ≤ q) (h' : 2 ≤ q') : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B.X B.Y) (IsPrimeLePred116 B.I) ∧ IsConvexMeasureEqPred184 (IsPrimeLePred116 B.I) (mvpoly_poly_eq_lem_28 B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (ConvexMeasureNs72.coreArithmeticDef_646 h _) (congrFun e ⟨val_iff_lem_8 q B.val_fld_4726, by simp⟩)
  · exact congrArg (ConvexMeasureNs72.coreArithmeticDef_646 h' _) (congrFun e ⟨val_iff_lem_8 q' B.val_fld_2586, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (ConvexMeasureNs72.coreArithmeticDef_646 h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (ConvexMeasureNs72.coreArithmeticDef_646 h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem polynomial_rings_exists_lem_66 {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {val_fld_4726 val_fld_2586 : ℕ} (ne : val_iff_lem_8 q val_fld_4726 ≠ val_iff_lem_8 q' val_fld_2586) :
    ∃ B : Box q q', B.val_fld_4726 = val_fld_4726 ∧ B.val_fld_2586 = val_fld_2586 :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨val_fld_4726, val_fld_2586, ne, fun v => ConvexMeasureNs72.combinatoricsGraphDef_266 h ne v, fun v v' => by rw [Nat.cast_add, ConvexMeasureNs72.combinatorics_graph_eq_lem_4796],
    fun v => ConvexMeasureNs72.combinatorics_graph_eq_lem_2804 h ne v, fun v => ConvexMeasureNs72.combinatorics_graph_eq_lem_6000 h ne v,
    fun v => ConvexMeasureNs72.combinatorics_graph_eq_lem_2360 h ne v⟩, rfl, rfl⟩
theorem convex_measure_exists_lem_64 (q : ℕ) (I : Finset CombinatoricsGraphNs16) : ∃ l, val_iff_lem_8 q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem zmod_le_lem_72 (q l : ℕ) : DependsOn (artinGaloisDef_50 q l) (({val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  ConvexMeasureNs72.zmod_le_lem_72 q l
theorem convex_measure_exists_lem_20 (q l : ℕ) (I : Finset CombinatoricsGraphNs16) :
    ∃ (g : convexMeasureDef_312) (l' : ℕ), val_iff_lem_8 q l' ∉ I ∧ convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) = artinGaloisDef_50 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := disjoint_exists_lem_6 {val_iff_lem_8 q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (convexMeasureDef_94 τ) (Finset.mem_singleton_self (val_iff_lem_8 q l))
  · rw [convex_measure_eq_lem_1760, hg]
    rfl

theorem disjoint_exists_lem_30 [Fintype Γ] {Z : towerBound → Δ} {V E₀ : towerBound → Γ} (hV : Loc V) (h₀ : MatrixLinearNs1134 E₀) (hi : Indep E₀ Z)
    (I : Finset CombinatoricsGraphNs16) : ∃ (E : towerBound → Γ) (U : Finset CombinatoricsGraphNs16), Disjoint I U ∧ MatrixLinearNs1134 E ∧ Indep E Z ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ card_abs_prod_le_lem (fun ω => E₀ ω ≠ V ω) ∧ IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z V) (IsPrimeLePred116 U)) :=
  ConvexMeasureNs72.disjoint_exists_lem_30 hV h₀ hi I
theorem ConvexMeasureNs1482.convex_measure_eq_lem_1760 {s : Sc} {m : ℕ} [NeZero m] {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V) (hV : Loc V) (g : convexMeasureDef_312) :
    ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g V) :=
  ⟨h.1.convex_measure_eq_lem_1760 g, (convex_measure_eq_lem_3330 g (ConvexMeasureNs72.convex_measure_eq_lem_6678 h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem convex_measure_ne_lem_50 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X V) ω ≠ core_arithmetic_iff_lem_206 X ω + V ω) ≤ m / q :=
  ConvexMeasureNs72.convex_measure_ne_lem_50 hX hi hm
theorem supp_abs_exists_lem {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X)
    (hi : Indep X Z) : ∃ (E : towerBound → ZMod m) (Q : towerBound → Fin (q / m)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Q) ∧ Indep (mvpoly_poly_eq_lem_28 E Q) Z ∧
      card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_lt_hyp_2190, hτ⟩ := ConvexMeasureNs72.convex_measure_eq_lem_3700 (m := m) rfl hX hi
  exact ⟨E, fun ω => (ConvexMeasureNs72.zmodDef_224 _).symm (K ω),
    hE.comp (convex_measure_eq_lem_4216 ((Equiv.refl _).prodCongr (ConvexMeasureNs72.zmodDef_224 _).symm)),
    ConvexMeasureNs72.convex_measure_eq_lem_6492 h_lt_hyp_2190 fun _ _ e => congrArg (Prod.map id (ConvexMeasureNs72.zmodDef_224 _).symm) e, hτ⟩
private theorem convex_measure_le_lem_814 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, s.J ^ 20 ≤ s.ArtinGaloisStruct12 n C₀ ∧
    ∀ p : PolynomialRingsNs922 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [convex_measure_le_lem_2348 n h, convex_measure_eventually_lem_42 1] with s hs matrix_eq_zero_lem_168
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) matrix_eq_zero_lem_168]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem convex_measure_le_lem_1580 {J a q : ℝ} (matrix_eq_zero_lem_168 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h_step_hyp_48100 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two matrix_eq_zero_lem_168 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem zmod_ne_lem_22 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (q : ℕ) [NeZero q] (X : towerBound → ZMod q)
    (c : ℤ), s.ArtinGaloisStruct12 n C₀ ≤ q → MatrixLinearNs1134 X → ∀ p : PolynomialRingsNs922 C₀ s.J, ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (fun ω => core_arithmetic_iff_lem_206 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [convex_measure_le_lem_814 n h, convex_measure_eventually_lem_42 2] with s hs matrix_eq_zero_lem_168 q _ X c hq hX p
  have hq' : (s.ArtinGaloisStruct12 n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_norm_lt_hyp_10 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := convex_measure_le_lem_1580 matrix_eq_zero_lem_168 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, h_exp_le_hyp_114⟩ := ConvexMeasureNs72.abs_le_lem_580 (Nat.cast_le.1 hm) hX (ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (convex_measure_eq_lem_4216 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (ConvexMeasureNs72.convex_measure_le_lem_1426 h_exp_le_hyp_114 fun ω e => by simp [matrixLinearDef_666, core_arithmetic_iff_lem_206, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem zmod_le_lem_88 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (q : ℕ) [NeZero q] (X : towerBound → ZMod q),
    s.ArtinGaloisStruct12 n C₀ ≤ q → MatrixLinearNs1134 X → ArtinGaloisNs1154 s n C₀ (core_arithmetic_iff_lem_206 X) := by
  filter_upwards [zmod_ne_lem_22 n h, convex_measure_eventually_lem_42 0] with s hs matrix_eq_zero_lem_168 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem ArtinGaloisNs1154.hat : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {n C₀ : ℕ} {V : towerBound → ℤ}, ArtinGaloisNs1154 s n C₀ V → ∀ p : PolynomialRingsNs922 C₀ s.J,
    ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), ConvexMeasureNs1482 s E V := by
  filter_upwards [convex_measure_eventually_lem_42 2] with s matrix_eq_zero_lem_168 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem convex_measure_le_lem_1010 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_lem_3066 3 (4 * c), convex_measure_eventually_lem_42 1, convex_measure_eventually_lem_46 1] with s hc matrix_eq_zero_lem_168 hl τ N h0 hτ hN
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ matrix_eq_zero_lem_168
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (ConvexMeasureNs72.log_le_lem_1468 h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have h_le_hyp_11726 : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h_lt_hyp_1466 (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.convexMeasureDef_126 c := by rw [Sc.convexMeasureDef_126, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem ConvexMeasureNs40.core_arithmetic_eq_lem_236 {J z : ℝ} {L : towerBound → ℤ} (h : ConvexMeasureNs40 J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, convex_measure_iff_lem_274.2 hI⟩
open Classical in
private theorem convex_measure_iff_lem_352 {J z : ℝ} {L : towerBound → ℤ} : ConvexMeasureNs40 J z L ↔ Loc L ∧ ∀ A : Set ℤ, |card_abs_prod_le_lem (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset CombinatoricsGraphNs16}, DependsOn L (I : Set CombinatoricsGraphNs16) → ∀ A : Set ℤ,
      card_abs_prod_le_lem (fun ω => L ω ∈ A) = convexMeasureDef_588 I fun ω => L ω ∈ A := fun hI A => abs_eq_lem_698 fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, convex_measure_iff_lem_274.2 hI⟩, fun A => count (convex_measure_iff_lem_274.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, convex_measure_iff_lem_274.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem polynomial_rings_le_lem_734 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem exp_mem_lem_8 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : card_abs_prod_le_lem (fun ω => expDef z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (polynomial_rings_le_lem_734 hz) l
  refine (ConvexMeasureNs72.convex_measure_eq_lem_3454 hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((ConvexMeasureNs72.zmod_mem_lem_20 _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem exp_zmod_eventually_lem (z : ℝ) (l : ℕ) : Loc (expDef z l) :=
  Loc.comp ⟨_, zmod_le_lem_72 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem exp_abs_le_lem_14 {J z : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : ConvexMeasureNs40 J z (expDef z l) :=
  convex_measure_iff_lem_352.2 ⟨exp_zmod_eventually_lem z l, fun A => by rw [exp_mem_lem_8 hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem exp_abs_le_lem_26 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : towerBound) : |(expDef z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (artinGaloisDef_50 (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |expDef z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [expDef, core_arithmetic_iff_lem_206, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem convex_measure_eventually_lem_32 (z : ℝ) (l : ℕ) : DependsOn (expDef z l) (({expDef_64 z l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun _ _ e => by simp only [expDef, core_arithmetic_iff_lem_206, zmod_le_lem_72 _ l e]
theorem ConvexMeasureNs40.submoduleDef_50 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (z : ℝ) (L : towerBound → ℤ),
    s.CoreArithmeticNs2686 n C₀ ≤ z → ConvexMeasureNs40 s.J z L → ArtinGaloisNs1154 s n C₀ L := by
  filter_upwards [zmod_ne_lem_22 n h, convex_measure_le_lem_2348 n h, convex_measure_eventually_lem_10 1] with s hs hD ht z L hz hL
  have h_step_hyp_21172 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.core_arithmetic_eq_lem_236, fun p => ?_⟩
  have hq : s.ArtinGaloisStruct12 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.ArtinGaloisStruct12 n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (polynomial_rings_le_lem_734 h_step_hyp_21172) 0) p
  obtain ⟨I, hI, hI'⟩ := ConvexMeasureNs72.CoreArithmeticStruct82 (exp_zmod_eventually_lem z 0) hL.core_arithmetic_eq_lem_236
  obtain ⟨g, -, hg⟩ := combinatorics_graph_ne_lem_72 hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [exp_mem_lem_8 h_step_hyp_21172]
    exact (abs_sub_le_iff.1 ((convex_measure_iff_lem_352.1 hL).2 A)).2
  replace hτ := (convex_measure_eq_lem_3330 g (ConvexMeasureNs72.convex_measure_eq_lem_6678 hE.1 (exp_zmod_eventually_lem z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨convex_measure_eq_lem_1760 g E, hE.convex_measure_eq_lem_1760 g, le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [matrixLinearDef_666, ← not_not.1 h₂]
  exact h₁
theorem ConvexMeasureNs40.conj {J z : ℝ} {L L' : towerBound → ℤ} (h : ConvexMeasureNs40 J z L) (h' : ConvexMeasureNs40 J z L') :
    ∃ g : convexMeasureDef_312, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := ConvexMeasureNs72.CoreArithmeticStruct82 h.core_arithmetic_eq_lem_236 h'.core_arithmetic_eq_lem_236
  obtain ⟨g, -, hg⟩ := combinatorics_graph_ne_lem_72 hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((convex_measure_iff_lem_352.1 h).2 A), abs_sub_le_iff.1 ((convex_measure_iff_lem_352.1 h').2 A)]
  exact ⟨g, hg⟩
def IsLogExpEventuallyPred (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem log_ne_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (z : ℝ) (l l' : ℕ), 30 * s.CoreArithmeticNs2686 n C₀ ≤ z →
    expDef_64 (z / 2 + s.CoreArithmeticNs2686 n C₀) l ≠ expDef_64 (z - Real.log (IsLogExpEventuallyPred z)) l' →
    let X := expDef (z / 2 + s.CoreArithmeticNs2686 n C₀) l
    let Y := expDef (z - Real.log (IsLogExpEventuallyPred z)) l'
    let L := fun ω => X ω + IsLogExpEventuallyPred z * Y ω
    ConvexMeasureNs40 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : convexMeasureDef_312,
      card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PolynomialRingsNs922 C₀ s.J, ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E ∧ Indep E L ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [convex_measure_le_lem_814 n h, convex_measure_eventually_lem_42 2, convex_measure_le_lem_2518] with s hs matrix_eq_zero_lem_168 hpos z l l' hz ne X Y L
  set D : ℝ := (s.ArtinGaloisStruct12 n C₀ : ℝ)
  have h_norm_lt_hyp_10 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h_step_hyp_44514 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have coreArithmeticDef_430 : Real.exp (s.CoreArithmeticNs2686 n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.CoreArithmeticNs2686 n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← coreArithmeticDef_430, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < IsLogExpEventuallyPred z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have complexAnalyticDef_58 : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := ConvexMeasureNs72.combinatorics_graph_le_lem_2792 hD hx (A := ⌊Real.exp (z / 2 + s.CoreArithmeticNs2686 n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (IsLogExpEventuallyPred z))⌋₊) (Q := IsLogExpEventuallyPred z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, coreArithmeticDef_430]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), complexAnalyticDef_58]) (by rw [complexAnalyticDef_58]) rfl
  have : NeZero (IsLogExpEventuallyPred z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.CoreArithmeticNs2686 n C₀)⌋₊ + 1) / IsLogExpEventuallyPred z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (l := l) (by omega), ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (l := l') (by omega),
    ConvexMeasureNs72.combinatorics_graph_le_lem_1764 ne⟩
  have small := (convex_measure_le_lem_1580 matrix_eq_zero_lem_168 zero_le_one (h_norm_lt_hyp_10 1 (by linarith)) hD0).2
  have core_arithmetic_eq_lem_18972 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨convex_measure_iff_lem_352.2 ⟨ConvexMeasureNs72.convex_measure_eq_lem_6678 (exp_zmod_eventually_lem _ l) (exp_zmod_eventually_lem _ l') fun a b => a + IsLogExpEventuallyPred z * b, fun A =>
    (ConvexMeasureNs72.abs_le_lem_2016 rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v core_arithmetic_eq_lem_15176 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := ConvexMeasureNs72.abs_ne_lem_40 hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (convex_measure_le_lem_1580 matrix_eq_zero_lem_168 (abs_nonneg (v : ℝ)) (h_norm_lt_hyp_10 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two matrix_eq_zero_lem_168 5)
    obtain ⟨hm₁, hm₂⟩ := convex_measure_le_lem_1580 matrix_eq_zero_lem_168 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := ConvexMeasureNs72.zmod_ne_lem_12 rfl (Nat.cast_le.1 hm₁) hXY
    have h_lt_hyp_1466 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end PlacedTensorLiouville.MatrixLinearNs370
