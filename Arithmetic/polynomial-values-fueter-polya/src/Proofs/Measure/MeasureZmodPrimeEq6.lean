module

public import Proofs.Measure.MeasureZmodPrime36

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
variable {A B C W X Y Z : AuxNs112 a}

theorem aux_eq_lem_15095 (A B : AuxNs112 a) : aux_sym_1324 A B = aux_sym_1324 B A := aux_sym_876 _ _
theorem aux_lem_31733 (A : AuxNs112 a) : aux_sym_1324 A A = aux_sym_2804 (A.f 0) ^ 2 := aux_sym_2604 _
theorem aux_sym_4739 (A : AuxNs112 a) : 0 ≤ aux_sym_1324 A A := by rw [aux_lem_31733]; positivity
theorem eq_of_nnreal_lem_153 (c : ℝ≥0) (A B : AuxNs112 a) : aux_sym_1324 (c • A) B = c * aux_sym_1324 A B := aux_sym_1725 c _ _
theorem eq_of_nnreal_lem_357 (c : ℝ≥0) (A B : AuxNs112 a) : aux_sym_1324 A (c • B) = c * aux_sym_1324 A B := eq_of_nnreal_lem_359 c _ _
theorem aux_eq_lem_14813 {A' B' : AuxNs112 a} (h : Eqv A A') (h' : Eqv B B') : aux_sym_1324 A B = aux_sym_1324 A' B' := by
  rw [aux_sym_1324, h.1, h'.1]
theorem aux_lem_25646 (A : AuxNs112 a) : Eqv A A := ⟨rfl, rfl⟩
theorem aux_lem_5075 (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem aux_lem_4045 (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem of_nnreal_lem_157 (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem aux_lem_74 {Z' : AuxNs112 a} (h : AuxNs3724 X Y Z) (h' : AuxNs3724 X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem of_nnreal_lem_451 (h : AuxNs415 A B) (c : ℝ≥0) : AuxNs415 (c • A) B := by
  simpa only [AuxNs112.nnreal_eq_lem] using h.smul c 1
theorem of_nnreal_lem_12 (h : AuxNs415 A B) (c : ℝ≥0) : AuxNs415 A (c • B) := (of_nnreal_lem_451 h.symm c).symm
theorem aux_eq_lem_4069 (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (hY : AuxNs415 Y W) : aux_sym_1324 W Z = aux_sym_1324 W X + aux_sym_1324 W Y := by
  rw [aux_eq_lem_15095 W, aux_eq_lem_15095 W, aux_eq_lem_15095 W, h.aux_sym_1324 hX hY]
theorem aux_lem_10587 (h : AuxNs3724 X Y Z) : AuxNs415 Z X := h.aux_sym_258 (aux_sym_9629 X) h.1.symm
theorem aux_lem_23503 (h : AuxNs3724 X Y Z) : AuxNs415 Z Y := h.aux_sym_258 h.1 (aux_sym_9629 Y)

theorem dist_eq_lem_143 (A B : AuxNs112 a) : dist (A.f 0) (B.f 0) ^ 2 = aux_sym_1324 A A + aux_sym_1324 B B - 2 * aux_sym_1324 A B := by
  rw [dist_lem, aux_lem_31733, aux_lem_31733]
theorem dist_eq_lem_158 (h : AuxNs415 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, A.aux_eq_lem_15784 (aux_lem_23404 0),
    B.aux_eq_lem_15784 (aux_lem_23404 0), h.aux_eq_lem_5502 (aux_lem_23404 0)]
theorem aux_lem_32579 (h : AuxNs415 A B) (h0 : aux_sym_1324 A A + aux_sym_1324 B B - 2 * aux_sym_1324 A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← dist_eq_lem_143] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((dist_eq_lem_158 h).trans hf)⟩
theorem aux_lem_2535 {X' Y' Z' : AuxNs112 a} (h : AuxNs3724 X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (aux_sym_5944 : Eqv Z Z') :
    AuxNs3724 X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← aux_sym_5944.1, h.2.1], by rw [← hX.2, ← hY.2, ← aux_sym_5944.2, h.2.2]⟩
theorem aux_lem_21017 (hAB : AuxNs415 A B) (hAC : AuxNs415 A C) (hBC : AuxNs415 B C) (h₁ : aux_sym_1324 C A = aux_sym_1324 A A + aux_sym_1324 B A)
    (h₂ : aux_sym_1324 C B = aux_sym_1324 A B + aux_sym_1324 B B) (h₃ : aux_sym_1324 C C = aux_sym_1324 A C + aux_sym_1324 B C) : AuxNs3724 A B C := by
  have hs := aux_lem_16033 hAB
  refine aux_lem_2535 hs (aux_lem_25646 _) (aux_lem_25646 _) (aux_lem_32579 (hs.aux_sym_258 hAC hBC) ?_)
  rw [hs.aux_sym_1324 hAC hBC, hs.aux_sym_1324 (aux_lem_10587 hs).symm (aux_lem_23503 hs).symm,
    aux_eq_lem_4069 hs (aux_sym_9629 A) hAB.symm, aux_eq_lem_4069 hs hAB (aux_sym_9629 B)]
  linarith [aux_eq_lem_15095 A C, aux_eq_lem_15095 B C]
theorem nnreal_lem_39 (h : AuxNs415 A B) : AuxNs3724 A ((0 : ℝ≥0) • B) A :=
  ⟨of_nnreal_lem_12 h 0, by simp, by simp⟩
theorem nnreal_lem_30 (h : AuxNs415 A B) (h0 : aux_sym_1324 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  aux_lem_32579 (of_nnreal_lem_12 h 0) (by simpa [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357] using h0)
theorem aux_lem_4954 {P D D' V R R' : AuxNs112 a} (h : AuxNs3724 P D R) (h' : AuxNs3724 P D' R') (hV : AuxNs3724 R V R') :
    AuxNs3724 D V D' := by
  have h_step_10213 := (aux_lem_10587 hV).symm
  have hP : ∀ {W}, AuxNs415 P W → AuxNs415 R W → AuxNs415 R' W → AuxNs415 D W ∧ AuxNs415 V W ∧ AuxNs415 D' W ∧
      aux_sym_1324 D' W = aux_sym_1324 D W + aux_sym_1324 V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.aux_lem_25335 h₁ h₂
    have hV' := hV.aux_lem_25335 h₂ h₃
    have hD' := h'.aux_lem_25335 h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.aux_sym_1324 h₁ hD, hV.aux_sym_1324 h₂ hV', h'.aux_sym_1324 h₁ hD']
  have a₁ := hP (aux_sym_9629 P) (aux_lem_10587 h) (aux_lem_10587 h')
  have a₂ := hP (aux_lem_10587 h).symm (aux_sym_9629 R) h_step_10213.symm
  have a₃ := hP (aux_lem_10587 h').symm h_step_10213 (aux_sym_9629 R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact aux_lem_21017 b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem tendsto_nhds_lem_260 {E : Type*} [MetricSpace E] [aux_sym_10020 E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => aux_sym_6129 (x n) (y n)) atTop (𝓝 (aux_sym_6129 x' y')) := by
  simpa only [Function.comp_def] using (continuous_lem_125.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_nhds_lem_123 {E : Type*} [MetricSpace E] [aux_sym_10020 E] [AuxNs355 E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_lem_69.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def AuxNs6770 (A : ℕ → AuxNs112 a) (B : AuxNs112 a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem aux_lem_315 (B : AuxNs112 a) : AuxNs6770 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem AuxNs6770.aux_sym_1324 {A : ℕ → AuxNs112 a} (h : AuxNs6770 A B) (W : AuxNs112 a) :
    Tendsto (fun n => aux_sym_1324 (A n) W) atTop (𝓝 (aux_sym_1324 B W)) :=
  tendsto_nhds_lem_260 h.1 tendsto_const_nhds
theorem AuxNs6770.aux_lem_31733 {A : ℕ → AuxNs112 a} (h : AuxNs6770 A B) :
    Tendsto (fun n => AuxNs112.aux_sym_1324 (A n) (A n)) atTop (𝓝 (AuxNs112.aux_sym_1324 B B)) :=
  tendsto_nhds_lem_260 h.1 h.1
theorem AuxNs6770.shift {A : ℕ → AuxNs112 a} (h : AuxNs6770 A B) (k : ℕ) : AuxNs6770 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem of_nnreal_lem_300 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → AuxNs112 a} (hc : Tendsto c atTop (𝓝 c')) (h : AuxNs6770 A B) :
    AuxNs6770 (fun n => c n • A n) (c' • B) :=
  ⟨(aux_sym_10020.continuous_lem_7.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (aux_sym_10020.continuous_lem_7.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem aux_lem_17148 {X Y Z : ℕ → AuxNs112 a} {X' Y' Z' : AuxNs112 a} (h : ∀ n, AuxNs3724 (X n) (Y n) (Z n))
    (h' : AuxNs3724 X' Y' Z') (hX : AuxNs6770 X X') (hY : AuxNs6770 Y Y') : AuxNs6770 Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendsto_nhds_lem_123 hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendsto_nhds_lem_123 hX.2 hY.2
theorem of_filter_lem_2 {X Y : ℕ → AuxNs112 a} {X' Y' : AuxNs112 a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_step_26865 : ∀ m n, AuxNs415 (X m) (X n)) (hXY : ∀ m n, AuxNs415 (X m) (Y n)) (h_step_16517 : ∀ m n, AuxNs415 (Y m) (Y n))
    (hX : AuxNs6770 X X') (hY : AuxNs6770 Y Y') : Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.of_tendsto_nhds_lem_27 (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => h_step_26865 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_step_16517 _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem aux_le_lem_1282 {R D π : AuxNs112 a} (hX : AuxNs3724 R D X) (hA : AuxNs3724 R C A) (h_step_27813 : AuxNs415 X A) (hR : AuxNs415 R π)
    (h_step_29364 : AuxNs415 X π) (h_step_54893 : AuxNs415 A π) : aux_sym_2739 X A π ≤ (aux_sym_1324 X π - aux_sym_1324 A π) / 2 + aux_sym_1324 C π := by
  have hD := hX.aux_lem_25335 hR h_step_29364
  have hC := hA.aux_lem_25335 hR h_step_54893
  have hXR := aux_lem_10587 hX
  have hXC := (hA.aux_lem_25335 hXR.symm h_step_27813.symm).symm
  have h := aux_le_lem_4097 (nnreal_lem_39 (aux_sym_9629 X)) hA hXR hXC (of_nnreal_lem_451 hXR 0) (of_nnreal_lem_451 hXC 0) π
  rw [aux_eq_lem_13723 hX hD, aux_eq_lem_5881 _ C, aux_eq_lem_13723 (nnreal_lem_39 hXC.symm).symm hC] at h
  linarith [hX.aux_sym_1324 hR hD, hA.aux_sym_1324 hR hC]
theorem aux_eq_lem_13148 (h : A.AuxNs5483) : A.S ^ 2 = (p - 1) ^ 2 * aux_sym_1324 A A / 2 := by
  classical
  have h₁ := (aux_sym_9629 A).aux_eq_lem_5563 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, aux_sym_2604] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem aux_le_lem_6200 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {P R : AuxNs112 a} (hP : P.AuxNs5483) (hR : R.AuxNs5483)
    (h : AuxNs415 P R) : (p + 1) * aux_sym_1324 P R ≤ p * aux_sym_1324 P P + aux_sym_1324 R R := by
  have h₁ := aux_le_lem_7613 hM P hR
  have h₂ : P.S ^ 2 ≤ aux_sym_10411 P R ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) h₁ 2
  rw [aux_eq_lem_13148 hP, aux_lem_21209 h, ← aux_lem_31733, ← aux_lem_31733] at h₂
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs4545
