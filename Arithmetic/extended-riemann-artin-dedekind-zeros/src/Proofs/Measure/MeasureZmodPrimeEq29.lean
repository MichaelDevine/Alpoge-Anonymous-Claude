module

public import Proofs.Measure.MeasureZmodPrime113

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
theorem eq_of_nnreal_lem_153 (c : ℝ≥0) (A B : AuxNs112 a) : aux_sym_1324 (c • A) B = c * aux_sym_1324 A B :=
  aux_sym_1725 c _ _
theorem eq_of_nnreal_lem_357 (c : ℝ≥0) (A B : AuxNs112 a) : aux_sym_1324 A (c • B) = c * aux_sym_1324 A B :=
  eq_of_nnreal_lem_359 c _ _
theorem aux_eq_lem_14813 {A' B' : AuxNs112 a} (h : Eqv A A') (h' : Eqv B B') : aux_sym_1324 A B = aux_sym_1324 A' B' := by
  rw [aux_sym_1324, aux_sym_1324, h.1, h'.1]
theorem aux_lem_25646 (A : AuxNs112 a) : Eqv A A := ⟨rfl, rfl⟩
theorem aux_lem_5075 (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem aux_lem_4045 (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem of_nnreal_lem_157 (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem aux_lem_74 {Z' : AuxNs112 a} (h : AuxNs3724 X Y Z) (h' : AuxNs3724 X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem of_nnreal_lem_451 (h : AuxNs415 A B) (c : ℝ≥0) : AuxNs415 (c • A) B := by
  simpa only [AuxNs112.nnreal_eq_lem] using h.smul c 1
theorem of_nnreal_lem_12 (h : AuxNs415 A B) (c : ℝ≥0) : AuxNs415 A (c • B) := by
  simpa only [AuxNs112.nnreal_eq_lem] using h.smul 1 c
theorem aux_eq_lem_4069 (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (hY : AuxNs415 Y W) :
    aux_sym_1324 W Z = aux_sym_1324 W X + aux_sym_1324 W Y := by
  rw [aux_eq_lem_15095 W Z, h.aux_sym_1324 hX hY, aux_eq_lem_15095 X, aux_eq_lem_15095 Y]
theorem aux_lem_10587 (h : AuxNs3724 X Y Z) : AuxNs415 Z X := (Le.aux_sym_258 ⟨Y, h⟩).symm
theorem aux_lem_23503 (h : AuxNs3724 X Y Z) : AuxNs415 Z Y := aux_lem_10587 h.symm
theorem dist_eq_lem_143 (A B : AuxNs112 a) :
    dist (A.f 0) (B.f 0) ^ 2 = aux_sym_1324 A A + aux_sym_1324 B B - 2 * aux_sym_1324 A B := by
  rw [dist_lem, aux_lem_31733, aux_lem_31733]
theorem dist_eq_lem_158 (h : AuxNs415 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_lem, dist_lem, A.aux_eq_lem_15784 (aux_lem_23404 0), B.aux_eq_lem_15784 (aux_lem_23404 0),
      h.aux_eq_lem_5502 (aux_lem_23404 0)])
theorem aux_lem_32579 (h : AuxNs415 A B) (h0 : aux_sym_1324 A A + aux_sym_1324 B B - 2 * aux_sym_1324 A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (dist_eq_lem_143 A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [dist_eq_lem_158 h, e, dist_self])⟩
theorem aux_lem_2535 {X' Y' Z' : AuxNs112 a} (h : AuxNs3724 X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (aux_sym_5944 : Eqv Z Z') : AuxNs3724 X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← aux_sym_5944.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← aux_sym_5944.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem aux_lem_21017 (hAB : AuxNs415 A B) (hAC : AuxNs415 A C) (hBC : AuxNs415 B C)
    (h₁ : aux_sym_1324 C A = aux_sym_1324 A A + aux_sym_1324 B A) (h₂ : aux_sym_1324 C B = aux_sym_1324 A B + aux_sym_1324 B B)
    (h₃ : aux_sym_1324 C C = aux_sym_1324 A C + aux_sym_1324 B C) : AuxNs3724 A B C := by
  have s := aux_lem_16033 hAB
  have e := aux_lem_32579 (s.aux_sym_258 hAC hBC).symm (by
    linarith [aux_eq_lem_4069 s hAC hBC, s.aux_sym_1324 A.aux_sym_9629 hAB.symm, s.aux_sym_1324 hAB B.aux_sym_9629,
      aux_eq_lem_4069 s (aux_lem_10587 s).symm (aux_lem_23503 s).symm, aux_eq_lem_15095 A C,
      aux_eq_lem_15095 B C])
  exact ⟨hAB, e.1, e.2⟩
theorem nnreal_lem_39 (h : AuxNs415 A B) : AuxNs3724 A ((0 : ℝ≥0) • B) A :=
  ⟨of_nnreal_lem_12 h 0, by simp, by simp⟩
theorem nnreal_lem_30 (h : AuxNs415 A B) (h0 : aux_sym_1324 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  aux_lem_32579 (of_nnreal_lem_12 h 0) (by simpa [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357] using h0)
theorem aux_lem_4954 {P D D' V R R' : AuxNs112 a} (h : AuxNs3724 P D R) (h' : AuxNs3724 P D' R')
    (hV : AuxNs3724 R V R') : AuxNs3724 D V D' := by
  have h_step_9001 := (hV.aux_lem_25335 (aux_lem_10587 h) (aux_lem_10587 h')).symm
  have h_step_8360 := h.aux_lem_25335 h_step_9001 hV.1
  have h_step_39735 := (h'.aux_lem_25335 h.1 (h.aux_lem_25335 (aux_lem_10587 h').symm
    (aux_lem_10587 hV).symm).symm).symm
  have h_step_4329 := (h'.aux_lem_25335 h_step_9001 (aux_lem_23503 hV)).symm
  have lin : ∀ U, AuxNs415 P U → AuxNs415 D U → AuxNs415 V U → AuxNs415 D' U →
      aux_sym_1324 D' U = aux_sym_1324 D U + aux_sym_1324 V U := fun U hP hD hV' hD' => by
    have hR := h.aux_sym_258 hP hD
    linarith [hV.aux_sym_1324 hR hV', h.aux_sym_1324 hP hD, h'.aux_sym_1324 hP hD']
  exact aux_lem_21017 h_step_8360 h_step_39735 h_step_4329 (lin D h.1 D.aux_sym_9629 h_step_8360.symm h_step_39735.symm)
    (lin V h_step_9001 h_step_8360 V.aux_sym_9629 h_step_4329.symm)
    (lin D' h'.1 h_step_39735 h_step_4329 D'.aux_sym_9629)
private theorem tendsto_nhds_lem_260 {E : Type*} [MetricSpace E] [aux_sym_10020 E] [AuxNs355 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => aux_sym_6129 (x n) (y n)) atTop (𝓝 (aux_sym_6129 x' y')) := by
  simpa only [Function.comp_def] using (continuous_lem_125.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_nhds_lem_123 {E : Type*} [MetricSpace E] [aux_sym_10020 E] [AuxNs355 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (aux_sym_10020.continuous_lem_69.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def AuxNs6770 (A : ℕ → AuxNs112 a) (B : AuxNs112 a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem aux_lem_315 (B : AuxNs112 a) : AuxNs6770 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem AuxNs6770.aux_sym_1324 {A : ℕ → AuxNs112 a} (h : AuxNs6770 A B) (W : AuxNs112 a) :
    Tendsto (fun n => aux_sym_1324 (A n) W) atTop (𝓝 (aux_sym_1324 B W)) := tendsto_nhds_lem_260 h.1 tendsto_const_nhds
theorem AuxNs6770.aux_lem_31733 {A : ℕ → AuxNs112 a} (h : AuxNs6770 A B) :
    Tendsto (fun n => AuxNs112.aux_sym_1324 (A n) (A n)) atTop (𝓝 (AuxNs112.aux_sym_1324 B B)) := tendsto_nhds_lem_260 h.1 h.1
theorem AuxNs6770.shift {A : ℕ → AuxNs112 a} (h : AuxNs6770 A B) (k : ℕ) : AuxNs6770 (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem of_nnreal_lem_300 {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → AuxNs112 a} (hc : Tendsto c atTop (𝓝 c'))
    (h : AuxNs6770 A B) : AuxNs6770 (fun n => c n • A n) (c' • B) :=
  ⟨(aux_sym_10020.continuous_lem_7.tendsto _).comp (hc.prodMk_nhds h.1),
    (aux_sym_10020.continuous_lem_7.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem aux_lem_17148 {X Y Z : ℕ → AuxNs112 a} {X' Y' Z' : AuxNs112 a} (h : ∀ n, AuxNs3724 (X n) (Y n) (Z n))
    (h' : AuxNs3724 X' Y' Z') (hX : AuxNs6770 X X') (hY : AuxNs6770 Y Y') : AuxNs6770 Z Z' := by
  rw [AuxNs6770, h'.2.1, h'.2.2]
  exact ⟨(tendsto_nhds_lem_123 hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (tendsto_nhds_lem_123 hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem of_filter_lem_2 {X Y : ℕ → AuxNs112 a} {X' Y' : AuxNs112 a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_step_26865 : ∀ m n, AuxNs415 (X m) (X n)) (hXY : ∀ m n, AuxNs415 (X m) (Y n))
    (h_step_16517 : ∀ m n, AuxNs415 (Y m) (Y n)) (hX : AuxNs6770 X X') (hY : AuxNs6770 Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.of_tendsto_nhds_lem_27 (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => h_step_26865 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_step_16517 _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem aux_le_lem_1282 {R D π : AuxNs112 a} (hX : AuxNs3724 R D X) (hA : AuxNs3724 R C A) (h_step_27813 : AuxNs415 X A)
    (hR : AuxNs415 R π) (h_step_29364 : AuxNs415 X π) (h_step_54893 : AuxNs415 A π) :
    aux_sym_2739 X A π ≤ (aux_sym_1324 X π - aux_sym_1324 A π) / 2 + aux_sym_1324 C π := by
  have hRA := (aux_lem_10587 hA).symm
  have hDA := hX.aux_lem_25335 hRA h_step_27813
  have h_step_21017 := hX.aux_lem_25335 hR h_step_29364; have h_step_1631 := hA.aux_lem_25335 hR h_step_54893
  have sub := aux_le_lem_4097 hX (nnreal_lem_39 hDA.symm) hRA (of_nnreal_lem_12 hX.1 0) hDA
    (of_nnreal_lem_12 D.aux_sym_9629 0) π
  rw [aux_eq_lem_5881 R A, aux_eq_lem_13723 hA h_step_1631, aux_eq_lem_13723 (nnreal_lem_39 D.aux_sym_9629).symm h_step_21017] at sub
  linarith [hX.aux_sym_1324 hR h_step_21017, hA.aux_sym_1324 hR h_step_1631]
theorem aux_eq_lem_13148 (h : A.AuxNs5483) : A.S ^ 2 = (p - 1) ^ 2 * aux_sym_1324 A A / 2 := by
  classical
  have e := A.aux_sym_9629.aux_eq_lem_5563 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, aux_sym_2604] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem aux_le_lem_6200 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {P R : AuxNs112 a} (hP : P.AuxNs5483)
    (hR : R.AuxNs5483) (h : AuxNs415 P R) : (p + 1) * aux_sym_1324 P R ≤ p * aux_sym_1324 P P + aux_sym_1324 R R := by
  have le : P.S ^ 2 ≤ aux_sym_10411 P R ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_7613 hM P hR) 2
  rw [aux_eq_lem_13148 hP, aux_lem_21209 h, ← aux_lem_31733, ← aux_lem_31733] at le
  linear_combination (1 / 2 : ℝ) * le
end aux_sym_4249.aux_sym_1256.AuxNs4545
