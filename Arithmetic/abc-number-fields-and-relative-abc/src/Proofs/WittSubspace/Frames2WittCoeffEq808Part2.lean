import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart5

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceWittNs2

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeff_eq_lem_808 {x y : WittSubspaceNs46 p} {n : ℕ} (hn : 0 < n) (h : (p : WittSubspaceNs46 p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem witt_subspace_prop_of_matrix_lem_18 {A σ : Type} {w w' : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : WittSubspaceNs46 p) ^ n ∣ w α l - w' α l) : IsFrame w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeff_eq_lem_808 hn (h α l)
  unfold IsFrame
  rw [← e]
  exact hw

theorem witt_subspace_eq_lem_2660 {A : Type} {r : A → WittSubspaceNs46 p} (a : A) (ha : r a = 1) :
    IsFrame (matrixDef_364 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [matrixDef_364, ha] at this

theorem sum_eq_lem_2584 (h_step_hyp_27402 : IsWittTeichmullerPrimeExistsPred2) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → WittSubspaceNs46 p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → AlgClosureLoc6 p),
      (∀ a, (p : WittSubspaceNs46 p) ^ n ∣ r a - wittTeichmullerSumDef k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => h_step_hyp_27402 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : wittTeichmullerSumDef (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [wittTeichmullerSumDef, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : WittSubspaceNs46 p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            WittSubspaceNs46 p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem sum_le_lem_600 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (MatrixLinearNs370.core_arithmetic_prop_lem_1546 s u) (MatrixLinearNs370.core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold MatrixLinearNs370.core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem witt_subspace_le_lem_1166 {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (sum_le_lem_600 _ _ _).trans ?_
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem witt_subspace_le_lem_1180 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {ξ : MatrixZmodStruct10 W n}

theorem witt_subspace_eq_of_zmod_lem_28 (hT : MatrixSumZmodStruct4 ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → towerBound → ZMod (p ^ n)) (V : B → towerBound → ZMod (p ^ n)) (h_step_hyp_16490 : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω)
    (g : B → WittSubspaceNs46 p) (hg : IsFrame (matrixDef_364 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (matrixDef_364 (Sum.elim 0 g)) a = ξ V (matrixDef_364 g) a := by
  have hV : MatrixLinearNs1134 fun ω b => V b ω := h_step_hyp_16490.tensor_liouville_eq_of_matrix_lem (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have coreArithmeticDef_2818 : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have primeSpectrumIdealPrimeSpectrumDef_10 : matrixDef_364 g * M.map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDef_364 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, matrixDef_364, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (matrixDef_364 g) a h_step_hyp_16490 (by simp only [coreArithmeticDef_2818]; exact hV) hg
  simp only [coreArithmeticDef_2818, primeSpectrumIdealPrimeSpectrumDef_10] at h
  exact h.symm

omit [NeZero p] in
theorem witt_teichmuller_eq_lem_16 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : AlgClosureLoc6 p) :
    matrixDef_364 (Sum.elim (Pi.single k ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      matrixDef_822 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [matrixDef_364, matrixDef_822, Pi.single_apply]

theorem witt_subspace_prop_of_zmod_lem (hT : MatrixSumZmodStruct4 ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → towerBound → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → towerBound → ZMod (p ^ n)) (h_step_hyp_16490 : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω)
    (h_step_hyp_34474 : MatrixLinearNs1134 fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → AlgClosureLoc6 p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (matrixDef_822 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (matrixDef_822 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (zmodDef_390 ξ Z V k c t j i) (zmodDef_390 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := witt_subspace_eq_lem_2660
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : WittSubspaceNs46 p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold zmodDef_390
  beta_reduce
  rw [witt_subspace_eq_of_zmod_lem_28 hT Z V h_step_hyp_16490 _ hg, witt_subspace_eq_of_zmod_lem_28 hT Z' V h_step_hyp_34474 _ hg]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (sum_le_lem_600 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [witt_teichmuller_eq_lem_16]
  exact hD q

end Rule

end WittSubspaceWittNs2

theorem witt_subspace_eq_lem_2910 : WittSubspaceWittNs2 := by
  intro hlim h_step_hyp_27402 h_eq_hyp_8354 h_not_hyp_146 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j IsConvexMeasureExistsPred82 hZ' core_arithmetic_eq_lem_15176
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, core_arithmetic_eq_lem_17526, hsum⟩ := WittSubspaceWittNs2.sum_eq_lem_2584 h_step_hyp_27402 n (v ())
  have hcong : ∀ α q, (p : WittSubspaceNs46 p) ^ n ∣ v α q - matrixDef_364 (wittTeichmullerSumDef k c t) α q := fun _ q => core_arithmetic_eq_lem_17526 q
  have hv' : IsFrame (matrixDef_364 (wittTeichmullerSumDef k c t)) := WittSubspaceWittNs2.witt_subspace_prop_of_matrix_lem_18 core_arithmetic_eq_lem_15176 hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [matrixDef_364, wittTeichmullerSumDef]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176 hcong, hT.congr Z' v _ _ hZ' core_arithmetic_eq_lem_15176 hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(MatrixLinearNs370.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine WittSubspaceWittNs2.witt_subspace_le_lem_1180 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, h_step_hyp_16490, h_step_hyp_34474, h_step_hyp_50694⟩ := hT.core_arithmetic_eq_lem_5888 (B := Fin (N + 1) × Fin L) Z Z' IsConvexMeasureExistsPred82 hZ'
  have h1 := h_eq_hyp_8354 p W n ζ ξ κ hfr Z N L V k c t j h_step_hyp_16490 hv'
  have h2 := h_eq_hyp_8354 p W n ζ ξ κ hfr Z' N L V k c t j h_step_hyp_34474 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := WittSubspaceWittNs2.witt_subspace_le_lem_1166 (zmodDef_390 ξ Z V k c t j)
      (zmodDef_390 ξ Z' V k c t j) fun i =>
    WittSubspaceWittNs2.witt_subspace_prop_of_zmod_lem hT Z Z' V h_step_hyp_16490 h_step_hyp_34474 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(MatrixLinearNs370.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        h_not_hyp_146 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V h_step_hyp_16490 h_step_hyp_34474 h_step_hyp_50694 (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
