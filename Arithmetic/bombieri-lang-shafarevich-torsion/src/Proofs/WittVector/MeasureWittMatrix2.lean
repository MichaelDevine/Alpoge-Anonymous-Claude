import Proofs.Matrix.MatrixZmodPrime12

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs6497

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_15324 : Countable (aux_sym_1256.aux_sym_7932 p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (aux_sym_1256.aux_sym_7932 p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem matrix_lem_148 {σ : Type} [Fintype σ] [DecidableEq σ] : AuxNs564 (1 : Matrix σ σ (AuxNs265 p)) := by
  rw [AuxNs564, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : AuxNs265 p => x.coeff 0), Finset.sum_apply] using h

theorem aux_lem_28162 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (AuxNs265 p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : AuxNs265 p) (hw : AuxNs564 w) : AuxNs564 (matrixDef_187 α γ t w) := by
  rw [AuxNs564, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (matrixDef_187 α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [matrixDef_187, matrixDef_287, WittVector.add_coeff_zero, apply_ite (fun x : AuxNs265 p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem matrix_eq_lem_292 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (AuxNs265 p)) (α γ : σ) (t : AuxNs265 p) :
    matrixDef_187 α γ t (1 : Matrix σ σ (AuxNs265 p)) * w = matrixDef_187 α γ t w := by
  ext x l
  simp [matrixDef_187, matrixDef_287, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem aux_le_lem_1842 {K : Type} [Field K] [Infinite K] {Λ : aux_sym_10033.AuxNs1460 K} {M N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (c : aux_sym_10033.AuxNs4528 Λ M) :
    (c.hom φ hφ).aux_sym_235 ≤ c.aux_sym_235 :=
  MeasureTheory.lintegral_mono fun a => aux_sym_10033.aux_sym_8690.aux_le_lem_6986 φ hφ (c.step a)

def auxDef_864 {X : Type} [Zero X] (y : aux_sym_1256.aux_sym_7932 p → X) (v : OnePoint (aux_sym_1256.aux_sym_7932 p)) : X := v.elim 0 y

theorem dist_le_lem_383 {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} (T : Finset (aux_sym_1256.aux_sym_7932 p)) (hT : T.Nonempty)
    (y : aux_sym_1256.aux_sym_7932 p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, aux_sym_2804 (y t) = r)
    {c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) M} (hc : c.AuxNs1207) (aux_sym_4448 : c.aux_sym_92 ≤ D) (hn : aux_sym_2804 c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ aux_sym_10033.AuxNs4528.aux_sym_281 (t : OnePoint (aux_sym_1256.aux_sym_7932 p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • aux_sym_1256.aux_sym_48 p (T.map ⟨((↑) : aux_sym_1256.aux_sym_7932 p → OnePoint (aux_sym_1256.aux_sym_7932 p)),
      OnePoint.coe_injective⟩) (auxDef_864 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : aux_sym_1256.aux_sym_7932 p → OnePoint (aux_sym_1256.aux_sym_7932 p)), OnePoint.coe_injective⟩
  set h := aux_sym_1256.aux_sym_48 p N (auxDef_864 y)
  have H := aux_sym_1256.aux_lem_17755 p N (auxDef_864 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) M,
      aux_sym_10033.AuxNs4528.AuxNs6552 N (auxDef_864 y) ξ = ∑ t ∈ T, aux_sym_10033.AuxNs4528.aux_sym_281 (t : OnePoint (aux_sym_1256.aux_sym_7932 p)) (y t) ξ - ξ.aux_sym_92 := fun ξ => by
    simp only [aux_sym_10033.AuxNs4528.AuxNs6552, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ aux_sym_6129 c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : aux_sym_2804 h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have aux_sym_805 : ∀ t ∈ T, aux_sym_10033.AuxNs4528.aux_sym_281 (t : OnePoint (aux_sym_1256.aux_sym_7932 p)) (y t) h ≤ r * aux_sym_2804 h := fun t ht => by
      have l := aux_sym_10033.AuxNs4528.dist_le_lem_345 h (t : OnePoint (aux_sym_1256.aux_sym_7932 p)) (y t) 0
      rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836, show dist (y t) 0 = aux_sym_2804 (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum aux_sym_805
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have aux_sym_9785 : 0 ≤ h.aux_sym_92 := ENNReal.toReal_nonneg
    have n0 := aux_sym_6881 h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : aux_sym_2804 u ≤ r := by
    rw [aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have aux_sym_6253 : aux_sym_6129 c u = (T.card : ℝ)⁻¹ * aux_sym_6129 c h := by
    rw [aux_sym_876, aux_sym_1725, NNReal.coe_inv, NNReal.coe_natCast, aux_sym_876]
  have h_step_43523 : r ^ 2 - δ - D / T.card ≤ aux_sym_6129 c u := by
    rw [aux_sym_6253, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [dist_lem, hn]
  have := pow_le_pow_left₀ (aux_sym_6881 u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

def matrixZmodFinsetDef_3 (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (aux_sym_1256.aux_sym_7932 p)), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) →
    ∃ c, aux_decl_850 ξ κ Z (1 : Matrix A A (AuxNs265 p)) α γ (nnrealDef_150 α γ j) F c

theorem aux_sym_4301 (hR : MatrixZmodNnrealStruct ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (Z' : A' → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
    (w' : Matrix σ A' (AuxNs265 p)) (a : σ × Fin n → ℝ≥0) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hZ' : AuxNs2909 (fun ω α => Z' α ω))
    (hw : AuxNs564 w) (hw' : AuxNs564 w') : aux_sym_2804 (ξ Z w a) = aux_sym_2804 (ξ Z' w' a) := by
  have e := (hR.gram Z w a a aux_sym_5944 hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [aux_sym_2604, aux_sym_2604] at e
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 e

omit [NeZero p] in
theorem dist_le_lem_74 (lim : AuxNs3848) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : AuxNs4096.aux_sym_7087 x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem witt_of_matrix_zmod_lem (lim : AuxNs3848) (aux_sym_6778 : matrixZmodNnrealDef_4 ξ) (aux_sym_8325 : matrixZmodFinsetDef_3 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w) (t : aux_sym_1256.aux_sym_7932 p) (t' : AuxNs265 p)
    (ht : t'.coeff 0 = t) :
    ξ Z (matrixDef_187 α γ t' w) (nnrealDef_150 α γ j) =
      ξ Z (matrixDef_187 α γ (WittVector.teichmuller p t) w) (nnrealDef_150 α γ j) := by
  obtain ⟨E, hE, aux_sym_3679⟩ := aux_sym_6778 (I := Bool) (τ := fun _ => σ) Z w
    (fun b => matrixDef_187 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => nnrealDef_150 α γ j) aux_sym_5944 hw
    (fun _ => aux_lem_28162 hαγ _ matrix_lem_148)
  obtain ⟨c, -, -, B, hB, fib⟩ := aux_sym_8325 E α γ j {t} hαγ hE
  have h_step_20935 : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have aux_sym_1626 : ξ E (matrixDef_187 α γ t' 1) (nnrealDef_150 α γ j) =
      ξ E (matrixDef_187 α γ (WittVector.teichmuller p t) 1) (nnrealDef_150 α γ j) :=
    (fib t h_step_20935 t' ht).1.symm.trans (fib t h_step_20935 _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := aux_sym_3679 (ε / 2) (half_pos hε)
  have h₁ := dist_le_lem_74 lim (half_pos hε).le (h true)
  have h₂ := dist_le_lem_74 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, matrix_eq_lem_292, aux_sym_1626] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (matrixDef_187 α γ t' w) (nnrealDef_150 α γ j))
    (ξ Z (matrixDef_187 α γ (WittVector.teichmuller p t) w) (nnrealDef_150 α γ j))
    (AuxNs4096.aux_sym_2222 hΦ (ξ E (matrixDef_187 α γ (WittVector.teichmuller p t) 1) (nnrealDef_150 α γ j)))]

theorem aux_lem_14989 (lim : AuxNs3848) (aux_sym_6778 : matrixZmodNnrealDef_4 ξ) (hR : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_8325 : matrixZmodFinsetDef_3 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w)
    (T : Finset (aux_sym_1256.aux_sym_7932 p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M, c.AuxNs1207 ∧
      c.aux_sym_92 ≤ aux_sym_127 n κ (fun i => nnrealDef_150 α γ j (α, i)) - aux_sym_127 n κ (fun i => nnrealDef_150 α γ j (γ, i)) ∧
      aux_sym_2804 c = aux_sym_2804 (ξ Z w (nnrealDef_150 α γ j)) ∧ ∀ t ∈ T,
        dist (c.aux_sym_347 t) (ξ Z (matrixDef_187 α γ (WittVector.teichmuller p t) w) (nnrealDef_150 α γ j)) ≤ ε ∧
        aux_sym_2804 (ξ Z w (nnrealDef_150 α γ j)) ^ 2 ≤ c.aux_sym_281 t (c.aux_sym_347 t) := by
  obtain ⟨E, hE, aux_sym_3679⟩ := aux_sym_6778 (I := T) (τ := fun _ => σ) Z w
    (fun t => matrixDef_187 α γ (WittVector.teichmuller p t.1) 1) (fun _ => nnrealDef_150 α γ j) aux_sym_5944 hw
    (fun _ => aux_lem_28162 hαγ _ matrix_lem_148)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := aux_sym_8325 E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := aux_sym_3679 ε hε
  have aux_sym_1048 : ∀ t ∉ B, c.aux_sym_347 t = ξ E (matrixDef_187 α γ (WittVector.teichmuller p t) 1) (nnrealDef_150 α γ j) ∧
      aux_sym_2804 (ξ E 1 (nnrealDef_150 α γ j)) ^ 2 ≤
        c.aux_sym_281 t (ξ E (matrixDef_187 α γ (WittVector.teichmuller p t) 1) (nnrealDef_150 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have h_step_50060 : aux_sym_2804 (ξ E 1 (nnrealDef_150 α γ j)) = aux_sym_2804 (ξ Z w (nnrealDef_150 α γ j)) :=
    aux_sym_4301 hR E Z 1 w _ hE aux_sym_5944 matrix_lem_148 hw
  have Dg := aux_le_lem_1842 Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, aux_sym_2804 (aux_sym_3844.aux_decl_926 Φ (hΦ Unit) x) = aux_sym_2804 x := fun x => by
      have d := (aux_sym_3844.aux_lem_16599 Φ (hΦ Unit)).dist_eq x 0
      rw [aux_sym_3844.aux_eq_zero_lem_1355] at d
      exact d
    rw [← aux_sym_10033.AuxNs4528.aux_eq_lem_8989 _ (t₀ : OnePoint (aux_sym_1256.aux_sym_7932 p)), aux_sym_10033.AuxNs4528.aux_eq_lem_14799, iso, (aux_sym_1048 t₀ ht₀).1]
    exact aux_sym_4301 hR E Z _ w _ hE aux_sym_5944 (aux_lem_28162 hαγ _ matrix_lem_148) hw
  · have d := dist_le_lem_74 lim hε.le (h ⟨t, ht⟩)
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_14799, (aux_sym_1048 t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [matrix_eq_lem_292] using d
  · rw [aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_sym_10033.AuxNs4528.aux_eq_lem_3652, ← h_step_50060]
    have f := aux_sym_1048 t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem tendsto_nhds_lem_168 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem aux_lem_32638 (lim : AuxNs3848) (aux_sym_6778 : matrixZmodNnrealDef_4 ξ) (hR : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_8325 : matrixZmodFinsetDef_3 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) {α γ : σ} (j : Fin n) (F : Finset (aux_sym_1256.aux_sym_7932 p)) (hαγ : α ≠ γ)
    (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w) : ∃ c, aux_decl_850 ξ κ Z w α γ (nnrealDef_150 α γ j) F c := by
  have := aux_lem_15324 (p := p)
  have : Denumerable (aux_sym_1256.aux_sym_7932 p) := (nonempty_denumerable _).some
  have := aux_sym_6440.aux_lem_277 (L := aux_sym_10033.aux_sym_8690 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M)
  set q : ℕ ≃ aux_sym_1256.aux_sym_7932 p := (Denumerable.eqv (aux_sym_1256.aux_sym_7932 p)).symm
  set e := nnrealDef_150 α γ j
  set D := aux_sym_127 n κ (fun i => e (α, i)) - aux_sym_127 n κ (fun i => e (γ, i))
  set r := aux_sym_2804 (ξ Z w e)
  set z : aux_sym_1256.aux_sym_7932 p → W.M.F := fun t => ξ Z (matrixDef_187 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (aux_sym_1256.aux_sym_7932 p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := aux_sym_6881 _
  have hz : ∀ t, aux_sym_2804 (z t) = r := fun t => aux_sym_4301 hR Z Z _ w e aux_sym_5944 aux_sym_5944 (aux_lem_28162 hαγ _ hw) hw
  have aux_sym_5924 : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm aux_sym_3679 using fun k : ℕ =>
    aux_lem_14989 lim aux_sym_6778 hR aux_sym_8325 Z w j hαγ aux_sym_5944 hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).aux_sym_281 t (z t) := fun k t ht => by
    have l := aux_sym_10033.AuxNs4528.dist_le_lem_345 (c k) (t : OnePoint (aux_sym_1256.aux_sym_7932 p)) ((c k).aux_sym_347 t) (z t)
    have d := mul_le_mul_of_nonneg_right (aux_sym_3679 k t ht).1 (aux_sym_6881 (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(aux_sym_3679 k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have aux_sym_3169 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • aux_sym_1256.aux_sym_48 p ((T N).map
          ⟨((↑) : aux_sym_1256.aux_sym_7932 p → OnePoint (aux_sym_1256.aux_sym_7932 p)), OnePoint.coe_injective⟩) (auxDef_864 z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := dist_le_lem_383 (T N) ⟨q 0, aux_sym_5924 _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • aux_sym_1256.aux_sym_48 p ((T N).map
          ⟨((↑) : aux_sym_1256.aux_sym_7932 p → OnePoint (aux_sym_1256.aux_sym_7932 p)), OnePoint.coe_injective⟩) (auxDef_864 z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendsto_nhds_lem_168 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete aux_sym_3169
  have Dg : c'.aux_sym_235 ≤ ENNReal.ofReal D := by
    refine (aux_sym_10033.AuxNs4528.filter_le_of_tendsto_nhds_lem_2 c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have aux_sym_9607 : c'.AuxNs1207 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have h_step_36551 := tendsto_iff_dist_tendsto_zero.1 lim'
  have h_step_37236 : ∀ s : OnePoint (aux_sym_1256.aux_sym_7932 p), Tendsto (fun k => (c k).aux_sym_347 s) atTop (𝓝 (c'.aux_sym_347 s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => aux_sym_10033.AuxNs4528.dist_le_lem_139 _ _ s) h_step_36551)
  have h_step_13232 : ∀ t : aux_sym_1256.aux_sym_7932 p, c'.aux_sym_347 t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((h_step_37236 t).dist tendsto_const_nhds) (tendsto_nhds_lem_168 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (aux_sym_3679 k t (aux_sym_5924 t k hk)).1⟩))
  have h_step_18785 : ∀ t : aux_sym_1256.aux_sym_7932 p, r ^ 2 ≤ c'.aux_sym_281 t (z t) := fun t => by
    have aux_sym_9304 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendsto_nhds_lem_168 r)).sub (h_step_36551.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at aux_sym_9304
    refine le_of_tendsto aux_sym_9304 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := aux_sym_10033.AuxNs4528.dist_le_lem_65 (c k) c' (t : OnePoint (aux_sym_1256.aux_sym_7932 p)) (z t)
    rw [hz] at l
    linarith [con k t (aux_sym_5924 t k hk)]
  refine ⟨c', aux_sym_9607, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [witt_of_matrix_zmod_lem lim aux_sym_6778 aux_sym_8325 Z w j hαγ aux_sym_5944 hw t t' ht]
  exact ⟨h_step_13232 t, h_step_18785 t⟩

end Rule

end AuxNs6497
theorem aux_lem_2715 : AuxNs6497 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ aux_sym_6778 hR aux_sym_8325 A σ _ _ _ _ Z w α γ j F hαγ aux_sym_5944 hw
  exact AuxNs6497.aux_lem_32638 lim aux_sym_6778 hR aux_sym_8325 Z w j F hαγ aux_sym_5944 hw

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
