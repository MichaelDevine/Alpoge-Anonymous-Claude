import Proofs.MvPolynomial.MvpolyMatrixComplex15
import Proofs.MvPolynomial.MvpolyMatrixComplex50
import Proofs.MvPolynomial.MvpolyPolyComplex13
import Proofs.Matrix.MatrixComplexNorm12
import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.Measure.MeasureMatrixDetLe4
import Proofs.Matrix.MatrixDetLinearMapEq14
import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial Complex
open scoped Nat

def auxDef_7932 (g n : ℕ) : ℕ :=
  4 * (AuxNs1032.auxDef_1188 g ((g + g) * n) + AuxNs1032.aux_sym_9927 (g + g) n + n + 1)

open aux_sym_5167.V.aux_sym_7037 in
theorem aux_le_lem_8952 {G : ℕ → ℕ} (h : aux_sym_8606 G) (g n : ℕ) : auxDef_7932 g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.aux_sym_582 i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.aux_sym_582 i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.aux_le_lem_4309 b).trans (h.aux_sym_3857 (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.aux_sym_266 (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.aux_sym_351 (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.aux_sym_266 (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.aux_sym_266 h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.aux_sym_351 (hc 4 4 (by norm_num)) h4
  have aux_sym_10106 : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.aux_sym_1341 h5
  have h7 : (g + 1)! ≤ G^[4] b := h.aux_le_lem_55 (h.aux_sym_266 (hg 2) (hc 0 1 (by norm_num)))
  have h_step_21241 : AuxNs1032.auxDef_1188 g ((g + g) * n) ≤ G^[9] b := by
    unfold AuxNs1032.auxDef_1188
    exact h.aux_sym_351 aux_sym_10106 (h.up h7 (by omega))
  have h_step_256 : n + 1 ≤ G^[3] b := h.aux_sym_266 (hn 2) (hc 0 1 (by norm_num))
  have h_step_42554 : (n + 1) * (g + g) ≤ G^[4] b := h.aux_sym_351 h_step_256 h1
  have h_step_11541 : AuxNs1032.aux_sym_9927 (g + g) n ≤ G^[5] b := by
    unfold AuxNs1032.aux_sym_9927
    exact h.aux_sym_32 (h.up h_step_256 (by omega)) h_step_42554
  have h12 := h.aux_sym_266 h_step_21241 (h.up h_step_11541 (by omega))
  have h13 := h.aux_sym_266 h12 (hn 10)
  have h_step_24143 := h.aux_sym_266 h13 (hc 9 1 (by norm_num))
  have h_step_8262 := h.aux_sym_351 (hc 10 4 (by norm_num)) h_step_24143
  unfold auxDef_7932
  exact h.up h_step_8262 (by norm_num)

namespace AuxNs1032

variable {g : ℕ}

def AuxNs6579 (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : aux_sym_10374 g M × aux_sym_10374 g M, mvpolyMatrixComplexDef τ c P ≠ 0

theorem mvpoly_aeval_le_lem_16 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

theorem aux_sym_4309 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem aeval_eq_of_mvpoly_lem_232 {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def mvpolyDef_154 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem eq_of_mvpoly_matrix_lem_22 (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    mvpolyDef_154 B (mvpolyDef_154 A P) = mvpolyDef_154 (B * A) P := by
  rw [mvpolyDef_154, mvpolyDef_154, mvpolyDef_154, aeval_eq_of_mvpoly_lem_232]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem eq_of_mvpoly_complex_lem_39 (P : MvPolynomial (Fin g) ℂ) : mvpolyDef_154 1 P = P := by
  rw [mvpolyDef_154]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem mvpoly_le_of_matrix_complex_lem (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (mvpolyDef_154 A P).totalDegree ≤ P.totalDegree := by
  refine mvpoly_aeval_le_lem_16 _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem of_matrix_complex_lem_24 (hL : AuxNs3737) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : AuxNs1421 Ω) (st : AuxNs4304.AuxNs57 Ω W) (hW : AuxNs6579 n M W) :
    AuxNs6579 n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.matrix_complex_eq_lem_49
  obtain ⟨h_step_9027, -, κ, hκ⟩ := hf Ω h_step_54887
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ h_step_54887 h_step_9027 hκ
  have h_step_18868 : κ ≠ 0 := hκ.1
  have h_step_37854 : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact h_step_18868 (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP aux_sym_8921
  have hP' : mvpolyDef_154 A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (mvpolyDef_154 A⁻¹) h0
    rwa [eq_of_mvpoly_matrix_lem_22, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_step_37854), eq_of_mvpoly_complex_lem_39,
      mvpolyDef_154, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((mvpoly_le_of_matrix_complex_lem A P).trans aux_sym_8921)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.aux_sym_757 b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * mvpolyMatrixComplexDef (f Ω) (s.map c₁, s.map c₂) (mvpolyDef_154 A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_18868) (hph _)) (hph _)) hc'

theorem of_matrix_complex_lem_104 (hI : mvpolyMatrixComplexDef_40) (hG : mvpolyComplexNormDef_10) (hT : AuxNs1872) {n M : ℕ} (hM : 0 < M)
    (h_step_21305 : auxDef_7932 g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : AuxNs1421 W) (hW : AuxNs4304.AuxNs143 W) :
    AuxNs6579 n M W := by
  intro P hP aux_sym_8921
  by_contra aux_sym_3246
  push_neg at aux_sym_3246
  have aux_sym_7333 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_step_38568 : AuxNs1032.auxDef_1188 g ((g + g) * n) + AuxNs1032.aux_sym_9927 (g + g) n + n + 1 ≤ M := by
    unfold auxDef_7932 at h_step_21305
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have h_step_38667 : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      mvpolyComplexEvalDef_4 P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, aux_sym_4309, mvpolyComplexEvalDef_4]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have h_step_21559 : Q.totalDegree ≤ n := by
    refine (mvpoly_aeval_le_lem_16 _ (fun j => ?_) P).trans aux_sym_8921
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (AuxNs1032.aux_sym_9927 (g + g) n : ℝ) with h_step_20995
  have hbound := hG (Fin g ⊕ Fin g) n Q m h_step_21559 hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖mvpolyComplexEvalDef_4 P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [h_step_38667] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have h_step_27819 : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), h_step_27819 _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), h_step_27819 _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have h_step_41736 : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have aux_sym_6589 := h_step_41736 a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := h_step_41736 a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (mvpolyComplexEvalDef_4 P) (m * gb) v v' hW (by omega) aux_sym_6589 hv' hF
  have h0 : sumDef_153 M W (mvpolyComplexEvalDef_4 P) v v' = 0 := hI g M W P hM hWs aux_sym_3246 a a'
  rw [sumDef_153, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : matrixComplexDef_15 M W (mvpolyComplexEvalDef_4 P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (aux_sym_8395 W 0 v * aux_sym_8395 W 0 v') := by
    have := h_step_38667 fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [matrixComplexDef_15, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖aux_sym_8395 W 0 v * aux_sym_8395 W 0 v'‖ := by
    rw [norm_pos_iff, aux_sym_8395, aux_sym_8395]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖aux_sym_8395 W 0 v * aux_sym_8395 W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖aux_sym_8395 W 0 v * aux_sym_8395 W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : AuxNs1032.aux_sym_9927 (g + g) n + 1 ≤ M := by omega
      rw [h_step_20995]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra aux_sym_8036
    have h_step_8699 : 0 < m := lt_of_le_of_ne hmn (Ne.symm aux_sym_8036)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb h_step_8699
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, h_step_38667] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, mvpolyComplexEvalDef_4]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem aux_lem_18223 (hL : AuxNs3737) (hI : mvpolyMatrixComplexDef_40) (hG : mvpolyComplexNormDef_10) (hT : AuxNs1872) :
    AuxNs1032 auxDef_7932 := by
  intro g n _
  refine ⟨by unfold auxDef_7932; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : auxDef_7932 g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := AuxNs4304.aux_lem_15611 hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => of_matrix_complex_lem_104 hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun h_step_54887 => of_matrix_complex_lem_24 hL hM h4 h_step_54887 st (ih (st.aux_sym_5808 h_step_54887))

end AuxNs1032

open AuxNs1032 in
theorem aux_lem_2534 (hL : AuxNs3737) : AuxNs1032 auxDef_7932 :=
  aux_lem_18223 hL aux_lem_24286 aux_lem_944 aux_lem_21504

end aux_sym_5167.aux_sym_6953.AuxNs6656
