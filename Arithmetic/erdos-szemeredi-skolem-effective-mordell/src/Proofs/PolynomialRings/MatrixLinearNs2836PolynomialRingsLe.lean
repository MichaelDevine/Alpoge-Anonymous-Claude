import Proofs.PolynomialRings.PolynomialRingsNs312Matrix88
import Proofs.PolynomialRings.PolynomialRingsNs312WittProd
import Proofs.PolynomialRings.PolynomialRingsNs312CoreArithmetic22
import Proofs.CombinatoricsGraph.PolynomialRingsNs312SumEq460
import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart2
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Complex
open scoped Nat

def IsPolynomialRingsLePred124 (g n : ℕ) : ℕ :=
  4 * (PolynomialRingsNs312.polynomialRingsDef_120 g ((g + g) * n) + PolynomialRingsNs312.abelianHeightsDef_770 (g + g) n + n + 1)

open Arithmetic2.V.EffectiveForm in
theorem polynomial_rings_le_lem_1640 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (g n : ℕ) : IsPolynomialRingsLePred124 g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.core_arithmetic_le_lem_262 i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.core_arithmetic_le_lem_262 i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.core_arithmetic_le_lem_2840 b).trans (h.core_arithmetic_le_lem_2330 (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.log_le_lem_14 (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.tensor_liouville_le_lem_8 (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.log_le_lem_14 (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.log_le_lem_14 h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.tensor_liouville_le_lem_8 (hc 4 4 (by norm_num)) h4
  have core_arithmetic_eq_lem_23628 : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.core_arithmetic_le_lem_770 h5
  have h7 : (g + 1)! ≤ G^[4] b := h.core_arithmetic_le_lem_62 (h.log_le_lem_14 (hg 2) (hc 0 1 (by norm_num)))
  have h_dvd_hyp_98 : PolynomialRingsNs312.polynomialRingsDef_120 g ((g + g) * n) ≤ G^[9] b := by
    unfold PolynomialRingsNs312.polynomialRingsDef_120
    exact h.tensor_liouville_le_lem_8 core_arithmetic_eq_lem_23628 (h.up h7 (by omega))
  have h_eq_hyp_32 : n + 1 ≤ G^[3] b := h.log_le_lem_14 (hn 2) (hc 0 1 (by norm_num))
  have h_step_hyp_48100 : (n + 1) * (g + g) ≤ G^[4] b := h.tensor_liouville_le_lem_8 h_eq_hyp_32 h1
  have h_step_hyp_13094 : PolynomialRingsNs312.abelianHeightsDef_770 (g + g) n ≤ G^[5] b := by
    unfold PolynomialRingsNs312.abelianHeightsDef_770
    exact h.artin_galois_le_of_nat_deg_lem (h.up h_eq_hyp_32 (by omega)) h_step_hyp_48100
  have h12 := h.log_le_lem_14 h_dvd_hyp_98 (h.up h_step_hyp_13094 (by omega))
  have h13 := h.log_le_lem_14 h12 (hn 10)
  have h_step_hyp_27294 := h.log_le_lem_14 h13 (hc 9 1 (by norm_num))
  have h_norm_lt_hyp_10 := h.tensor_liouville_le_lem_8 (hc 10 4 (by norm_num)) h_step_hyp_27294
  unfold IsPolynomialRingsLePred124
  exact h.up h_norm_lt_hyp_10 (by norm_num)

namespace PolynomialRingsNs312

variable {g : ℕ}

def ArtinGaloisNs3030 (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M, mvpolyPolyDef_22 τ c P ≠ 0

theorem tot_deg_le_of_mvpoly_poly_lem_124 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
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

theorem polynomial_rings_eq_of_mvpoly_poly_lem_526 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1288 {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def mvpolyPolyMatrixDef_66 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem polynomial_rings_eq_of_mvpoly_poly_lem_928 (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    mvpolyPolyMatrixDef_66 B (mvpolyPolyMatrixDef_66 A P) = mvpolyPolyMatrixDef_66 (B * A) P := by
  rw [mvpolyPolyMatrixDef_66, mvpolyPolyMatrixDef_66, mvpolyPolyMatrixDef_66, polynomial_rings_eq_of_mvpoly_poly_lem_1288]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem mvpoly_poly_matrix_le_lem_18 (P : MvPolynomial (Fin g) ℂ) : mvpolyPolyMatrixDef_66 1 P = P := by
  rw [mvpolyPolyMatrixDef_66]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem tot_deg_le_of_mvpoly_poly_lem_74 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (mvpolyPolyMatrixDef_66 A P).totalDegree ≤ P.totalDegree := by
  refine tot_deg_le_of_mvpoly_poly_lem_124 _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem polynomial_rings_prop_of_matrix_lem_16 (hL : PolynomialRingsNs1266) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : Siegel Ω) (st : CoreArithmeticNs2522.CoreArithmeticNs24 Ω W) (hW : ArtinGaloisNs3030 n M W) :
    ArtinGaloisNs3030 n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.matrix_exists_lem_276
  obtain ⟨h_step_hyp_10254, -, κ, hκ⟩ := hf Ω h_step_hyp_61992
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ h_step_hyp_61992 h_step_hyp_10254 hκ
  have h_le_hyp_5262 : κ ≠ 0 := hκ.1
  have h_ne_zero_hyp_1368 : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact h_le_hyp_5262 (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP IsPolyCoeffNatDegLePred6
  have hP' : mvpolyPolyMatrixDef_66 A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (mvpolyPolyMatrixDef_66 A⁻¹) h0
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_928, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_ne_zero_hyp_1368), mvpoly_poly_matrix_le_lem_18,
      mvpolyPolyMatrixDef_66, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((tot_deg_le_of_mvpoly_poly_lem_74 A P).trans IsPolyCoeffNatDegLePred6)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.combinatorics_graph_eq_lem_258 b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * mvpolyPolyDef_22 (f Ω) (s.map c₁, s.map c₂) (mvpolyPolyMatrixDef_66 A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_hyp_5262) (hph _)) (hph _)) hc'

theorem polynomial_rings_prop_of_matrix_lem_34 (hI : IsMvpolyPolyMatrixEqZeroPred10) (hG : MvpolyPolyCardStruct50) (hT : CombinatoricsGraphNs256) {n M : ℕ} (hM : 0 < M)
    (h_step_hyp_24042 : IsPolynomialRingsLePred124 g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : Siegel W) (hW : CoreArithmeticNs2522.CombinatoricsGraphNs10 W) :
    ArtinGaloisNs3030 n M W := by
  intro P hP IsPolyCoeffNatDegLePred6
  by_contra core_arithmetic_eq_lem_7230
  push_neg at core_arithmetic_eq_lem_7230
  have prop_fld_1538 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_le_hyp_10802 : PolynomialRingsNs312.polynomialRingsDef_120 g ((g + g) * n) + PolynomialRingsNs312.abelianHeightsDef_770 (g + g) n + n + 1 ≤ M := by
    unfold IsPolynomialRingsLePred124 at h_step_hyp_24042
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have h_step_hyp_43764 : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      mvpolyPolyDef_130 P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, polynomial_rings_eq_of_mvpoly_poly_lem_526, mvpolyPolyDef_130]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have h_step_hyp_24324 : Q.totalDegree ≤ n := by
    refine (tot_deg_le_of_mvpoly_poly_lem_124 _ (fun j => ?_) P).trans IsPolyCoeffNatDegLePred6
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (PolynomialRingsNs312.abelianHeightsDef_770 (g + g) n : ℝ) with h_step_hyp_23702
  have hbound := hG (Fin g ⊕ Fin g) n Q m h_step_hyp_24324 hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖mvpolyPolyDef_130 P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [h_step_hyp_43764] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have h_step_hyp_31540 : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), h_step_hyp_31540 _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), h_step_hyp_31540 _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have h_step_hyp_47216 : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have core_arithmetic_eq_lem_15176 := h_step_hyp_47216 a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := h_step_hyp_47216 a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (mvpolyPolyDef_130 P) (m * gb) v v' hW (by omega) core_arithmetic_eq_lem_15176 hv' hF
  have h0 : mvpolyPolySumDef_68 M W (mvpolyPolyDef_130 P) v v' = 0 := hI g M W P hM hWs core_arithmetic_eq_lem_7230 a a'
  rw [mvpolyPolySumDef_68, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : matrixDef_88 M W (mvpolyPolyDef_130 P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (matrixDef_738 W 0 v * matrixDef_738 W 0 v') := by
    have := h_step_hyp_43764 fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [matrixDef_88, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖matrixDef_738 W 0 v * matrixDef_738 W 0 v'‖ := by
    rw [norm_pos_iff, matrixDef_738, matrixDef_738]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖matrixDef_738 W 0 v * matrixDef_738 W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖matrixDef_738 W 0 v * matrixDef_738 W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : PolynomialRingsNs312.abelianHeightsDef_770 (g + g) n + 1 ≤ M := by omega
      rw [h_step_hyp_23702]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra coeff_ne_zero_of_val_lem
    have h_lt_hyp_344 : 0 < m := lt_of_le_of_ne hmn (Ne.symm coeff_ne_zero_of_val_lem)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb h_lt_hyp_344
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, h_step_hyp_43764] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, mvpolyPolyDef_130]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem polynomial_rings_prop_lem_1128 (hL : PolynomialRingsNs1266) (hI : IsMvpolyPolyMatrixEqZeroPred10) (hG : MvpolyPolyCardStruct50) (hT : CombinatoricsGraphNs256) :
    PolynomialRingsNs312 IsPolynomialRingsLePred124 := by
  intro g n _
  refine ⟨by unfold IsPolynomialRingsLePred124; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : IsPolynomialRingsLePred124 g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := CoreArithmeticNs2522.witt_subspace_prop_of_prime_spectrum_ideal_lem hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => polynomial_rings_prop_of_matrix_lem_34 hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun h_step_hyp_61992 => polynomial_rings_prop_of_matrix_lem_16 hL hM h4 h_step_hyp_61992 st (ih (st.absDef_314 h_step_hyp_61992))

end PolynomialRingsNs312

open PolynomialRingsNs312 in
theorem polynomial_rings_eq_lem_516 (hL : PolynomialRingsNs1266) : PolynomialRingsNs312 IsPolynomialRingsLePred124 :=
  polynomial_rings_prop_lem_1128 hL polynomial_rings_ne_zero_lem_348 mvpoly_poly_sum_eq_lem_4 combinatorics_graph_eq_lem_4022

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
