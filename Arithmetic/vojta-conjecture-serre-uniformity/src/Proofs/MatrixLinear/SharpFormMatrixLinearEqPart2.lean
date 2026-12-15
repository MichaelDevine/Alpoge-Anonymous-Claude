module

public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506
open Fintype (card)

private def matrix_linear_eq_lem_192 (a : ℕ) : ℕ := a + 4 + sumDef_256 (2 * a + 4) 1

private theorem polynomial_rings_le_lem_1310 (a : ℕ) : 3 * matrix_linear_eq_lem_192 a + 1 ≤ sumDef_256 a 2 := by
  unfold matrix_linear_eq_lem_192 sumDef_256
  simp only [pow_one]
  nlinarith [Nat.zero_le a]

private theorem matrix_linear_le_lem_2012 (a : ℕ) : 4 ≤ matrix_linear_eq_lem_192 a := by
  unfold matrix_linear_eq_lem_192
  omega

private theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem tot_deg_eq_of_mvpoly_poly_lem {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    mvpolyPolySuppDef_48 (u • P) = mvpolyPolySuppDef_48 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, mvpoly_poly_supp_le_lem_90, totalDegree_neg]
    exact ⟨rfl, rfl⟩

private theorem mvpoly_poly_matrix_le_lem_12 {ι : Type} (i : ι) : mvpolyPolySuppDef_48 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, mvpoly_poly_supp_eq_zero_lem_6]
  rfl

private theorem det_tot_deg_le_of_mvpoly_poly_lem_8 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, mvpolyPolySuppDef_48 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    mvpolyPolySuppDef_48 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
  constructor
  · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, mvpolyPolySuppDef_48 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(tot_deg_eq_of_mvpoly_poly_lem _ _).1]
          exact (prod_le_of_mvpoly_poly_lem_6 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(tot_deg_eq_of_mvpoly_poly_lem _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

private theorem lin_indep_submodule_exists_lem_4 {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, h_mem_hyp_2074]

private theorem matrix_det_ne_zero_lem_44 {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, h_mem_hyp_2074⟩ := lin_indep_submodule_exists_lem_4 (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, h_lin_indep_hyp_58, h_eq_hyp_4730⟩ := lin_indep_submodule_exists_lem_4 (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card h_lin_indep_hyp_58
    rw [h_eq_hyp_4730, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := h_lin_indep_hyp_58
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [h_mem_hyp_2074]
    exact Submodule.subset_span ⟨m, rfl⟩

private theorem matrix_linear_le_of_matrix_det_lem_22 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have h_lin_indep_hyp_58 : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card h_lin_indep_hyp_58, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem det_exists_lem_36 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := matrix_det_ne_zero_lem_44 N
  refine ⟨r, f, e, diff_det_eq_of_matrix_lem_6, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact h_mem_hyp_2074 m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h

private theorem sum_eq_zero_lem_44 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ MatrixLinearNs718 : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ MatrixLinearNs718, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ MatrixLinearNs718, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun MatrixLinearNs718 => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ MatrixLinearNs718, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨MatrixLinearNs718, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_step_hyp_56518 : P MatrixLinearNs718 := (Finset.mem_filter.1 hF).2
  refine ⟨MatrixLinearNs718, h_step_hyp_56518, fun x hx h0 => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 coeff_ne_zero_of_val_lem
  have h_step_hyp_61480 : i ∉ MatrixLinearNs718 := fun h => hi (h0 i h)
  have hPi : P (insert i MatrixLinearNs718) := by
    intro t
    obtain ⟨w, hw, h_step_hyp_40286⟩ := h_step_hyp_56518 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_step_hyp_40286 f hf, h0 f hf]
  have := hmax (insert i MatrixLinearNs718) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem h_step_hyp_61480] at this
  omega

private theorem sum_mem_lem_590 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

private theorem polynomial_rings_eq_lem_4206 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem artin_galois_eq_zero_lem_6 : 𝒢.z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ

private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact polynomial_rings_eq_lem_4206 𝒢 (h i j)⟩

private theorem det_mem_of_matrix_lem_30 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, core_arithmetic_eq_lem_15176⟩ := lift 𝒢 M h
  have diff_det_eq_of_matrix_lem_6 : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨diff_det_eq_of_matrix_lem_6 ▸ M'.det.2, ?_⟩
  rw [core_arithmetic_eq_lem_15176, polynomial_rings_eq_lem_4206 𝒢 (diff_det_eq_of_matrix_lem_6 ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext diff_det_eq_of_matrix_lem_6.symm

variable {𝒢}

private theorem matrix_linear_prop_lem_1150 {a X L L' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + sumDef_256 a 2) :
    𝒢.SchemesCurvesNs180 a X L' 0 := by
  obtain ⟨hs, h_lt_hyp_154, hX, hH⟩ := h
  have log_height_finrank_log_le_lem_8 := polynomial_rings_le_lem_1326 (show L' + sumDef_256 a 0 ≤ L + sumDef_256 a 2 by simpa [sumDef_256] using hL')
  exact ⟨hs, h_lt_hyp_154.trans hL, hX, fun H h_ne_zero_hyp_280 polynomial_rings_eq_of_mvpoly_poly_lem_560 =>
    hH H h_ne_zero_hyp_280 ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.1.trans log_height_finrank_log_le_lem_8, polynomial_rings_eq_of_mvpoly_poly_lem_560.2.trans (Nat.pow_le_pow_right (by omega) log_height_finrank_log_le_lem_8)⟩⟩

variable [CharZero F]

private theorem polynomial_rings_le_lem_1544 (hR : MvpolyPolySumStruct8) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.MatrixLinearNs2330 X L f) :
    𝒢.MatrixLinearNs2330 X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf

private theorem matrix_linear_prop_of_mvpoly_poly_lem_456 (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.MatrixLinearNs2330 X L (y l))
    (P : MvPolynomial ι ℤ) (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ a + 2) (val_fld_1682 : mvpolyPolySuppDef_48 P ≤ (a + 2) ^ (a + 2)) :
    𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have h_step_hyp_47216 : ConvexMeasurePermNs X (size (L + a + 4)) P := by
    refine ⟨IsPolyCoeffNatDegLePred6.trans ((Nat.le_mul_self _).trans hN), val_fld_1682.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => polynomial_rings_le_lem_1544 hR hX (by omega) (hy l)) h_step_hyp_47216
  have he : L + matrix_linear_eq_lem_192 a = L + a + 4 + sumDef_256 (2 * a + 4) 1 := by unfold matrix_linear_eq_lem_192; ring
  rwa [he]

private theorem convex_measure_le_lem_4266 (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) 0 := by
  simpa using matrix_linear_prop_of_mvpoly_poly_lem_456 hR hs h_lt_hyp_154 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [mvpoly_poly_eq_zero_lem_252])

private theorem polynomial_rings_le_lem_974 (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) 1 := by
  simpa using matrix_linear_prop_of_mvpoly_poly_lem_456 hR hs h_lt_hyp_154 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [mvpoly_poly_prod_le_lem_10]; exact Nat.one_le_pow _ _ (by omega))

private theorem matrix_linear_prop_lem_2382 (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X L f) (hg : 𝒢.MatrixLinearNs2330 X L g) : 𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) (f * g) := by
  have h := matrix_linear_prop_of_mvpoly_poly_lem_456 hR hs h_lt_hyp_154 hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (mvpoly_poly_le_lem_272 _ _).trans ?_
    rw [mvpoly_poly_matrix_le_lem_12, mvpoly_poly_matrix_le_lem_12]
    exact Nat.one_le_pow _ _ (by omega)

private theorem det_prop_of_matrix_lem_26 (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.MatrixLinearNs2330 X L (M i j)) :
    𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := det_tot_deg_le_of_mvpoly_poly_lem_8 P fun i j => by
    simp only [P, Matrix.of_apply, mvpoly_poly_matrix_le_lem_12, totalDegree_X, le_refl, and_self]
  have h := matrix_linear_prop_of_mvpoly_poly_lem_456 hR hs h_lt_hyp_154 hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc mvpolyPolySuppDef_48 P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem matrix_linear_ne_zero_lem_680 (hR : MvpolyPolySumStruct8) {a X L L' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + sumDef_256 a 2) {f : 𝒢.K} (hf : 𝒢.MatrixLinearNs2330 X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.MatrixLinearNs2330 X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (matrix_linear_prop_lem_1150 h hL hL') hf

private theorem matrix_linear_eq_of_matrix_lem_188 (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hr : 𝒢.SchemesCurvesNs180 a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.MatrixLinearNs2330 X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, h_lt_hyp_154, hX, _⟩ := hr
  have hb := polynomial_rings_le_lem_1310 a
  have h_eq_hyp_322 : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e h_lt_hyp_2136
    refine ⟨(det_mem_of_matrix_lem_30 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (matrix_linear_ne_zero_lem_680 hR hr (Nat.le_add_right L (matrix_linear_eq_lem_192 a)) (by omega)
      (det_prop_of_matrix_lem_26 hR hs h_lt_hyp_154 hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := det_exists_lem_36 M
  obtain ⟨r', f', e', h_eq_hyp_8490, h2'⟩ := det_exists_lem_36 (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (matrix_linear_le_of_matrix_det_lem_22 M f e h1).trans (rank_le_card_width M)
  have h_le_hyp_11036 : r' ≤ card ν := (matrix_linear_le_of_matrix_det_lem_22 _ f' e' h_eq_hyp_8490).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (matrix_linear_le_of_matrix_det_lem_22 M f' e' fun h0 => h_eq_hyp_8490 ?_)
    rw [(h_eq_hyp_322 r' f' e' h_le_hyp_11036).1, h0, artin_galois_eq_zero_lem_6]
  · exact h2.trans (matrix_linear_le_of_matrix_det_lem_22 _ f e (by rw [(h_eq_hyp_322 r f e hr1).1]; exact (h_eq_hyp_322 r f e hr1).2 h1))

private theorem sumProdDef (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hr : 𝒢.SchemesCurvesNs180 a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.MatrixLinearNs2330 X L (M i j)) :
    𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) M.det ∧ (∀ i j, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, h_lt_hyp_154, hX, _⟩ := hr
  have hb := polynomial_rings_le_lem_1310 a
  have h4 := matrix_linear_le_lem_2012 a
  have diff_det_eq_of_matrix_lem_6 := det_prop_of_matrix_lem_26 hR hs h_lt_hyp_154 hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have h_eq_hyp_6104 := (det_mem_of_matrix_lem_30 𝒢 M hA).2
  have h_step_hyp_22442 : ∀ i j, 𝒢.MatrixLinearNs2330 X (L + 3 * matrix_linear_eq_lem_192 a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact polynomial_rings_le_lem_1544 hR hX (by omega) (convex_measure_le_lem_4266 hR hs h_lt_hyp_154 hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (matrix_linear_ne_zero_lem_680 hR hr (Nat.le_add_right L (matrix_linear_eq_lem_192 a)) (by omega) diff_det_eq_of_matrix_lem_6).2
      have hadj : 𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a + matrix_linear_eq_lem_192 a) (M.updateRow j (Pi.single i 1)).det := by
        refine det_prop_of_matrix_lem_26 hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [polynomial_rings_le_lem_974 hR hs h_lt_hyp_154 hX, convex_measure_le_lem_4266 hR hs h_lt_hyp_154 hX]
        · exact polynomial_rings_le_lem_1544 hR hX (by omega) (hM _ _)
      have := matrix_linear_prop_lem_2382 hR hs (by omega) hX (polynomial_rings_le_lem_1544 hR hX (by omega) hi) hadj
      exact polynomial_rings_le_lem_1544 hR hX (by omega) this
  refine ⟨polynomial_rings_le_lem_1544 hR hX (by omega) diff_det_eq_of_matrix_lem_6, fun i j => polynomial_rings_le_lem_1544 hR hX (by omega) (h_step_hyp_22442 i j), ?_⟩
  by_cases hd : M.det = 0
  · have h_det_eq_zero_hyp : (M.map 𝒢.z.val).det = 0 := by rw [h_eq_hyp_6104, hd, artin_galois_eq_zero_lem_6]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [h_det_eq_zero_hyp]; exact not_isUnit_zero)]
    ext i j
    simp [artin_galois_eq_zero_lem_6]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', h_eq_hyp_2232⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', h_card_hyp_180⟩ := lift 𝒢 M⁻¹ fun i j => (h_step_hyp_22442 i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [h_eq_hyp_2232, h_card_hyp_180, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]

private theorem sum_eq_zero_lem_76 (hR : MvpolyPolySumStruct8) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]

omit [CharZero F] in
private theorem lin_indep_sum_eq_zero_lem (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [sum_mem_lem_590]
  simp [𝒢.dual]

private theorem witt_subspace_eq_zero_lem_10 (hR : MvpolyPolySumStruct8) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (core_arithmetic_eq_lem_15176 : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := sum_eq_zero_lem_76 hR _ fun i => by rw [sum_mem_lem_590]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 core_arithmetic_eq_lem_15176 c h0 b

private theorem card_le_of_matrix_lem_2 (hR : MvpolyPolySumStruct8) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (core_arithmetic_eq_lem_15176 : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let MatrixLinearNs2280 : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (MatrixLinearNs2280 ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := witt_subspace_eq_zero_lem_10 hR v core_arithmetic_eq_lem_15176 c fun i => by
      have := congrFun hc i
      simpa [MatrixLinearNs2280, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank

private theorem sum_eq_lem_1800 (hR : MvpolyPolySumStruct8) {a X L L₁ : ℕ} (hr : 𝒢.SchemesCurvesNs180 a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * matrix_linear_eq_lem_192 a + 1 ≤ L + sumDef_256 a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.MatrixLinearNs2330 X L₁ (A m j)) (hb : ∀ m, 𝒢.MatrixLinearNs2330 X L₁ (b m))
    (h_exists_hyp_20 : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.MatrixLinearNs2330 X (L₁ + 2 * matrix_linear_eq_lem_192 a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, h_lt_hyp_154, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := h_exists_hyp_20
  obtain ⟨r, f, e, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := matrix_det_ne_zero_lem_44 A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' h_le_hyp_916
    by_contra coeff_ne_zero_of_val_lem
    exact diff_det_eq_of_matrix_lem_6 (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun i => by simp [M, h_le_hyp_916])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have artin_galois_le_lem_3434 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ diff_det_eq_of_matrix_lem_6]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have zmodDef_48 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [zmodDef_48]
      have hd := det_prop_of_matrix_lem_26 hR hs (h_lt_hyp_154.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (matrix_linear_ne_zero_lem_680 hR hr (by omega) (by omega) hd).2
      have hn := det_prop_of_matrix_lem_26 hR hs (h_lt_hyp_154.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := matrix_linear_prop_lem_2382 hR hs (by omega) hX hi (polynomial_rings_le_lem_1544 hR hX (by omega) hn)
      exact polynomial_rings_le_lem_1544 hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact polynomial_rings_le_lem_1544 hR hX (by omega) (convex_measure_le_lem_4266 hR hs (h_lt_hyp_154.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (h_mem_hyp_2074 m)
    have matrixLinearDef_1242 : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [matrixLinearDef_1242, ← hc', matrixLinearDef_1242]
    simp only [artin_galois_le_lem_3434, hc']

private theorem submodule_sum_iff_lem (hR : MvpolyPolySumStruct8) {a X L : ℕ} (hr : 𝒢.SchemesCurvesNs180 a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (h_supp_mem_hyp_54 : 𝒢.WittSubspaceNs64 X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.MatrixLinearNs2330 X L (A m i)) (h_det_lt_hyp_2 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.WittSubspaceNs64 X (L + sumDef_256 a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, h_lt_hyp_154, hX, _⟩ := hr
  have hb := polynomial_rings_le_lem_1310 a
  obtain ⟨MatrixLinearNs718, hsurj, hinj⟩ := sum_eq_zero_lem_44 A
  have hw : ∀ f : MatrixLinearNs718, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a + 2 * matrix_linear_eq_lem_192 a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : MatrixLinearNs718, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) 0 := convex_measure_le_lem_4266 hR hs h_lt_hyp_154 hX
    have h1 : 𝒢.MatrixLinearNs2330 X (L + matrix_linear_eq_lem_192 a) 1 := polynomial_rings_le_lem_974 hR hs h_lt_hyp_154 hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, h_step_hyp_13646⟩ := sum_eq_lem_1800 hR hr (L₁ := L + matrix_linear_eq_lem_192 a) (by omega) (by omega) (μ := μ ⊕ MatrixLinearNs718)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [polynomial_rings_le_lem_1544 hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using h_step_hyp_13646 (.inl m), fun f' => by simpa using h_step_hyp_13646 (.inr f')⟩
  choose w h_step_hyp_45446 h_le_hyp_4532 h_step_hyp_40286 using hw
  let U : MatrixLinearNs718 → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => lin_indep_sum_eq_zero_lem (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
      add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have h_subset_hyp_192 : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => h_det_lt_hyp_2 m b
    · exact fun m => by simp only [hUT]; exact h_le_hyp_4532 f m
  have h_mem_hyp_2412 : ∀ d ∈ t₀, ∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact polynomial_rings_le_lem_1544 hR hX (by omega) (h_supp_mem_hyp_54.2 b i)
    · rw [hUT]
      exact polynomial_rings_le_lem_1544 hR hX (by omega) (h_step_hyp_45446 f i)
  have h_inj_hyp_140 : Function.Injective v := h_supp_mem_hyp_54.1.injective
  obtain ⟨B, hBt, hsB, h_step_hyp_23630, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff h_inj_hyp_140).2 h_supp_mem_hyp_54.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have h_inj_hyp_352 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have h_inj_hyp_128 : Function.Injective (Sum.elim v u) :=
    h_inj_hyp_140.sumElim h_inj_hyp_352 (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff h_inj_hyp_128).1 (by rw [hrange]; exact hB)
  have h_mem_hyp_2074 : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 h_step_hyp_23630)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => h_mem_hyp_2412 _ (hmem b) i⟩, fun d => ?_⟩
  rw [h_mem_hyp_2074]
  refine ⟨fun hd => Submodule.span_le.2 h_subset_hyp_192 hd, fun hd => ?_⟩
  · have matrix_linear_eq_lem_5150 : d = ∑ f : MatrixLinearNs718, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : MatrixLinearNs718, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact sum_eq_zero_lem_76 hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, sum_mem_lem_590, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, h_le_hyp_4532 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : MatrixLinearNs718 => h_step_hyp_40286 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [matrix_linear_eq_lem_5150]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

end Germ

theorem matrix_linear_eq_lem_12778 : IsMatrixLinearEqPred1862 := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, h_lt_hyp_154, hX, _⟩ := hr
  have hb := polynomial_rings_le_lem_1310 a
  refine ⟨fun μ ν _ _ M hν hM => Germ.matrix_linear_eq_of_matrix_lem_188 hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.sumProdDef hR hr M hμ hM, fun κ _ v core_arithmetic_eq_lem_15176 => ?_⟩
  have hκ := Germ.card_le_of_matrix_lem_2 hR v core_arithmetic_eq_lem_15176.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA h_det_lt_hyp_2 => Germ.submodule_sum_iff_lem hR hr v core_arithmetic_eq_lem_15176 μ A hA h_det_lt_hyp_2⟩
  obtain ⟨c', hc', heq⟩ := Germ.sum_eq_lem_1800 hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => core_arithmetic_eq_lem_15176.2 b i) hc
    ⟨c, fun i => by rw [sum_mem_lem_590]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.witt_subspace_eq_zero_lem_10 hR v core_arithmetic_eq_lem_15176.1 _ fun i => by
    have h := heq i
    rw [sum_mem_lem_590] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.polynomial_rings_le_lem_1544 hR hX (by omega) (hc' b)

end Arithmetic2.V.SharpForm
