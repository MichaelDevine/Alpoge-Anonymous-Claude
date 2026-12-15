module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.WittSubspace.SiegelKernelLogHeightFinrank
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem power_2)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.Siegel

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

private theorem matrix_linear_le_lem_1844 (q : ℚ) : 0 ≤ ht q := by
  rw [log_height_finrank_le_lem_44]; exact Real.log_natCast_nonneg _

private theorem matrix_linear_prop_lem_1478 {X : ComplexAnalyticNs64} {g g' e e' : ℕ} {J : ℝ} (h : X.SchemesCurvesNs180 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.SchemesCurvesNs180 g' e' J := by
  unfold ComplexAnalyticNs64.SchemesCurvesNs180 ComplexAnalyticNs64.PolynomialRingsNs10 ComplexAnalyticNs64.IsWittSubspaceLePred144 ComplexAnalyticNs64.ArtinGaloisNs60 at h ⊢
  obtain ⟨hs, hT, polynomial_rings_eq_lem_5442, hgen⟩ := h
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans polynomial_rings_eq_lem_5442.1
  have h_eq_hyp_9244 : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (hs.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (hs.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_eq_hyp_9244 matrix_eq_zero_lem_168),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_eq_hyp_9244 matrix_eq_zero_lem_168)⟩,
    ⟨heR.trans polynomial_rings_eq_lem_5442.1, fun k => (mul_le_mul_of_nonneg_right heR (matrix_linear_le_lem_1844 _)).trans (polynomial_rings_eq_lem_5442.2 k)⟩,
    fun f hf => hgen f (artin_galois_prop_lem_3028 hf he)⟩

private theorem mvpoly_poly_mem_lem_304 {K : Type} [Field K] (z : CoreArithmeticNs62 K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_eq_lem_28 z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_mem_lem_24 z hp.1 (hu n), hp.2]⟩

private theorem mvpoly_poly_exp_mem_lem {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    WittSubspaceKernelNs ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine WittSubspaceKernelNs.core_arithmetic_prop_lem_8 P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have h_eq_hyp_9566 : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (h_eq_hyp_9566 n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have matrix_linear_eq_lem_5150 : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (h_eq_hyp_9566 n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, matrix_linear_eq_lem_5150]
  refine WittSubspaceKernelNs.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (WittSubspaceKernelNs.sum_prod_mem_of_mvpoly_poly_lem _ _ _ fun n _ => ?_)
  exact (((WittSubspaceKernelNs.natCast _).mono ((exp_abs_le_lem_40 _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((exp_card_sum_exists_lem _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem prime_exists_lem {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.core_arithmetic_le_lem_36 g
  have h_step_hyp_50370 : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.core_arithmetic_le_lem_262 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.tensor_liouville_le_lem_8 h_step_hyp_50370 g1
  have matrix_linear_eq_lem_12938 : g + 1 + G g * g ≤ G^[3] g := h.log_le_lem_14 (h.up (j := 2) e1 (by norm_num)) e2
  have val_fld_1812 : G g * (g + 1 + G g * g) ≤ G^[4] g := h.tensor_liouville_le_lem_8 (h.up (j := 3) h_step_hyp_50370 (by norm_num)) matrix_linear_eq_lem_12938
  have val_fld_5106 : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.tensor_liouville_le_lem_8 val_fld_1812 (h.up (j := 4) c1 (by norm_num))
  have h_le_hyp_908 : 2 ≤ G^[5] g := by have := h.artin_galois_le_lem_3310 5 g; omega
  have val_fld_2816 : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.log_le_lem_14 val_fld_5106 h_le_hyp_908
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.artin_galois_le_of_nat_deg_lem e1 g1
  have core_arithmetic_eq_lem_21820 : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.tensor_liouville_le_lem_8 val_fld_2816 (h.up (j := 6) p2 (by norm_num))
  have h_step_hyp_13064 : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.tensor_liouville_le_lem_8 (h.up (j := 7) g1 (by norm_num)) core_arithmetic_eq_lem_21820
  have s2 : g + (g + 1) ≤ G^[2] g := h.log_le_lem_14 g1 e1
  have h_eq_hyp_2210 : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.log_le_lem_14 (h.up (j := 7) s2 (by norm_num)) core_arithmetic_eq_lem_21820
  have h_eq_hyp_860 := h.log_le_lem_14 h_eq_hyp_2210 h_step_hyp_13064
  have h_eq_hyp_9614 := h.abelian_heights_le_lem_2 h_eq_hyp_860
  have coreArithmeticDef_976 := h.log_le_lem_14 (h.up (j := 10) e1 (by norm_num)) h_eq_hyp_9614
  exact ⟨hL.le core_arithmetic_eq_lem_21820 (by norm_num), hL.le coreArithmeticDef_976 (by norm_num), hL.le c1 (by norm_num)⟩

theorem deg_eq_lem_26 : IsMatrixLinearEqPred638 := by
  intro G G' hL values IsAbsProdExistsPred4 degree g
  classical
  obtain ⟨h_step_hyp_642, hbG, polyCoeffSumDef_2⟩ := prime_exists_lem hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set matrix_linear_eq_lem_12938 : ℕ := g + 1 + G g * g with hc3
  set CoreArithmeticNs3780 : ℕ := G g * matrix_linear_eq_lem_12938 * c1 with h_step_hyp_27176
  set k : ℕ := (CoreArithmeticNs3780 + 2) * (g + 1) ^ g with hk
  set IsNatDegLePred24 : ℕ := G (g + (g + 1) + k + g * k) with h_eq_hyp_696
  have core_arithmetic_exists_lem_758 : 0 < k := by positivity
  refine ⟨k, h_step_hyp_642, core_arithmetic_exists_lem_758, fun X r v i J h_le_hyp_4028 h_supp_mem_hyp_54 hcomm => ?_⟩
  have hr : X.PolynomialRingsNs10 g ∧ X.IsWittSubspaceLePred144 g J ∧ X.ArtinGaloisNs60 (G' g) J ∧ IsWittSubspaceMemPred14 (G' g) X.y X.z := h_le_hyp_4028
  have log_height_finrank_log_le_lem_8 : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hr.1
  have matrix_eq_zero_lem_168 : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have h_lt_hyp_1466 : 0 ≤ J := (Nat.cast_nonneg _).trans matrix_eq_zero_lem_168
  have h_step_hyp_53530 : r ≤ g := by
    have h1 := (IsAbsProdExistsPred4 X g (Fin r) v hr.1 h_supp_mem_hyp_54).1
    have h2 := log_height_finrank_log_le_lem_8.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 h_supp_mem_hyp_54
  have h_step_hyp_16366 : X.SchemesCurvesNs180 (G g) (G (G g)) J := matrix_linear_prop_lem_1478 h_le_hyp_4028 (hL.1.core_arithmetic_le_lem_36 g).le polyCoeffSumDef_2
  have h_step_hyp_5926 : IsWittSubspaceMemPred14 (G (G g)) X.y X.z := h_step_hyp_16366.2.2.2
  have zmodDef_48 : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨h_step_hyp_5926 (u l) (artin_galois_prop_lem_3028 (hu l) (hL.1.core_arithmetic_le_lem_36 _).le),
      ((values X (G g) J).2 h_step_hyp_16366 (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count_2 p.2 j = e j then
      abs_sum_exists_of_deg_lem (v ∘ h.choose.2) (power_2 (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨count_2 a j, (matrix_linear_prop_of_poly_inj_lem a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count_2 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = abs_sum_exists_of_deg_lem (v ∘ h.choose.2) (power_2 (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, witt_subspace_eq_lem_1412 v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ matrix_linear_eq_lem_12938 * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ IsNatDegLePred24 ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count_2 p.2 j = e j
    · obtain ⟨P, h_eq_hyp_4996, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, h_eq_hyp_4996.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = matrix_linear_eq_lem_12938 * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P h_eq_hyp_4996 hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (matrix_linear_eq_lem_12938 * k) with hΔ
  have h_le_hyp_10234 : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (mvpoly_poly_mem_lem_304 X.z u (fun l => (zmodDef_48 l).1) (P e b)).2
  set B : ℝ := IsNatDegLePred24 + CoreArithmeticNs3780 * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, WittSubspaceKernelNs (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (mvpoly_poly_exp_mem_lem (P e b) _ (matrix_linear_eq_lem_12938 * k) (c1 * J) (h_eq_hyp_4996 e b) fun l => (zmodDef_48 l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp IsNatDegLePred24 := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ IsNatDegLePred24 := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ IsNatDegLePred24 ≤ Real.exp 1 ^ IsNatDegLePred24 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp IsNatDegLePred24 := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (matrix_linear_eq_lem_12938 * k)) ≤ Real.exp (CoreArithmeticNs3780 * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h_le_hyp_11796 : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (matrix_linear_eq_lem_12938 : ℝ) * k * (c1 * J) := by positivity
      rw [h_step_hyp_27176]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_11796 h0]
    calc _ ≤ Real.exp IsNatDegLePred24 * Real.exp (CoreArithmeticNs3780 * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have h_step_hyp_49394 : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have log_height_abs_le_lem : (CoreArithmeticNs3780 + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) h_step_hyp_53530)
    calc (CoreArithmeticNs3780 + 2) * (g * k) ^ r = (CoreArithmeticNs3780 + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (CoreArithmeticNs3780 + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have h_card_hyp_16 : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have h_card_le_hyp_32 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos core_arithmetic_exists_lem_758 _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (CoreArithmeticNs3780 * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have h_step_hyp_58062 : ((CoreArithmeticNs3780 : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast log_height_abs_le_lem
    have h_step_hyp_14068 : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast core_arithmetic_exists_lem_758
    have diff_on_diff_exists_lem_8 : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ h_step_hyp_53530
      have h3 : 0 ≤ Real.log k := Real.log_nonneg schemes_curves_mem_lem_272
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have h_le_hyp_12286 : (g : ℝ) + 1 + IsNatDegLePred24 ≤ J := by
      have : ((g + 1 + IsNatDegLePred24 : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have h_le_hyp_7752 : 0 ≤ (k : ℝ) * J := by positivity
    have h_step_hyp_9170 : (0 : ℝ) ≤ IsNatDegLePred24 := Nat.cast_nonneg _
    have h_eq_hyp_6100 : ((g : ℝ) + 1) * k + IsNatDegLePred24 ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_12286 (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 h_step_hyp_9170]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((CoreArithmeticNs3780 : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((CoreArithmeticNs3780 : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' h_step_hyp_14068
      _ = ((CoreArithmeticNs3780 : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_7752
  obtain ⟨t, matrix_linear_exists_lem_1318, h_step_hyp_15548, val_prod_le_lem_4⟩ := exp_abs_ne_zero_of_matrix_log_lem M B (k * J) hB0 hMb
    (by rw [h_card_hyp_16, h_card_le_hyp_32]; exact hlt) (by rw [h_card_hyp_16, h_card_le_hyp_32]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => matrix_linear_exists_lem_1318 (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [padicNormAbsPrimeDef, bound] using val_prod_le_lem_4 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [padicNormAbsPrimeDef, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun h_step_hyp_15548 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [h_step_hyp_49394]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left h_le_hyp_10234

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
