import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.AbelianHeights.SharpFormLogHeightFinrank
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open AbcStatement (ht)
open Fintype (card)

namespace PolynomialRingsNs844

theorem polynomial_rings_le_lem_490 (L : ℕ) : size (L + 2) = size L ^ 4 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem polynomial_rings_le_lem_1824 {N : ℕ} (hN : 2 ≤ N) : N + N * (N + N * N) ≤ N ^ 4 := by
  have h1 : N * N ≥ 2 * N := by nlinarith
  have h2 : N * N * N ≥ 2 * (N * N) := by nlinarith
  have h3 : N * N * N * N ≥ 2 * (N * N * N) := by nlinarith
  have h4 : N ^ 4 = N * N * N * N := by ring
  nlinarith

theorem polynomial_rings_eq_lem_5990 {x : ℚ} {n : ℕ} (h : x.den ∣ n) : ∃ m : ℤ, x * n = m := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem polynomial_rings_le_lem_826 {x : ℚ} {n : ℕ} {m : ℤ} (h : x * n = m) : m.natAbs ≤ x.num.natAbs * n := by
  have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have hnum : |x| * x.den = |(x.num : ℚ)| := by
    rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have hx : |x| ≤ |(x.num : ℚ)| := by
    rw [← hnum]; exact le_mul_of_one_le_right (abs_nonneg x) hden
  have hq : (m.natAbs : ℚ) ≤ (x.num.natAbs : ℚ) * n := by
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)
  exact_mod_cast hq

theorem mvpoly_poly_prop_lem_152 {σ : Type} {X b : ℕ} (hb : 1 ≤ b) (m : ℤ) (hm : m.natAbs ≤ X ^ b) (i : σ) :
    ConvexMeasurePermNs X b (C m * MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_le_lem_272 _ _).trans ?_
    rw [show (C m : MvPolynomial σ ℤ) = monomial 0 m from rfl,
      show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6]
    simpa using hm

theorem polynomial_rings_prop_lem_222 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {X L D : ℕ} (hD : 0 < D)
    (hDX : D + 1 ≤ X ^ size L) : 𝒢.MatrixLinearNs2330 X L (D : 𝒢.K)⁻¹ := by
  have h_ne_zero_hyp_1494 : (D : 𝒢.K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨𝒢.isLocal _ (natCast_mem _ D) ?_, ?_⟩
  · rw [sum_mem_lem]; exact Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨C (D : ℤ) * MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg (aeval fun _ : Option (Fin 𝒢.s) => (0 : ℚ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_C, totalDegree_X]; have := polynomial_rings_le_lem_734 L; omega
    · rw [totalDegree_one]; exact Nat.zero_le _
  · rw [sub_eq_add_neg]
    refine (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_le_lem_90, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_prod_le_lem_10]
    refine le_trans (Nat.add_le_add_right ((mvpoly_poly_prop_lem_152 (X := D) le_rfl (D : ℤ) (by simp)
      (none : Option (Fin 𝒢.s))).2) 1) ?_
    simpa using hDX
  · simp [mul_inv_cancel₀ h_ne_zero_hyp_1494]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {K γ ι : Type} [Field K] [CharZero K] (c : γ → ℚ) (y : ι → K) {D : ℕ} (hD : D ≠ 0)
    (m : γ → ℤ) (hm : ∀ k, c k * D = m k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 (algebraMap ℚ K ∘ c) y P = aeval (fun o : Option ι => o.elim (D : K)⁻¹ y)
      (aeval (Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)) P) := by
  have h_ne_zero_hyp_1494 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have e : abelianHeightsDef_36 (algebraMap ℚ K ∘ c) y P = aeval (Sum.elim (algebraMap ℚ K ∘ c) y) P := by
    simp only [abelianHeightsDef_36, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  rw [e]
  change _ = aeval _ (bind₁ _ P)
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun v => ?_)
  rcases v with k | i
  · have h1 : algebraMap ℚ K (c k) = (m k : K) * (D : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h_ne_zero_hyp_1494]
      have h2 := congrArg (algebraMap ℚ K) (hm k)
      rwa [map_mul, map_natCast, map_intCast] at h2
    simp only [Sum.elim_inl, Function.comp_apply]
    rw [h1, map_mul, aeval_C, aeval_X]
    rfl
  · simp only [Sum.elim_inr]
    rw [aeval_X]
    rfl

theorem polynomial_rings_le_of_log_lem_4 {x : ℚ} {X N : ℕ} (hX : 1 ≤ X) (h : ht x ≤ N * Real.log X) :
    x.num.natAbs ≤ X ^ N ∧ x.den ≤ X ^ N := by
  have he : Real.exp (N * Real.log X) = (X : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < X by omega))]
  have hb := AbelianHeightsNs454.exp_le_lem_600 x h
  rw [he] at hb
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

theorem polynomial_rings_le_lem_916 {L t v : ℕ} (ht : 1000 ≤ t) (core_arithmetic_eq_lem_15176 : 1000 * t ≤ v) : L + 2 + (t + 1000) ≤ L + v := by
  have h1 : t + 1002 ≤ 1000 * t := by
    have : 2 * t ≤ 1000 * t := Nat.mul_le_mul_right t (by norm_num)
    linarith
  linarith

theorem polynomial_rings_le_lem_1606 (L a : ℕ) : L + 2 + sumDef_256 (a + 1) 1 ≤ L + sumDef_256 a 2 := by
  have h1 : sumDef_256 (a + 1) 1 = 1000 * (a + 2) := by simp [sumDef_256]
  have h2 : sumDef_256 a 2 = 1000 * (a + 1) * (1000 * (a + 1)) := by simp [sumDef_256, sq]
  rw [h1, h2, show 1000 * (a + 2) = 1000 * (a + 1) + 1000 by ring]
  have core_arithmetic_eq_lem_1284 : 1000 ≤ 1000 * (a + 1) := Nat.le_mul_of_pos_right 1000 (Nat.succ_pos a)
  exact polynomial_rings_le_lem_916 core_arithmetic_eq_lem_1284 (Nat.mul_le_mul_right _ core_arithmetic_eq_lem_1284)

end PolynomialRingsNs844

open PolynomialRingsNs844 in
theorem polynomial_rings_le_lem_284 : PolynomialRingsNs844 := by
  intro h_eq_hyp_9320 F γ ι _ _ _ _ 𝒢 a X L c y P hs h_lt_hyp_154 hX hι hγ hc hy hP
  classical
  have hX1 : 1 ≤ X := by omega
  have hN2 : 2 ≤ size L := polynomial_rings_le_lem_734 L
  set N := size L with hN
  set D : ℕ := ∏ k, (c k).den
  have h_lt_hyp_780 : 0 < D := Finset.prod_pos fun k _ => (c k).den_pos
  have hnd : ∀ k, (c k).num.natAbs ≤ X ^ N ∧ (c k).den ≤ X ^ N := fun k => polynomial_rings_le_of_log_lem_4 hX1 (hc k)
  have h_prod_le_hyp_10 : D ≤ X ^ (N * N) := by
    calc D ≤ ∏ _k : γ, X ^ N := Finset.prod_le_prod fun k _ => (hnd k).2
      _ = (X ^ N) ^ card γ := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (X ^ N) ^ N := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hγ
      _ = X ^ (N * N) := by rw [← pow_mul]
  choose m hm using fun k => polynomial_rings_eq_lem_5990
    (Finset.dvd_prod_of_mem (fun k => (c k).den) (Finset.mem_univ k) : (c k).den ∣ D)
  have h_step_hyp_34698 : ∀ k, (m k).natAbs ≤ X ^ (N + N * N) := fun k => by
    calc (m k).natAbs ≤ (c k).num.natAbs * D := polynomial_rings_le_lem_826 (hm k)
      _ ≤ X ^ N * X ^ (N * N) := Nat.mul_le_mul (hnd k).1 h_prod_le_hyp_10
      _ = X ^ (N + N * N) := by rw [pow_add]
  set Q : γ ⊕ ι → MvPolynomial (Option ι) ℤ :=
    Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)
  have hb : 1 ≤ N + N * N := by omega
  have hQs : ∀ v, ConvexMeasurePermNs X (N + N * N) (Q v) := by
    rintro (k | i)
    · exact mvpoly_poly_prop_lem_152 hb (m k) (h_step_hyp_34698 k) none
    · exact core_arithmetic_le_lem_6308 hX1 le_rfl hb (mvpoly_poly_prop_lem_50 hX1 (some i))
  have hPs : ConvexMeasurePermNs X N P := ⟨hP.1, hP.2.trans (Nat.pow_le_pow_left hX N)⟩
  have hR : ConvexMeasurePermNs X (N + N * (N + N * N)) (aeval Q P) :=
    (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 (γ ⊕ ι) X N (N + N * N) P 0 hX).2.2.2.2.2 (Option ι) Q hPs hQs
  have hR' : ConvexMeasurePermNs X (size (L + 2)) (aeval Q P) :=
    core_arithmetic_le_lem_6308 hX1 le_rfl (by rw [polynomial_rings_le_lem_490, ← hN]; exact polynomial_rings_le_lem_1824 hN2) hR
  have hDX : D + 1 ≤ X ^ size (L + 2) := by
    have h1 : X ^ (N * N) + 1 ≤ X ^ (N * N + 1) := by
      rw [pow_succ]
      have : 1 ≤ X ^ (N * N) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : N * N + 1 ≤ size (L + 2) := by
      rw [polynomial_rings_le_lem_490, ← hN]
      have := polynomial_rings_le_lem_1824 hN2
      nlinarith
    calc D + 1 ≤ X ^ (N * N) + 1 := Nat.add_le_add_right h_prod_le_hyp_10 1
      _ ≤ X ^ (N * N + 1) := h1
      _ ≤ X ^ size (L + 2) := Nat.pow_le_pow_right (by omega) h2
  have hw : ∀ o : Option ι, 𝒢.MatrixLinearNs2330 X (L + 2) (o.elim (D : 𝒢.K)⁻¹ y) := by
    rintro (_ | i)
    · exact polynomial_rings_prop_lem_222 𝒢 h_lt_hyp_780 hDX
    · exact 𝒢.polynomial_rings_le_lem_1544 hX1 le_rfl (by omega) (hy i)
  have hcard : card (Option ι) ≤ 2 ^ (a + 1) := by
    rw [Fintype.card_option]
    have := @Nat.lt_two_pow_self (a + 1)
    omega
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := (h_eq_hyp_9320 F 𝒢 (a + 1) X (L + 2)).2.2.2.1 (Option ι) (fun o => o.elim (D : 𝒢.K)⁻¹ y) (aeval Q P)
    (by omega) (by omega) hX hcard hw hR'
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400 c y h_lt_hyp_780.ne' m hm P]
  refine 𝒢.polynomial_rings_le_lem_1544 hX1 le_rfl ?_ matrix_linear_eq_of_mvpoly_poly_lem_444
  exact polynomial_rings_le_lem_1606 L a

end Arithmetic2.V.SharpForm
