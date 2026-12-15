import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsLePart2
import Proofs.CoreArithmetic.MatrixLinearNs1664CardLe608
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial EffectiveAbcEngine Arithmetic2.E Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable [PolynomialRingsNs10] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem polynomial_rings_prop_lem_450 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ artinGaloisDef_1422 k s) (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) (P : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))))
    (hP : P.CoreArithmeticNs186 (absDef_424 a)) : ((polynomialRingsDef_996 κ n x i P).K (.inl ())).CoreArithmeticNs186 (absDef_424 a) := by
  have h0 := PolynomialRingsNs218.polynomial_rings_le_lem_590 (s := s) hk
  have two : a ≤ 2 * artinGaloisDef_1422 k s := by linarith
  refine (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold polynomialRingsDef_1168
  refine (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem polynomial_rings_prop_of_abs_lem_16 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ artinGaloisDef_1422 k s) (x : CoreArithmeticNs30 ι φ s k) :
    ∀ j : ℕ, (absDef_298 κ n x j).CoreArithmeticNs186 (absDef_424 a)
  | 0 => ha
  | j + 1 => by
    rw [PolynomialRingsNs218.polynomial_rings_lt_lem_144]
    split_ifs with h
    · exact ⟨polynomial_rings_prop_of_abs_lem_16 hk ha x j, polynomial_rings_prop_lem_450 hk ha x ⟨j, h⟩ _ (polynomial_rings_prop_of_abs_lem_16 hk ha x j)⟩
    · exact polynomial_rings_prop_of_abs_lem_16 hk ha x j

theorem polynomial_rings_prop_lem_1646 (hk : 1 ≤ k) (he : 0 ≤ e) (abelian_heights_eq_lem_3072 : (2 * s + 8) * e ≤ artinGaloisDef_1422 k s) (x : CoreArithmeticNs30 ι φ s k) :
    IsCoreArithmeticLePred260 (polynomialRingsDef_1060 ι κ φ n s k x) (IsAbsLePred192 e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ artinGaloisDef_1422 k s := le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) abelian_heights_eq_lem_3072
  obtain ⟨h₁, h₂⟩ := polynomial_rings_le_lem_60 (ι := ι) (B := matrixLinearDef_164 ι n s k) he i
  have one : (1 : ℝ) ≤ PolynomialRingsNs10.sz k := by exact_mod_cast (show 1 ≤ PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans (by linarith [PolynomialRingsNs218.polynomial_rings_le_lem_152 (s := s) hk]) one), two,
    polynomial_rings_prop_lem_450 hk two x i _ (polynomial_rings_prop_of_abs_lem_16 hk two x i)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_162 (span : ArtinGaloisNs674) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : ConvexMeasureConeNs24 ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ}
    {len : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))) → ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : PolynomialRingsNs10.sz k < p) (hN : (PolynomialRingsNs10.sz k : ℝ) ≤ N) (prop_fld_854 : N ^ 3 ≤ p) (hy : TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (abelian_heights_eq_lem_3072 : (2 * s + 8) * e ≤ artinGaloisDef_1422 k s)
    (coreArithmeticDef_1230 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / artinGaloisDef_1422 k s) ≤ PolynomialRingsNs10.sz k)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : PrimePrimeStruct8 p (absDef_140 ι κ φ n s) N e (PolynomialRingsNs10.sz k) y' len) {x : CoreArithmeticNs30 ι φ s k}
    {dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (core_arithmetic_prop_of_abs_lem_6 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (val_fld_2332 : HeightGap x dq)
    (hR : IsCoreArithmeticLePred464 (polynomialRingsDef_1060 ι κ φ n s k x) (IsAbsLePred192 e) len dp (2 * e) (1 / (PolynomialRingsNs10.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (h_eq_hyp_5914 : IsPolynomialRingsLePred62 x g τ γ) : IsMvpolyPolyPropPred30 n s k p z ρ u g τ γ := by
  intro F hF
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i, hi, G, hG, h_ne_zero_hyp_1506⟩ := matrix_linear_eq_of_prime_abs_lem p _ τ γ _ _ s F hF coeff_ne_zero_of_val_lem
  have hk : 1 ≤ k := hn.trans_le hnk
  have val_fld_4070 : 0 < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)) hN
  have three : 3 * e ≤ artinGaloisDef_1422 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) abelian_heights_eq_lem_3072
  let i' : Fin s := ⟨i, hi⟩
  have card_le_lem_1152 := matrix_linear_le_lem_2330 polynomial_rings_eq_lem_488 matrix_linear_lt_lem_460 mvpoly_poly_supp_subset_lem_2 matrix_linear_eq_lem_7042 matrix_linear_eq_lem_11390 witt_subspace_exists_lem_120 ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' h_eq_hyp_5914
    (fun c => (hρ c).1) hu hp hN prop_fld_854 hy i' (fun _ => G) (fun _ => hG)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (AlgClosureLoc6 p) (absDef_140 ι κ φ n s) (wittDef_82 p (AlgClosureLoc6 p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (polynomialRingsDef_1172 k s (i' + 1) N), IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [matrix_linear_prop_of_prime_lem_16 p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_ne_zero_hyp_1506
  obtain ⟨-, ok, short, -⟩ := CoreArithmeticNs2322.CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 _ ((polynomial_rings_eq_lem_6884 ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := witt_subspace_eq_of_mvpoly_poly_lem_350.lower (.inr (.inl i')) (IsAbsLePred118 κ i') _ (polynomialRingsDef_194 κ n x i') _ ⟨_, PolynomialRingsNs218.polynomial_rings_mem_lem_46 i'⟩
    (polynomial_rings_le_lem_60 (ι := ι) (B := matrixLinearDef_164 ι n s k) he i').1 ok short matrix_linear_eq_of_mvpoly_poly_lem_12 fun R hR => card_le_lem_1152 R
      (matrix_linear_mem_of_prime_lem_30 p _ (IsAbsLePred118 (ι := ι) (φ := φ) κ i') val_fld_4070.le (three.trans (matrix_linear_le_lem_734 hL.pos _)) hR).1
      (matrix_linear_mem_of_prime_lem_30 p _ (IsAbsLePred118 (ι := ι) (φ := φ) κ i') val_fld_4070.le (three.trans (matrix_linear_le_lem_152 k s _)) hR).2
  exact low.not_gt (polynomial_rings_prop_of_tot_deg_lem span hL hk hn hρ hu hp val_fld_4070 hy he abelian_heights_eq_lem_3072 coreArithmeticDef_1230 witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_prop_of_abs_lem_6 val_fld_2332 hR i')

theorem polynomial_rings_prop_of_card_lem_18 (span : ArtinGaloisNs674) {Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : ConvexMeasureConeNs24 ι κ φ n s k) (he : 0 ≤ e)
    (abelian_heights_eq_lem_3072 : (2 * s + 8) * e ≤ artinGaloisDef_1422 k s) (coreArithmeticDef_1230 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / artinGaloisDef_1422 k s) ≤ PolynomialRingsNs10.sz k)
    (hF : ∀ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).MatrixLinearNs126 → (∀ l, (polynomialRingsDef_1060 ι κ φ n s k x).τ l ≤ 1) →
      IsCoreArithmeticLePred260 (polynomialRingsDef_1060 ι κ φ n s k x) (IsAbsLePred192 e) e → IsPrimeExistsPred30 (polynomialRingsDef_1060 ι κ φ n s k x) (IsAbsLePred192 e) e Q Q) :
    IsPrimeCoprimeSumExistsPred ι κ φ n s k ((Q + 1) * PolynomialRingsNs10.sz k) ((Q + 1) * PolynomialRingsNs10.sz k) := by
  intro J pl w g τ γ M matrix_eq_zero_lem_168 hτ matrix_linear_eq_lem_8968 hM h_matrix_hyp_10
  have hs := hL.le
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := polynomial_rings_eq_lem_6884 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_le_hyp_12350 : 1 ≤ PolynomialRingsNs10.sz k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350) matrix_eq_zero_lem_168
  obtain ⟨x, hA, hG, -⟩ := combinatorics_graph_le_lem_950 ι φ s k hι hφ schemes_curves_mem_lem_272 hs g τ γ (fun j f => artinGaloisDef (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((matrix_linear_eq_lem_8968 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_600.le, by
      rw [div_le_iff₀ h_lt_hyp_600]; linarith [((matrix_linear_eq_lem_8968 j hj).1 f).2.2.2]⟩, (matrix_linear_eq_lem_8968 j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2⟩)
  have hM' : artinGaloisDef M ≤ ((polynomialRingsDef_1060 ι κ φ n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  have h_lt_hyp_1466 : (Q : ℝ) ≤ J := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    exact_mod_cast (show Q ≤ (Q + 1) * PolynomialRingsNs10.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350))
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hF x (hwf x) (core_arithmetic_le_lem_530 ι κ φ n s k x schemes_curves_mem_lem_272) (polynomial_rings_prop_lem_1646 schemes_curves_mem_lem_272 he abelian_heights_eq_lem_3072 x) J h_lt_hyp_1466 M hM hM'
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, ?_⟩
  intro y ex ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, N, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (polynomial_rings_le_lem_1736 polynomial_rings_eq_lem_1044 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x matrix_eq_zero_lem_168 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1⟩) h_dvd_hyp_212 h_step_hyp_28484 (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, h_step_hyp_3920, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_le_lem_26⟩ := abs_eq_lem_656 ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_hyp_18680 hz
  obtain ⟨len, witt_subspace_eq_of_mvpoly_poly_lem_350, rules⟩ := h_step_hyp_58996 _ hrep
  exact polynomial_rings_prop_of_mvpoly_poly_lem_162 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, log_height_le_lem_26 c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact schemes_curves_mem_lem_272) hkp h_le_hyp_13218 prop_fld_854 (fun _ _ => Int.ModEq.refl _) he abelian_heights_eq_lem_3072 coreArithmeticDef_1230 witt_subspace_eq_of_mvpoly_poly_lem_350
    (dq := fun i f => artinGaloisDef (w i f) / J) (fun _ _ => rfl) hG rules hA

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018

namespace Arithmetic2.EffectiveAbcEngine
open ConstantTuple ConstantTuple.PolynomialRingsNs1018
open ConstantTuple.Sized2 (core_arithmetic_le_lem_2904 core_arithmetic_le_lem_4406)

theorem polynomial_rings_le_lem_502 {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (coreArithmeticDef_2032 s k : ℝ)) ≤ artinGaloisDef_1422 k s := by
  have q := core_arithmetic_le_lem_2904 k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 := Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ coreArithmeticDef_2032 s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by rw [coreArithmeticDef_2032, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [core_arithmetic_eq_lem_10264 k s hk, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by unfold coreArithmeticDef_2032; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem combinatorics_graph_le_lem_848 {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / artinGaloisDef_1422 k s) ≤ MatrixLinearNs1664.coreArithmeticDef_2322 a s n k := by
  have q := core_arithmetic_le_lem_2904 k
  have hX := core_arithmetic_le_lem_4406 (s := s) hk le_rfl
  rw [core_arithmetic_eq_lem_10264 k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤ MatrixLinearNs1664.coreArithmeticDef_2322 a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize MatrixLinearNs1664.coreArithmeticDef_2322 a s n k = R at h
  exact_mod_cast h

theorem core_arithmetic_eq_lem_6700 : IsCoreArithmeticEqPred126 := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  letI := MatrixLinearNs1664.coreArithmeticDef_1328 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have abs_le_lem_2164 : ConvexMeasureConeNs24 ι κ φ n s k :=
    MatrixLinearNs1664.core_arithmetic_prop_of_card_lem_20 hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (PolynomialRingsNs1992.abelianHeightsDef_770 (Fintype.card ι) n (polynomialRingsDef_390 k s)) (mvpolyPolyDef_666 (Fintype.card ι) n (polynomialRingsDef_390 k s)))
  have four : 4 ≤ coreArithmeticDef_2032 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine polynomial_rings_prop_of_card_lem_18 (MatrixLinearNs1664.core_arithmetic_eq_lem_15188 a s n hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk abs_le_lem_2164
    (by positivity) (polynomial_rings_le_lem_502 hk hs) (combinatorics_graph_le_lem_848 hk a s n)
    fun x wf hτ sp => hF _ _ ((2 * s + 3) * a) (coreArithmeticDef_2032 s k) wf hτ ?_ four sp
  show Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ _
  exact MatrixLinearNs1664.card_le_lem_608 hι hκ hφ ha

end Arithmetic2.EffectiveAbcEngine
