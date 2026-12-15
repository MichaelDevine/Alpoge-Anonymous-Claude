import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart6
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3914CoreArithmeticEqPart6

namespace Arithmetic2.CurveHeights
def polynomialRingsDef_538 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def polynomialRingsDef_632 (c n E k : ℕ) : ℕ := (k + 1) * EffectiveAbcEngine.coreArithmeticDef_2604 c n E ^ 2
def polynomialRingsDef_524 (a s n k : ℕ) : ℕ :=
  polynomialRingsDef_632 ((2 * s + 3) * a) n (EffectiveAbcEngine.coreArithmeticDef_2032 s k) (MatrixLinearNs1664.coreArithmeticDef_2322 a s n k)
def IsMvpolyPolyCardLePred12 (a s n k : ℕ) : ℕ := (polynomialRingsDef_538 (polynomialRingsDef_524 a s n k) + 1) * MatrixLinearNs1664.coreArithmeticDef_2322 a s n k
end Arithmetic2.CurveHeights

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial EffectiveAbcEngine Arithmetic2.E Arithmetic2.E.WittSubspaceNs908

variable [PolynomialRingsNs10] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem polynomial_rings_prop_of_card_lem_22 (span : ArtinGaloisNs674) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : ConvexMeasureConeNs24 ι κ φ n s k) (he : 0 ≤ e)
    (abelian_heights_eq_lem_3072 : (2 * s + 8) * e ≤ artinGaloisDef_1422 k s) (coreArithmeticDef_1230 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / artinGaloisDef_1422 k s) ≤ PolynomialRingsNs10.sz k)
    (hF : ∀ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).MatrixLinearNs126 → (∀ l, (polynomialRingsDef_1060 ι κ φ n s k x).τ l ≤ 1) →
      IsCoreArithmeticLePred260 (polynomialRingsDef_1060 ι κ φ n s k x) (IsAbsLePred192 e) e → IsPrimeExistsPred30 (polynomialRingsDef_1060 ι κ φ n s k x) (IsAbsLePred192 e) e J₀ Q) :
    IsPrimeCoprimeSumExistsPred ι κ φ n s k (max J₀ ((Q + 1) * PolynomialRingsNs10.sz k)) ((Q + 1) * PolynomialRingsNs10.sz k) := by
  intro J pl w g τ γ M hJ' hτ matrix_linear_eq_lem_8968 hM h_matrix_hyp_10
  have h_lt_hyp_1466 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have matrix_eq_zero_lem_168 : (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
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

namespace Arithmetic2.CurveHeights
open EffectiveAbcEngine

section
open PlacedTensorLiouville PlacedTensorLiouville.Heights E E.CoreArithmeticNs3364 E.CoreArithmeticNs3914

theorem polynomial_rings_prop_lem_970 (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (J : ℝ) (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k) (matrix_eq_zero_lem_168 : coreArithmeticDef_850 T.n m ≤ J) :
    IsPrimeZmodExistsPred8 T polynomial_rings_prop_lem_952 s m (polynomialRingsDef_538 m) J := by
  obtain ⟨mvpolyPolyDef_182⟩ := G.core_arithmetic_eq_lem_4178
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 mvpolyPolyDef_182
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  obtain ⟨-, n0, hQ, h_eq_hyp_8096⟩ := core_arithmetic_le_lem_5446 hyp
  have convexMeasureDef_696 : 10 ^ 6 * (coreArithmeticDef_1512 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_eq_hyp_8096
    have h₁ : coreArithmeticDef_1512 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold coreArithmeticDef_1512; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (coreArithmeticDef_1512 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_hyp_45786, hK, depth⟩ := core_arithmetic_eq_lem_18876 T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [coreArithmeticDef_850, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) matrix_eq_zero_lem_168)
  have hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_hyp_45786
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 convexMeasureDef_696)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := core_arithmetic_prop_lem_2590.val_fld_1744 core_arithmetic_prop_lem_3032 T.n _ _ _ _ J t (core_arithmetic_prop_of_log_lem_16 hT hK (log_le_lem_1422 n0 hT hK depth)) hQ h_eq_hyp_8096 h_step_hyp_45786
  obtain ⟨S, num, matrix_linear_mem_of_mvpoly_poly_lem_134, sizes⟩ :=
    core_arithmetic_eq_lem_5848 @core_arithmetic_eq_lem_8736 d (ConvexMeasureNs1788.core_arithmetic_eq_lem_5412 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact core_arithmetic_prop_lem_348 ⟨num, matrix_linear_mem_of_mvpoly_poly_lem_134, hQ, n0, h_eq_hyp_8096, h_step_hyp_45786, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans matrix_eq_zero_lem_168) le_rfl
end

section
open PlacedTensorLiouville PlacedTensorLiouville.Heights E

theorem polynomial_rings_prop_of_card_lem_12 (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (c E : ℕ) (wf : T.MatrixLinearNs126) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : IsCoreArithmeticLePred260 T polynomial_rings_prop_lem_952 (1 / E)) :
    IsPrimeExistsPred30 T polynomial_rings_prop_lem_952 (1 / E) (coreArithmeticDef_850 T.n (polynomialRingsDef_632 c T.n E T.k)) (polynomialRingsDef_538 (polynomialRingsDef_632 c T.n E T.k)) := by
  intro J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  obtain ⟨s, coreArithmeticDef_2880, h_step_hyp_6876, convexMeasureDef_132, sF, witt_subspace_eq_of_mvpoly_poly_lem_350⟩ := core_arithmetic_eq_lem_12134 T.dep T.n c E wf.ne wf.dep hc hE
  have MatrixLinearNs1284 : 4 ≤ coreArithmeticDef_2604 c T.n E := by
    have pos : 0 < coreArithmeticDef_2604 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold polynomialRingsDef_632 at matrix_eq_zero_lem_168 ⊢
  generalize coreArithmeticDef_2604 c T.n E = F at *
  have CoreArithmeticNs2568 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) CoreArithmeticNs2568
  generalize (1 : ℝ) / E = e at *
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_le_hyp_10682 : (4 : ℝ) ≤ F := by exact_mod_cast MatrixLinearNs1284
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h_lt_hyp_1158 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have ArtinGaloisNs1316 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have ConvexMeasureNs1902 : 0 ≤ J := (Nat.cast_nonneg _).trans matrix_eq_zero_lem_168
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ :=
    polynomial_rings_prop_lem_970 (IsCoreArithmeticLePred212 e T) (fun v => (1 - e) * polynomial_rings_prop_lem_952 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨card_eq_lem_666 wf he matrix_linear_eq_zero_lem_1192 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), coreArithmeticDef_2880.trans ArtinGaloisNs1316, h_step_hyp_6876, convexMeasureDef_132,
      sF.trans (mul_le_mul_of_nonneg_right ArtinGaloisNs1316 s.convex_measure_le_lem_744.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact core_arithmetic_le_lem_216 he matrix_linear_eq_zero_lem_1192 (sp r hr).1 (sp r hr).2.1)
    matrix_eq_zero_lem_168 M hM (h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by linarith) ConvexMeasureNs1902))
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_not_hyp_164, ex, un, h_mem_hyp_2170, h_step_hyp_48762, rules⟩ := hy y a (core_arithmetic_prop_lem_1648 hV)
  have σ1 : 1 ≤ σ := by linarith
  have MatrixLinearNs996 := s.convex_measure_le_lem_744
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_mem_hyp_2170) MatrixLinearNs996.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) convexMeasureDef_132
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_not_hyp_164, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_mem_hyp_2170).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_step_hyp_48762)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_step_hyp_48762
  · have law := witt_subspace_eq_of_mvpoly_poly_lem_350 p W ζ σ X y' T.k wf.card.2.2 ex un h_mem_hyp_2170 h_step_hyp_48762
    refine ⟨_, law, core_arithmetic_eq_lem_3106 he matrix_linear_eq_zero_lem_1192 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) linear_recurrence_eq_lem_476, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

open ConstantTuple ConstantTuple.PolynomialRingsNs1018 in
theorem polynomial_rings_prop_of_card_lem_10 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.IsPrimeCoprimeSumExistsPred ι κ φ n s k (max (coreArithmeticDef_850 n (polynomialRingsDef_524 a s n k)) (IsMvpolyPolyCardLePred12 a s n k))
      (IsMvpolyPolyCardLePred12 a s n k) := by
  letI := MatrixLinearNs1664.coreArithmeticDef_1328 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have abs_le_lem_2164 : ConvexMeasureConeNs24 ι κ φ n s k :=
    MatrixLinearNs1664.core_arithmetic_prop_of_card_lem_20 hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (PolynomialRingsNs1992.abelianHeightsDef_770 (Fintype.card ι) n (polynomialRingsDef_390 k s)) (mvpolyPolyDef_666 (Fintype.card ι) n (polynomialRingsDef_390 k s)))
  have four : 4 ≤ coreArithmeticDef_2032 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine polynomial_rings_prop_of_card_lem_22 (MatrixLinearNs1664.core_arithmetic_eq_lem_15188 a s n PolynomialRingsNs1992.core_arithmetic_eq_lem_14550) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk abs_le_lem_2164
    (by positivity) (polynomial_rings_le_lem_502 hk hs) (combinatorics_graph_le_lem_848 hk a s n)
    fun x wf hτ sp => polynomial_rings_prop_of_card_lem_12 _ _ ((2 * s + 3) * a) (coreArithmeticDef_2032 s k) wf hτ ?_ four sp
  show Fintype.card (CombinatoricsGraphNs618 ι κ φ s) ≤ _
  exact MatrixLinearNs1664.card_le_lem_608 hι hκ hφ ha

end Arithmetic2.CurveHeights
