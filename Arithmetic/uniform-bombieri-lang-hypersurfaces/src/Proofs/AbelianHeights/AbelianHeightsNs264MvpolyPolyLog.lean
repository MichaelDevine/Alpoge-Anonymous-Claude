import Proofs.MatrixLinear.AbelianHeightsNs264PolynomialRingsLe
import Proofs.AbelianHeights.DivisorialModelsCoreArithmetic2840
import Proofs.ArtinGalois.ArtinGaloisNs2974ArtinGalois14

namespace Arithmetic2.AbelianHeightsNs264

open MvPolynomial NumberField Height Module AbcStatement V.EffectiveForm HeightTransfer

def IsMvpolyPolyLogHeightExistsPred36 (G : ℕ → ℕ) : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M) (q : X.K), Data2 g B e p → X.PolynomialRingsNs10 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → AlgOfSize g (X.x ∘ X.T) q → (∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * count_2 B e y + (k + 1) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem abelian_heights_prop_lem_662 {G₀ G G' : ℕ → ℕ} (le : ∀ b, G₀ b ≤ G b) (hL : Lift G G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (core_arithmetic_eq_of_log_lem_2 : DivisorialModels.IsWittSubspaceEqPred666 G₀) : IsMvpolyPolyLogHeightExistsPred36 G' := by
  intro g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.core_arithmetic_le_lem_262 i g
  have two : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have hM := hd.1
  have hn := X.abs_le_lem_20
  let P := ArtinGaloisNs2974.mvpoly_poly_eq_lem_28 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), ArtinGaloisNs2974.artinGaloisDef_14 X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => ArtinGaloisNs2974.artin_galois_eq_zero_lem_540 w (X.prod_ne_zero_lem_38 i)
  have size : ∀ b, AlgOfSize g (X.x ∘ X.T) (ArtinGaloisNs2974.artinGaloisDef_14 X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := ArtinGaloisNs2974.artin_galois_exists_lem_28 X.one b
    rw [hc _ _ X.one]
    exact hX c
  have coreArithmeticDef_352 : ∀ {s}, Bounded2 g s → Bounded2 (G^[5] g) (ArtinGaloisNs2974.matrix_linear_eq_zero_of_det_lem X.x s) := fun h =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.up (hG.log_le_lem_14 (up 0) (by simp)) (by norm_num)) (ArtinGaloisNs2974.core_arithmetic_eq_lem_270 h)
  have quot : ∀ i, QuotOfSize (G^[5] g) (ArtinGaloisNs2974.artinGaloisDef_14 X.x X.x) (aeval X.x (p i) * q / X.combinatorics_graph_le_lem_16 (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : AlgOfSize (G (G^[3] g)) X.artinGaloisDef_576.y (aeval X.x (p i) * q / X.combinatorics_graph_le_lem_16 (X.x ∘ X.T) ^ m) := by
      refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 X.artinGaloisDef_576 _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, mvpoly_poly_eq_lem_34,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [artin_galois_prop_lem_3028 (up 3) hs, artin_galois_prop_lem_3028 (up 3) (hX b)]
      · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hd.2.2 i) _) (mvpoly_poly_inj_le_lem_8 _)) (polynomial_rings_prop_of_mvpoly_poly_lem_318
          ((combinatorics_graph_eq_lem_6106 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => mvpoly_poly_inj_le_lem_8 _).2 m))
        refine hG.log_le_lem_14 (hG.up (le_trans (by omega) two) (by norm_num)) (hG.tensor_liouville_le_lem_8 (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.matrix_det_prod_le_lem_6]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.core_arithmetic_le_lem_36 _).le
    rw [← h₅]
    exact witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.1 X.artinGaloisDef_576 _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134),
      (Fintype.card_fin _).trans_le (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134),
      fun b => artin_galois_prop_lem_3028 (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134) (size b)⟩
      h₄ (P.adjoin_x.ge trivial)
  have h₀ := ArtinGaloisNs2974.polynomial_rings_eq_zero_of_mvpoly_poly_lem hy
  have h₁ := ArtinGaloisNs2974.matrix_lt_lem_42 hy X.one
  have key := core_arithmetic_eq_of_log_lem_2 (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => ArtinGaloisNs2974.matrix_linear_eq_zero_of_det_lem X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact artin_galois_prop_lem_3028 (up 5) (size b),
      fun j => coreArithmeticDef_352 (hd.2.1 j).2⟩, hG.up (hG.log_le_lem_14 (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := ArtinGaloisNs2974.artin_galois_eq_lem_7100 X.one O b hb
      obtain ⟨u, u₁, tensorLiouvilleDef_56, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at tensorLiouvilleDef_56, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => coreArithmeticDef_352 (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (ArtinGaloisNs2974.matrix_linear_eq_zero_of_det_lem X.x (p i)) = _ from ArtinGaloisNs2974.artin_galois_eq_of_mvpoly_poly_lem_54 (fun _ h => h) _]
      field_simp)
    F (ArtinGaloisNs2974.artinGaloisDef_14 X.x y) (ArtinGaloisNs2974.mvpoly_poly_eq_lem_874 hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14
    (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 5 _))))
  refine key.imp (fun h => abelian_heights_prop_lem_178 (hL.le ((le _).trans (hG.abelian_heights_le_lem_2 (i := 5) le_rfl)) (by norm_num))
    (by rwa [comp] at h)) fun h => ?_
  have hc : P.IsPrimeSpectrumIdealNormIdealLtPred4 (ArtinGaloisNs2974.artinGaloisDef_14 X.x y) = count_2 B e y / d := by
    simp only [Pair.IsPrimeSpectrumIdealNormIdealLtPred4, count_2, P, ArtinGaloisNs2974.artin_galois_eq_of_mvpoly_poly_lem_54 h₀, ArtinGaloisNs2974.artin_galois_iff_lem_290 _ X.one h₀ h₁]
    rfl
  simp only [ArtinGaloisNs2974.artin_galois_eq_of_mvpoly_poly_lem_54 h₀] at h
  rw [hc, ArtinGaloisNs2974.log_height_eq_lem_12 h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.tensor_liouville_le_lem_8 ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (polynomial_rings_le_lem_1688 F))
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * count_2 B e y + (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y +
    d * G₀ (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) ≤ _ by linarith))
  field_simp

theorem abelian_heights_prop_lem_714 {G G' : ℕ → ℕ} (hL : Lift G G') (core_arithmetic_eq_of_log_lem_2 : IsMvpolyPolyLogHeightExistsPred36 G) (small : IsMvpolyPolyExistsPred58 G) :
    IsMvpolyPolyLogHeightExistsPred10 G' := by
  intro g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.core_arithmetic_le_lem_262 i g
  have two : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.tensor_liouville_le_lem_8 (le_trans (by omega) two) (le_trans (by omega) two)
  have h_step_hyp_16924 : j * g ≤ G^[3] g := hG.tensor_liouville_le_lem_8 j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) h_step_hyp_16924
  have hd' := hd.pow j (up 3) h_step_hyp_16924
  obtain ⟨L, q', L₀, L₁, hq', hs, core_arithmetic_exists_lem_544⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3))
    hw ne (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.abelian_heights_le_lem_2 le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.core_arithmetic_le_lem_36 _).trans_le four
  have key := core_arithmetic_eq_of_log_lem_2 (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.tensor_liouville_le_lem_8 L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.tensor_liouville_le_lem_8 succ L₄)) ne hq'
    (artin_galois_prop_lem_3028 (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using core_arithmetic_exists_lem_544 i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14
    (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 5 _)))) (by norm_num)
  refine key.imp (abelian_heights_prop_lem_178 (hL.le (hG.abelian_heights_le_lem_2 (i := 5) le_rfl) (by norm_num))) fun h => ?_
  rw [log_height_eq_lem_60, log_height_eq_lem_60] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have h_eq_hyp_2906 : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have hc := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (polynomial_rings_le_lem_1688 F))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← h_eq_hyp_2906]
    ring
  push_cast
  nlinarith

end Arithmetic2.AbelianHeightsNs264
