import Proofs.AbelianHeights.HeightTransferWittSubspaceMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs2974ArtinGalois14

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Height Module AbcStatement V.EffectiveForm

theorem abelian_heights_eq_lem_1726 : IsAbelianHeightsLePred44 := by
  intro G₀ G G' le hL witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_of_log_lem_2 g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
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
      (Fintype.card_fin _).trans_le (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134), fun b => artin_galois_prop_lem_3028 (le_trans (by omega) matrix_linear_mem_of_mvpoly_poly_lem_134) (size b)⟩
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
  refine key.imp (fun h => abelian_heights_prop_lem_178 (hL.le hb (by norm_num)) (by rwa [comp] at h)) fun h => ?_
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
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * (count_2 B e y + Real.log |(discr F : ℝ)|) +
    (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y + d * G₀ (G^[5] g + d) ≤ _ by linarith))
  field_simp
  ring

end Arithmetic2.HeightTransfer
