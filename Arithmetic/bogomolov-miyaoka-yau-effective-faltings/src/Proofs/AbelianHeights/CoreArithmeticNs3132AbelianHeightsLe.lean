module
public import Proofs.CoreArithmetic.CoreArithmeticNs3132CoreArithmeticMem
public import Proofs.CoreArithmetic.CoreArithmeticNs3132PolynomialRingsNe
public import Proofs.AbelianHeights.CoreArithmeticNs3132LogPrimeExists

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

private theorem abelian_heights_le_lem_1028 {X J B B' c N : ℝ} (h : X ≤ J + B) (hc : c ≤ N) (hB : 0 ≤ B') :
    X - N - B ≤ J - c + B' := by
  linarith

private theorem abelian_heights_le_lem_722 {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - B ≤ J - c + B' := by
  linarith

private theorem abelian_heights_le_lem_122 {S A B C Y E₀ D SchemesCurvesNs794 : ℝ} (hS : S = A + B - C) (h_sum_eq_hyp_14 : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ SchemesCurvesNs794) : A + B ≤ Y + SchemesCurvesNs794 := by
  linarith

theorem abelian_heights_prop_lem_504 (hPL : WittSubspaceNs188) (h_step_hyp_40508 : AbelianHeightsStruct226) (h_le_hyp_3118 : SchemesCurvesNs884)
    (hFE : InjStruct16) (hCF : SchemesCurvesStruct44) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (h_eq_hyp_2758 : ArtinGaloisNs2880 G) (hBC : IsCoreArithmeticLePred46 G) (h_mem_hyp_258 : IsAbelianHeightsExistsPred206 G) (h_mem_hyp_3406 : ArtinGaloisStruct518 G)
    (h_ne_zero_hyp_1504 : IsValExistsPred54 G) (h_le_hyp_3870 : ArtinGaloisStruct56 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (h_mem_hyp_3848 : IsFinrankLogSuppExistsPred e err)
    {E : ℕ → ℕ → ℕ} {PolynomialRingsNs308 : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (IsCoreArithmeticLePred236 G e g d) ≤ E g d)
    (h_step_hyp_43784 : ∀ g d (L : ℝ), 0 ≤ L → err (coreArithmeticDef_1508 G g) d L +
      (d * G (coreArithmeticDef_2906 G g) + 2 * d * Real.log (G (coreArithmeticDef_2906 G g)).factorial) ≤ PolynomialRingsNs308 g d L) :
    IsCoreArithmeticLePred134 E PolynomialRingsNs308 := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have h_step_hyp_58940 := combinatorics_graph_le_lem_1332 hG
  obtain ⟨h1, h_step_hyp_54206, hpos, h_le_hyp_10002, hab, matrix_linear_eq_lem_6442, h_step_hyp_62868⟩ := abelian_heights_le_lem_248 hG e g (finrank ℚ F)
  have h_ne_zero_hyp_186 := h_step_hyp_58940 (IsCoreArithmeticLePred236 G e g (finrank ℚ F))
  have h_le_hyp_1616 := hE g (finrank ℚ F)
  have val_fld_2938 := h_step_hyp_58940 (coreArithmeticDef_2906 G g)
  have hgg := h_step_hyp_58940 g
  have h_le_hyp_13534 : G g ≤ coreArithmeticDef_2906 G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans h_step_hyp_54206)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, h_step_hyp_8818, hgen⟩ := h_eq_hyp_2758 k V q s 𝒜 F P (hP 0)
  rcases hgen (IsCoreArithmeticLePred236 G e g (finrank ℚ F)) (polynomial_rings_le_lem_1326 (by omega) h𝒜) with hx | hz
  · exact Or.inl (abelian_heights_prop_lem_178 h_le_hyp_1616 hx)
  have h_mem_hyp_4080 : ∀ b ≤ IsCoreArithmeticLePred236 G e g (finrank ℚ F), IsWittSubspaceMemPred14 b 𝒜.τ z := fun b hb =>
    core_arithmetic_prop_lem_2374 hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | h_step_hyp_7160
  · exact Or.inl (abelian_heights_prop_lem_178 (by omega) hx)
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := (h_step_hyp_40508 k V 𝒜.τ 𝒜.independent).2
  have hxc := artin_galois_eq_lem_2252 𝒜 deriv_sum_eq_of_coeff_lem
  have h_cont_hyp_276 : ∀ b f, AlgOfSize b 𝒜.τ f → AlgOfSize b ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x ∘ artinGaloisDef_470 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, IsWittSubspaceMemPred14 b 𝒜.τ z → IsWittSubspaceMemPred14 b ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x ∘ artinGaloisDef_470 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x ∘ artinGaloisDef_470 𝒜 = P.value_2 ∘ 𝒜.τ := by
    funext i
    rw [← h_step_hyp_8818]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, Exceptional b (z.val ∘ (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x ∘ artinGaloisDef_470 𝒜) →
      Exceptional b (P.value_2 ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases h_le_hyp_3870 (coreArithmeticDef_2906 G g) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) (q + 1) s m 𝒜.t a σ
      (artin_galois_prop_lem_1386 h𝒜 h1 deriv_sum_eq_of_coeff_lem) (by omega) hA.1 (by omega)
      (fun i j => h_cont_hyp_276 _ _ <| artin_galois_prop_lem_3028 (by omega) (h𝒜.2 i j))
      (fun i => ⟨polynomial_rings_ne_zero_lem_36 (hU i) (ha i).1,
        h_cont_hyp_276 _ _ <| artin_galois_prop_lem_3028 (by omega) (ha i).2⟩)
      (fun l => h_cont_hyp_276 _ _ <| artin_galois_prop_lem_3028 (by omega) (hσ l)) hA.2.1
      (core_arithmetic_eq_lem_8408 hA)
      (fun i O hO l => core_arithmetic_mem_lem_548 hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (h_mem_hyp_4080 _ h_step_hyp_62868)) with hx | h_le_hyp_3772
  · exact Or.inl (abelian_heights_prop_lem_178 (by omega) (hxe _ hx))
  rcases h_mem_hyp_3848 (coreArithmeticDef_1508 G g) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜)
      (artin_galois_prop_lem_1386 h𝒜 (by omega) deriv_sum_eq_of_coeff_lem) (artin_galois_prop_lem_1360 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12) F z
      (hxg _ (h_mem_hyp_4080 _ matrix_linear_eq_lem_6442))
      with hx | hsum
  · exact Or.inl (abelian_heights_prop_lem_178 (by omega) (hxe _ hx))
  right
  intro c T D h hc hD
  rw [← h_step_hyp_8818]
  have hb : ∀ (w : Place F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (factorial_2 (coreArithmeticDef_2906 G g)) := by
    intro w j
    rw [h_step_hyp_8818]
    exact (h_step_hyp_7160 w (c w) (hc w) j).trans (abelian_heights_le_lem_422 hPL w h_le_hyp_13534)
  have h_step_hyp_24340 : IsWittSubspaceMemPred14 (G g) 𝒜.τ z := h_mem_hyp_4080 _ (by omega)
  have h_le_hyp_5262 : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_step_hyp_24340 (hκ i).2 (polynomial_rings_ne_zero_lem_36 (hU i) (hκ i).1)).2.2.2
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_step_hyp_53272 : z.val φ ≠ 0 := (polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_step_hyp_24340 hφ h_ne_zero_hyp_34).2.2.2
  have infPlaceFinPlaceDiscrDef : ∀ w : T, z.val (h w) ≠ 0 := fun w =>
    (polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_step_hyp_24340 (hD w).2.2
      (polynomial_rings_ne_zero_lem_36 (hU _) (hD w).2.1)).2.2.2
  obtain ⟨hfin, h_step_hyp_41832⟩ := log_prop_of_supp_lem hPL (fun i => z.val (κ i)) h_le_hyp_5262 (z.val φ) h_step_hyp_53272 c T
    (fun w => z.val (h w)) infPlaceFinPlaceDiscrDef (factorial_2 (G (coreArithmeticDef_2906 G g)))
  have h_eq_hyp_9320 := hPL F
  have h_log_le_hyp_998 : ∀ (w : Place F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (h_eq_hyp_9320.2.1 w N 1).1
  have h_step_hyp_29494 : ∀ (w : Place F) {ι : Type} (u : ι → F), IsAbelianHeightsExistsPred190 w u ≤ w.logNorm := by
    intro w ι u
    unfold IsAbelianHeightsExistsPred190
    split
    · exact le_rfl
    · exact (h_eq_hyp_9320.2.1 w 1 1).2.2.1
  have key := hsum (IsLogPrimeExistsPred2 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w))
    (factorial_2 (G (coreArithmeticDef_2906 G g)))) hfin (fun w => by
      by_cases hw : w ∈ T
      · obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ := core_arithmetic_prop_lem_1308 hG hS h_mem_hyp_258 h_mem_hyp_3406 𝒜 h𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hK hφ (hκ (c w))
          (hU (c w)) (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2 z (h_mem_hyp_4080 _ h_step_hyp_62868) w (hb w)
        refine ⟨u, fun i => h_cont_hyp_276 _ _ <| artin_galois_prop_lem_3028 (by omega) (hu i), matrix_eq_zero_lem_168, ?_⟩
        simp only [IsLogPrimeExistsPred2, hw, ↓reduceDIte, ↓reduceIte]
        exact abelian_heights_le_lem_1028 hle (h_step_hyp_29494 w _) (h_log_le_hyp_998 w _)
      · obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ := core_arithmetic_prop_lem_1828 h_le_hyp_3118 hFE hCF hG hS h_ne_zero_hyp_1504 𝒜 h𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hK hφ
          (hκ (c w)) (hU (c w)) z (h_mem_hyp_4080 _ h_step_hyp_62868) w (hb w)
        refine ⟨u, fun i => h_cont_hyp_276 _ _ <| artin_galois_prop_lem_3028 (by omega) (hu i), matrix_eq_zero_lem_168, ?_⟩
        simp only [IsLogPrimeExistsPred2, hw, ↓reduceDIte, ↓reduceIte, mul_one, sub_zero]
        exact abelian_heights_le_lem_722 hle (h_log_le_hyp_998 w _))
  have h_ne_zero_hyp_280 : 0 ≤ logHeight (z.val ∘ (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x) := by
    refine log_height_le_lem_2 hPL _ 0 ?_
    change z.val ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x 0) = 1
    rw [(artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x_zero]
    simp only [Arithmetic2.V.CoreArithmeticNs62.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have h_sum_hyp_234 := core_arithmetic_le_lem_1214 h_ne_zero_hyp_280 hpos hab (h_le_hyp_3772 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_finrank_eq_hyp_22 := h_step_hyp_43784 g (finrank ℚ F) _ hL
  have hR : (((factorial_2 (G (coreArithmeticDef_2906 G g)) : ℕ+) : ℕ) : ℝ) = ((G (coreArithmeticDef_2906 G g)).factorial : ℝ) :=
    rfl
  rw [hR] at h_step_hyp_41832
  exact abelian_heights_le_lem_122 h_step_hyp_41832 h_sum_hyp_234 h_finrank_eq_hyp_22

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
