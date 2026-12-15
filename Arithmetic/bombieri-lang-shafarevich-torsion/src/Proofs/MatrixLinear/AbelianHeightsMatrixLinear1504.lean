module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear2358
public import Proofs.MatrixLinear.AbelianHeightsCardEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private def matrixLinearDef_1504 (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (matrixLinearDef_1310 M ^ ·)

private theorem abs_ne_zero_lem_186 (M n : ℕ) : matrixLinearDef_1310 M ^ n ∈ matrixLinearDef_1504 M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [matrixLinearDef_1310]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (matrixLinearDef_1310 M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [matrixLinearDef_1310]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem matrix_linear_mem_lem_502 {M : ℕ} (n : ℕ) {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) :
    matrixLinearDef_1310 M ^ n • F ∈ IsAbsMemPred30 g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (matrix_linear_mem_lem_1524 M) n) hF

private theorem matrix_linear_exists_lem_1174 {M : ℕ} {F : combinatoricsGraphDef_64 g} (T : Finset (combinatoricsGraphDef_64 g))
    (hT : ∀ G ∈ T, G ∈ IsAbsMemPred30 g M)
    (h : ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ T, ∃ n : ℕ, F = matrixLinearDef_1310 M ^ n • Γ.matrixLinearDef_40 G) :
    ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ G ∈ S, G ∈ IsAbsMemPred30 g M) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ S, Γ.matrixLinearDef_40 G = F := by
  classical
  refine ⟨(matrixLinearDef_1504 M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact matrix_linear_mem_lem_502 k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨matrixLinearDef_1310 M ^ n • G, Finset.mem_image.2 ⟨(matrixLinearDef_1310 M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨abs_ne_zero_lem_186 M n, hG⟩

private theorem prod_eq_lem_322 (c : matrixDef_596 g → ℂ) (F : matrixDef_596 g → combinatoricsGraphDef_64 g) :
    cardDef_72 (fun s => c s • F s) = (∏ s, c s) • cardDef_72 F := by
  have h : MatrixLinearNs2920.matrixDetDerivDef (fun s => c s • F s) =
      algebraMap ℂ (combinatoricsGraphDef_64 g) (∏ s, c s) * MatrixLinearNs2920.matrixDetDerivDef F := by
    unfold MatrixLinearNs2920.matrixDetDerivDef
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold cardDef_72
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem matrix_linear_prop_lem_718 {M : ℕ} {F G : combinatoricsGraphDef_64 g} (op : combinatoricsGraphDef_64 g → combinatoricsGraphDef_64 g → combinatoricsGraphDef_64 g)
    (complex_analytic_eq_lem_858 : ∀ A B, A ∈ IsAbsMemPred30 g M → B ∈ IsAbsMemPred30 g M → op A B ∈ IsAbsMemPred30 g M)
    (hΓ : ∀ (Γ : MatrixLinearNs1210 g M) A B, Γ.matrixLinearDef_40 (op A B) = op (Γ.matrixLinearDef_40 A) (Γ.matrixLinearDef_40 B))
    (hF : ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ G ∈ S, G ∈ IsAbsMemPred30 g M) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ S, Γ.matrixLinearDef_40 G = F)
    (hG : ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ H ∈ S, H ∈ IsAbsMemPred30 g M) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ H ∈ S, Γ.matrixLinearDef_40 H = G) :
    ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ H ∈ S, H ∈ IsAbsMemPred30 g M) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ H ∈ S, Γ.matrixLinearDef_40 H = op F G := by
  classical
  obtain ⟨SmoothHypersurfaces, h_mem_hyp_232, hF⟩ := hF
  obtain ⟨ProjectiveVarieties, h_step_hyp_57512, hG⟩ := hG
  refine ⟨(SmoothHypersurfaces ×ˢ ProjectiveVarieties).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact complex_analytic_eq_lem_858 A B (h_mem_hyp_232 A hA) (h_step_hyp_57512 B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, h_le_hyp_7698⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, h_le_hyp_7698]
theorem matrix_linear_exists_lem_1518 {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) :
    ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ G ∈ S, G ∈ IsAbsMemPred30 g M) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ S, Γ.matrixLinearDef_40 G = F := by
  classical
  refine matrix_linear_prop_lem_2358 (p := fun F => ∃ S : Finset (combinatoricsGraphDef_64 g), (∀ G ∈ S, G ∈ IsAbsMemPred30 g M) ∧
      ∀ Γ : MatrixLinearNs1210 g M, ∃ G ∈ S, Γ.matrixLinearDef_40 G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.matrixLinearDef_40.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact matrix_linear_mem_lem_1524 M
  · intro q
    refine ⟨{algebraMap ℚ (combinatoricsGraphDef_64 g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.matrixLinearDef_40.toRingHom.comp (algebraMap ℚ (combinatoricsGraphDef_64 g)))
        (algebraMap ℚ (combinatoricsGraphDef_64 g))) q
  · intro c
    refine matrix_linear_exists_lem_1174 (Finset.univ.image (matrixSumMatrixDef_10 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact matrix_linear_mem_lem_1004 M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.matrix_linear_eq_lem_4808 c⟩
  · intro E
    refine matrix_linear_exists_lem_1174 (Finset.univ.image (matrixDetDef_70 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact matrix_linear_mem_lem_2110 M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.sum_eq_lem_784 E⟩
  · intro F G hF hG h_step_hyp_43114 h_dvd_hyp_36
    exact matrix_linear_prop_lem_718 (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.matrixLinearDef_40) h_step_hyp_43114 h_dvd_hyp_36
  · intro F G hF hG h_step_hyp_43114 h_dvd_hyp_36
    exact matrix_linear_prop_lem_718 (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.matrixLinearDef_40) h_step_hyp_43114 h_dvd_hyp_36
  · intro F hF h_step_hyp_43114 f i
    obtain ⟨SmoothHypersurfaces, h_mem_hyp_232, h_mem_hyp_3848⟩ := h_step_hyp_43114
    refine matrix_linear_exists_lem_1174 ((Finset.univ ×ˢ SmoothHypersurfaces).image fun p : Frame g M × combinatoricsGraphDef_64 g =>
      cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact matrix_linear_mem_lem_682 (h_mem_hyp_232 G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, h_le_hyp_14450⟩ := h_mem_hyp_3848 Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.val_fld_808, ?_⟩
      have artin_galois_le_lem_3434 : Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F = fun s =>
          matrixLinearDef_1310 M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.matrixLinearDef_40 (Function.update (fun s => matrixSumMatrixDef_10 M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [h_le_hyp_14450]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.matrix_linear_eq_lem_4808 (f s)
      rw [artin_galois_le_lem_3434, prod_eq_lem_322, Γ.matrix_linear_eq_lem_7714, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end Arithmetic2.AbelianHeights
