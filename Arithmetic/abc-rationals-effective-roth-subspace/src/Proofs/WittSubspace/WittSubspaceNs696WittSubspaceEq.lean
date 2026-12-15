import Proofs.WittSubspace.CoreArithmeticProdNsWittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs696FinPlaceLe
import Proofs.WittSubspace.CoreArithmeticProdNsIdealNormIdealPart2
import Proofs.CoreArithmetic.WittSubspaceNs696Kappa32
section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix CoreArithmeticProdNs

theorem witt_subspace_eq_lem_824 {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃) : IsInfPlaceFinPlaceFinrankLePred (kappa35
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF a b x lam artin_galois_exists_of_submodule_matrix_lem k hk schemes_curves_mem_lem_272 val_fld_2332
  by_contra coeff_ne_zero_of_val_lem
  set ω := finrankSubmoduleMatrixDef (wittSubspaceDef_278 x k hk.le) with h_step_hyp_9616
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_step_hyp_53260
  set I₀ := matrixLinearDef_1152 n k hk.le with hI₀
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨val_fld_4140, hmono⟩ := log_height_eq_lem_8.2.2.2.2.2.2.2 K n R L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF a b x lam artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_53560 : 0 ≤ Real.log |(discr K : ℝ)| := (log_height_eq_lem_8.2.2.2.2.2.2.1 K n R L T).1
  have h_step_hyp_19872 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (artin_galois_exists_of_submodule_matrix_lem.2 j).1.1 i
  have h_step_hyp_20352 : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have h_card_hyp_122 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have h_det_ne_zero_hyp_52 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp artin_galois_exists_of_submodule_matrix_lem.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have h_step_hyp_37126 : matrixMatrixDef_300 k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← matrix_linear_eq_lem_11620 hk.le, ← (combinatorics_graph_eq_lem_1382 K n k X X).2.2, h_step_hyp_9616]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have h_step_hyp_2520 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (matrix_linear_eq_zero_of_matrix_det_lem_6 h_det_ne_zero_hyp_52 (h_step_hyp_37126.trans h)) I₀
    simp at h2
  have h_mem_hyp_826 : ω ∈ submoduleDef_86 L ω := witt_subspace_eq_zero_lem_56.mpr fun J matrix_eq_zero_lem_168 => matrix_eq_zero_lem_168
  obtain ⟨ω₁, h_step_hyp_18818, hω₁⟩ : ∃ ω₁ ∈ submoduleDef_86 L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact coeff_ne_zero_of_val_lem (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h_mem_hyp_826)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h_step_hyp_2520
  let φ : ({g : Fin k → Fin R // submoduleDef_114 L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => submoduleDef_114 L g.1) (fun _ => Pi.single c₀ 1)
  have h_mem_hyp_2074 : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have h_mem_hyp_1668 : ω₂ ∈ submoduleDef_86 L ω := Submodule.sub_mem _ h_step_hyp_18818 (Submodule.smul_mem _ _ h_mem_hyp_826)
    have h_step_hyp_42924 : ω c₀ ≠ 0 := hc₀
    have h_step_hyp_36092 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h_step_hyp_42924, sub_self]
    have h_ne_zero_hyp_1814 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have h_step_hyp_7524 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact witt_subspace_eq_zero_lem_56.mp h_mem_hyp_1668 g hg
        · simp [φ, single_dotProduct, h_step_hyp_36092]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply h_ne_zero_hyp_1814
    funext l
    have := h_step_hyp_7524 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have h_step_hyp_60884 : ∀ (g : Fin k → Fin R) l, submoduleDef_114 L g l ∈ S := fun g l =>
    det_mem_of_matrix_lem_12 S _ fun a b => (h_card_hyp_122 _).mpr (h_step_hyp_20352 _ _)
  have h_step_hyp_32750 : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact h_step_hyp_60884 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have h_step_hyp_56228 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (submoduleDef_114 L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := det_prod_le_of_matrix_sum_lem (sum_le_lem_492 w.1) (Matrix.of fun a b => L (g b) (matrixDef_912 n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (CoreArithmeticProdNs.artin_galois_le_of_inf_place_lem_2 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact h_step_hyp_56228 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, h_step_hyp_47584, hyS, hyv⟩ := matrix_linear_ne_zero_of_submodule_lem_4 (Nat.choose_pos hk.le) φ h_mem_hyp_2074
  have h_submodule_mem_hyp_62 : ∀ g : Fin k → Fin R, submoduleDef_114 L g ⬝ᵥ ω = 0 → submoduleDef_114 L g ⬝ᵥ y = 0 :=
    fun g hg => h_step_hyp_47584 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using h_step_hyp_47584 (Sum.inr ())
  have h_step_hyp_7018 : ∀ l, IsIntegral ℤ (y l) := fun l => (h_card_hyp_122 _).mp (hyS S h_step_hyp_32750 l)
  set AbelianHeightsNs314 : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with h_step_hyp_16512
  have h_le_hyp_982 : 0 ≤ AbelianHeightsNs314 := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ AbelianHeightsNs314 := fun w l =>
    hyv w.1 _ (sum_le_lem_492 w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := matrixMatrixDef_300 k (adjugate X) *ᵥ y with h_step_hyp_59250
  obtain ⟨I, h_step_hyp_33386, h_step_hyp_30384⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have h_exp_hyp_160 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have h_step_hyp_11366 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : matrixMatrixDef_300 k X *ᵥ δ = X.det ^ k • y := by
        have h_step_hyp_31332 := matrix_det_eq_lem_262 k X
        calc matrixMatrixDef_300 k X *ᵥ δ = (matrixMatrixDef_300 k X * matrixMatrixDef_300 k (adjugate X)) *ᵥ y := by
              rw [h_step_hyp_59250, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [h_step_hyp_31332, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = matrixMatrixDef_300 k X *ᵥ δ := h1.symm
        _ = matrixMatrixDef_300 k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ h_exp_hyp_160
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, h_step_hyp_37126]
    have h2 := congrFun h_step_hyp_11366 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at h_step_hyp_11366
    exact hy0 ((smul_eq_zero.mp h_step_hyp_11366).resolve_left (pow_ne_zero _ h_det_ne_zero_hyp_52))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem_of_matrix_lem_12 S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (h_card_hyp_122 _).mpr (h_step_hyp_19872 c r)
  have h_step_hyp_53598 : IsIntegral ℤ (δ I) := by
    rw [← h_card_hyp_122, h_step_hyp_59250]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (det_mem_of_matrix_lem_12 S _ fun a b => hadj _ _) (hyS S h_step_hyp_32750 J)
  have h_step_hyp_49108 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (h_card_hyp_122 _).mp (det_mem_of_matrix_lem_12 S _ fun a b => (h_card_hyp_122 _).mpr (h_step_hyp_19872 _ _))
  have h_eq_hyp_626 : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_eq_hyp_2504 w i) j)).mp (hF.1 w))).ne_zero
  have h_step_hyp_52292 : ∀ v ∈ T, (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j)).mp (hF.2 v core_arithmetic_eq_lem_15176))).ne_zero
  have h_eq_zero_hyp_4 : ∀ v : FinitePlace K, 0 < finPlaceIdealNormIdealDef v := fun v => by
    unfold finPlaceIdealNormIdealDef
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have h_eq_hyp_838 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (h_eq_hyp_2504 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_eq_hyp_2504 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(artin_galois_exists_of_submodule_matrix_lem.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_eq_hyp_2504 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h_step_hyp_25874 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j) *ᵥ x j) i) ≤ finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ)) * 1 := by
    intro v core_arithmetic_eq_lem_15176 i j
    rw [mul_one]
    exact (artin_galois_exists_of_submodule_matrix_lem.2 j).1.2 v core_arithmetic_eq_lem_15176 i
  have hinf := fun w : InfinitePlace K => witt_subspace_prop_of_matrix_det_lem_2 (sum_le_lem_492 w.1)
    (fun m => Nat.cast_nonneg m) L (h_eq_hyp_2504 w) (h_eq_hyp_626 w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) val_fld_4140 (h_eq_hyp_838 w) (Real.exp_pos h₁).le
    (fun r l => (CoreArithmeticProdNs.artin_galois_le_of_inf_place_lem_2 w _).trans (hL r l).2) hk.le h_step_hyp_2520 y h_submodule_mem_hyp_62 I
  choose h_fin_place_finite_hyp h_step_hyp_52086 h_lt_hyp_1398 using hinf
  have hfin := fun (v : FinitePlace K) (core_arithmetic_eq_lem_15176 : v ∈ T) => witt_subspace_prop_of_matrix_det_lem_2
    (matrix_linear_eq_lem_3914 v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (IsArtinGaloisExistsPred252 v) (h_step_hyp_52292 v core_arithmetic_eq_lem_15176) x
    (fun i => finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (h_eq_zero_hyp_4 v) _)
    (fun _ => one_pos) (h_step_hyp_25874 v core_arithmetic_eq_lem_15176) zero_le_one (fun r l => fin_place_ideal_le_lem v (h_step_hyp_20352 r l))
    hk.le h_step_hyp_2520 y h_submodule_mem_hyp_62 I
  choose! IsAbsExistsPred380 h_step_hyp_8526 h_lt_hyp_794 using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => val_fld_4140 j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (matrixDef_912 n k I b))⁻¹ with hρ
  have h_lt_hyp_894 : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (val_fld_4140 _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (val_fld_4140 _).le))
  have h_le_hyp_1950 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set CoreArithmeticNs1612 : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with h_le_hyp_8244
  have h_le_hyp_12774 : 0 < CoreArithmeticNs1612 := by rw [h_le_hyp_8244]; positivity
  have h_lt_hyp_280 : 0 < AbelianHeightsNs314 := by rw [h_step_hyp_16512]; positivity
  have h_mem_hyp_2872 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det ^ k * w (δ I) *
        w (submoduleDef_114 L (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) ⬝ᵥ ω) ≤
      CoreArithmeticNs1612 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * AbelianHeightsNs314 * ρ := fun w =>
    (h_lt_hyp_1398 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) h_le_hyp_982) (mul_nonneg h_le_hyp_12774.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) h_lt_hyp_894)
  have h_eq_hyp_7032 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det ^ k * v (δ I) *
        v (submoduleDef_114 L (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) ⬝ᵥ ω) ≤
      (∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) ^ k := by
    intro v core_arithmetic_eq_lem_15176
    have h_le_hyp_11368 : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => fin_place_ideal_le_lem v (h_step_hyp_7018 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (h_eq_zero_hyp_4 v) _).le) _
    refine (h_lt_hyp_794 v core_arithmetic_eq_lem_15176).trans ?_
    calc _ = (∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left h_le_hyp_11368 hP0
      _ = _ := mul_one _
  have h_eq_hyp_1326 := prod_mem_of_inf_place_fin_place_lem (k := k) T
    (fun w => w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det) (fun w => w (δ I))
    (fun w => w (submoduleDef_114 L (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) ⬝ᵥ ω))
    (fun w => CoreArithmeticNs1612 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * AbelianHeightsNs314 * ρ)
    (fun v => v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det) (fun v => v (δ I))
    (fun v => v (submoduleDef_114 L (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    h_mem_hyp_2872 h_eq_hyp_7032
  have hU : (∏ w : InfinitePlace K,
        (CoreArithmeticNs1612 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * AbelianHeightsNs314 * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, finPlaceIdealNormIdealDef v ^ (-(a v i : ℤ))) ^ k =
      CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (CoreArithmeticNs1612 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * AbelianHeightsNs314 * ρ) ^ w.mult =
        (CoreArithmeticNs1612 * AbelianHeightsNs314 * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (CoreArithmeticNs1612 * AbelianHeightsNs314 * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, exp_prod_mem_of_inf_place_fin_place_lem]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF a b x lam artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_26600 : (∏ j, lam j) ^ d * Real.exp (infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * finPlaceDiscrLogDef K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := prod_le_of_inf_place_fin_place_lem_4 h_step_hyp_30384 h_step_hyp_53598 (house_nonneg (δ I))
      (fun w => CoreArithmeticProdNs.artin_galois_le_of_inf_place_lem_2 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set MatrixLinearNs1998 : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with h_eq_hyp_7304
  have h_le_hyp_11476 : 1 ≤ MatrixLinearNs1998 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have h_step_hyp_6956 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => h_eq_hyp_2504 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_eq_hyp_2504 w = γ),
          w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = γ), v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det) *
        MatrixLinearNs1998 ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have h_prod_ne_zero_hyp : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => h_eq_hyp_2504 w = γ),
          w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = γ), v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases coeff_ne_zero_of_val_lem : (Finset.univ.filter fun w => h_eq_hyp_2504 w = γ).Nonempty ∨
        (T.filter fun v => IsArtinGaloisExistsPred252 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases coeff_ne_zero_of_val_lem with ⟨w, hw⟩ | ⟨v, core_arithmetic_eq_lem_15176⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_eq_hyp_626 w
        · rw [Finset.mem_filter] at core_arithmetic_eq_lem_15176
          rw [← core_arithmetic_eq_lem_15176.2]
          exact h_step_hyp_52292 v core_arithmetic_eq_lem_15176.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (h_card_hyp_122 _).mp (det_mem_of_matrix_lem_12 S _ fun i j => (h_card_hyp_122 _).mpr (h_step_hyp_20352 _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ MatrixLinearNs1998 := fun w =>
        (det_prod_le_of_matrix_sum_lem (sum_le_lem_492 w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (CoreArithmeticProdNs.artin_galois_le_of_inf_place_lem_2 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [h_eq_hyp_7304]))
      have h1 := prod_le_of_inf_place_fin_place_lem_4 hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => h_eq_hyp_2504 w = γ) (T.filter fun v => IsArtinGaloisExistsPred252 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => h_eq_hyp_2504 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => h_eq_hyp_2504 w = γ),
            w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => IsArtinGaloisExistsPred252 v = γ), v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det :=
        Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [(Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((finrank_prod_le_of_inf_place_lem h_le_hyp_11476 _).trans_eq (by rw [hd])) h_prod_ne_zero_hyp)
    · rw [not_or] at coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem.1, Finset.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ h_le_hyp_11476
  have h_eq_hyp_2096 := witt_subspace_prop_of_inf_place_fin_place_lem_6 h_eq_hyp_2504 T IsArtinGaloisExistsPred252 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det) h_step_hyp_6956 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at h_eq_hyp_2096
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have h_le_hyp_8714 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨h_sum_mem_hyp_86, finrank_card_exists_lem_2⟩ := log_height_eq_lem_8.2.2.1 K _ ω h_step_hyp_2520
  have h_mem_hyp_4368 : (d : ℝ) ≠ 0 := core_arithmetic_exists_lem_828.ne'
  have h_log_hyp_378 : Real.log (relativeLogHeight ω) = (d : ℝ) * affineHeight ω := by
    rw [affineHeight, hd]
    field_simp
  have h_prime_hyp_2 : 1 ≤ relativeLogHeight ω := by
    have h0 : 0 ≤ Real.log (relativeLogHeight ω) := by rw [h_log_hyp_378]; exact mul_nonneg core_arithmetic_exists_lem_828.le finrank_card_exists_lem_2
    exact (Real.log_nonneg_iff h_sum_mem_hyp_86).mp h0
  have h_step_hyp_29450 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) = γ),
          infiniteNorm w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) = γ), finiteNorm v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) = γ),
          w (submoduleDef_114 L (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) = γ),
          v (submoduleDef_114 L (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) ⬝ᵥ ω)) * (c₂ ^ d * relativeLogHeight ω) := by
    intro γ
    by_cases coeff_ne_zero_of_val_lem : (Finset.univ.filter fun w => (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) = γ).Nonempty
    · have h_step_hyp_11960 : submoduleDef_114 L γ ⬝ᵥ ω ≠ 0 := by
        rcases coeff_ne_zero_of_val_lem with ⟨w, hw⟩ | ⟨v, core_arithmetic_eq_lem_15176⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_step_hyp_52086 w
        · rw [Finset.mem_filter] at core_arithmetic_eq_lem_15176
          rw [← core_arithmetic_eq_lem_15176.2]
          exact h_step_hyp_8526 v core_arithmetic_eq_lem_15176.1
      have h_step_hyp_59014 : ∀ w : InfinitePlace K, w (submoduleDef_114 L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm w ω := by
        intro w
        have h := sum_le_lem_492 w.1 (Fin (n.choose k)) (fun l => submoduleDef_114 L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm w ω)
          (mul_nonneg (by positivity) (CoreArithmeticProdNs.fin_place_le_of_inf_place_lem w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (h_step_hyp_56228 w γ l) (fin_place_le_of_inf_place_lem_2 w ω l) (apply_nonneg _ _) (by positivity))
        calc w (submoduleDef_114 L γ ⬝ᵥ ω) = w.1 (∑ l, submoduleDef_114 L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm w ω := by rw [Fintype.card_fin, hc₂]; ring
      have h_step_hyp_60482 : ∀ v : FinitePlace K, v (submoduleDef_114 L γ ⬝ᵥ ω) ≤ finiteNorm v ω := by
        intro v
        have h := matrix_linear_eq_lem_3914 v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => submoduleDef_114 L γ l * ω l) (finiteNorm v ω) (CoreArithmeticProdNs.inf_place_le_of_fin_place_lem_6 v ω) (fun l => by
            rw [map_mul]
            calc v.1 (submoduleDef_114 L γ l) * v.1 (ω l) ≤ 1 * finiteNorm v ω :=
                  mul_le_mul (fin_place_ideal_le_lem v ((h_card_hyp_122 _).mp (h_step_hyp_60884 γ l))) (fin_place_ne_zero_lem_8 v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finiteNorm v ω := one_mul _)
        calc v (submoduleDef_114 L γ ⬝ᵥ ω) = v.1 (∑ l, submoduleDef_114 L γ l * ω l) := rfl
          _ ≤ 1 * finiteNorm v ω := h
          _ = finiteNorm v ω := one_mul _
      have h1 := prod_le_of_inf_place_fin_place_lem_2 h_step_hyp_2520 h_step_hyp_11960 (by linarith) h_step_hyp_59014 h_step_hyp_60482
        (Finset.univ.filter fun w => (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) = γ)
        (T.filter fun v => (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) = γ),
            w (submoduleDef_114 L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) = γ),
            w (submoduleDef_114 L (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) = γ),
            v (submoduleDef_114 L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) = γ),
            v (submoduleDef_114 L (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [(Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((finrank_prod_le_of_inf_place_lem h_le_hyp_8714 _).trans_eq (by rw [hd])) h_sum_mem_hyp_86.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem.1, Finset.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_8714) h_prime_hyp_2
  have h_eq_hyp_6506 := witt_subspace_prop_of_inf_place_fin_place_lem_6 (fun w => fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) T
    (fun v => fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) (fun w => infiniteNorm w ω)
    (fun w => w (submoduleDef_114 L (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) ⬝ᵥ ω)) (fun v => finiteNorm v ω)
    (fun v => v (submoduleDef_114 L (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) ⬝ᵥ ω)) h_step_hyp_29450
    (fun w => CoreArithmeticProdNs.fin_place_le_of_inf_place_lem w ω) (fun v => CoreArithmeticProdNs.inf_place_le_of_fin_place_lem_6 v ω)
  have h_eq_hyp_3578 := prod_le_of_fin_place_lem h_step_hyp_2520 h_step_hyp_49108 T
  have h_le_hyp_7016 : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (val_fld_4140 _) (val_fld_4140 _)
  have h_step_hyp_45916 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have h_mem_hyp_3946 : 0 < ∏ b, lam (matrixDef_912 n k I b) := Finset.prod_pos fun b _ => val_fld_4140 _
    have hl := val_fld_4140 ⟨k - 1, by omega⟩
    have h := prod_le_of_mono_lem_2 val_fld_4140 hmono hk schemes_curves_mem_lem_272 h_step_hyp_33386
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (matrixDef_912 n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos h_mem_hyp_3946 hl)).mpr h
  have h_le_hyp_6660 : 0 ≤ (∏ w : InfinitePlace K,
        w (submoduleDef_114 L (fun a => h_eq_hyp_2504 w (matrixDef_912 n k (h_fin_place_finite_hyp w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (submoduleDef_114 L (fun a => IsArtinGaloisExistsPred252 v (matrixDef_912 n k (IsAbsExistsPred380 v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (h_eq_hyp_2504 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (IsArtinGaloisExistsPred252 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have h_step_hyp_7808 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b) := by positivity
  have diff_on_diff_exists_lem_8 := witt_subspace_prop_lem_114 h_sum_mem_hyp_86 h_le_hyp_7016 h_le_hyp_12774 h_lt_hyp_280 h_lt_hyp_894 h_step_hyp_7808 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < MatrixLinearNs1998) h_le_hyp_6660 hD0 h_eq_hyp_3578 h_eq_hyp_6506 hΔ h_eq_hyp_2096
    (h_eq_hyp_1326.trans_eq hU) h_step_hyp_26600 h_step_hyp_45916
  rw [Real.log_exp] at diff_on_diff_exists_lem_8
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at diff_on_diff_exists_lem_8
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (h_eq_hyp_2504 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := log_exp_le_lem_40 hk.le hR1 hh₁
  rw [← h_le_hyp_8244, ← h_step_hyp_16512, ← hc₂, ← h_eq_hyp_7304] at hconst
  have hs : 1 + h₁ ≤ finPlaceDiscrLogDef K h₁ := by unfold finPlaceDiscrLogDef; linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have PolynomialRingsNs244 := mul_le_mul_of_nonneg_left hconst core_arithmetic_exists_lem_828.le
  have BinaryPolynomial := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h_ne_zero_hyp_604) core_arithmetic_exists_lem_828.le
  have h_mem_hyp_4110 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have MatrixLinearNs1854 := mul_le_mul_of_nonneg_right h_mem_hyp_4110 (mul_nonneg core_arithmetic_exists_lem_828.le finrank_card_exists_lem_2)
  have h_le_hyp_3444 : 0 ≤ (C₃ n R d : ℝ) * finPlaceDiscrLogDef K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold finPlaceDiscrLogDef; linarith)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have abs_exists_lem_270 : (k : ℝ) ≤ d * n := by
    have matrix_linear_eq_lem_14132 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := matrix_linear_eq_lem_14132
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_3242 (Nat.cast_nonneg n)
  have CoreArithmeticNs1156 := mul_le_mul_of_nonneg_right abs_exists_lem_270 h_le_hyp_3444
  have h_step_hyp_27264 := val_fld_2332
  push_cast [kappa35] at h_step_hyp_27264
  have PolynomialRingsNs612 := mul_lt_mul_of_pos_left h_step_hyp_27264 core_arithmetic_exists_lem_828
  have ArtinGaloisNs2836 := mul_nonneg core_arithmetic_exists_lem_828.le finrank_card_exists_lem_2
  rw [h_log_hyp_378] at diff_on_diff_exists_lem_8
  linarith [diff_on_diff_exists_lem_8, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156, PolynomialRingsNs612, ArtinGaloisNs2836]

end ExplicitBounds.WittSubspaceNs696
