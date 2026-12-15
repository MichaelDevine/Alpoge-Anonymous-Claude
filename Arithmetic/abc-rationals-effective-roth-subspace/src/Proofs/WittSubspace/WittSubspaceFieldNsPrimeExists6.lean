import Proofs.MatrixLinear.WittSubspaceFieldNsMatrixLinearLe

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2 MatrixLinearDegreesNs

private theorem prime_exists_lem_6 (h_step_hyp_36448 : IsWittMatrixPrimeExistsPred4) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (MatrixLinearNs730 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : CoreArithmeticNs16 K fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ submoduleAbsDef_16 p _ K 1 γ ∧ γ ≤
        coreArithmeticDef_1994 N q d t ∧ ∀ f i,
      ev K _ (wittMatrixDef_12 p K (coreArithmeticDef_1244 N q t) N (MatrixLinearNs730 f)) P₀ ∈ IsSubmoduleAbsLePred4 p _ K (wittSubspaceDef_564 {i})
          ((kappa9 N q t + 1) * coreArithmeticDef_2268 N q d t) := by
  have val_fld_2864 : (0 : ℝ) ≤ coreArithmeticDef_2268 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ coreArithmeticDef_1244 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ prod_eq_lem_196 N q t := Nat.cast_nonneg _
  have h_le_hyp_11558 : (4 * coreArithmeticDef_1244 N q t + 4) * (coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1) ≤ coreArithmeticDef_2268 N q d t := by
    unfold coreArithmeticDef_2268; omega
  have hTm : ((4 * coreArithmeticDef_1244 N q t + 4) * (coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1) : ℝ) ≤ coreArithmeticDef_2268 N q d t := by
    exact_mod_cast h_le_hyp_11558
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ coreArithmeticDef_2898 N t := by unfold coreArithmeticDef_2898; nlinarith
  have hm : coreArithmeticDef_1244 N q t + 1 = coreArithmeticDef_2898 N t ^ 2 * (2 * kappa6 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold kappa6; omega))
  have h_step_hyp_62182 : (16 : ℝ) ≤ coreArithmeticDef_2898 N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / coreArithmeticDef_2898 N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (coreArithmeticDef_1244 N q t + 1) * (1 - 1 / coreArithmeticDef_2898 N t) * θ =
      (kappa9 N q t + 1) * coreArithmeticDef_2268 N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have h_step_hyp_53582 : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ prod_eq_lem_196 N q t := by
      have : 48 * N ≤ prod_eq_lem_196 N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ prod_eq_lem_196 N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (coreArithmeticDef_1244 N q t + 1 : ℝ) * (1 - 1 / coreArithmeticDef_2898 N t) by positivity)
    calc _ ≤ (coreArithmeticDef_1244 N q t + 1 : ℝ) * 1 * ((4 * coreArithmeticDef_1244 N q t + 4) * (prod_eq_lem_196 N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg h_ne_zero_hyp_608 val_fld_2864, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := h_step_hyp_36448 p K N q (kappa6 N q) (coreArithmeticDef_2898 N t) (coreArithmeticDef_1244 N q t) θ MatrixLinearNs730
      (by omega) hb hX hm h_step_hyp_53582
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ kappa8 N q := by unfold kappa8 kappa7; omega
  have key : (kappa9 N q t + 1) * (coreArithmeticDef_2898 N t + 2) + (kappa9 N q t + kappa8 N q) ≤
      (kappa9 N q t + kappa8 N q) * coreArithmeticDef_2898 N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [kappa9, coreArithmeticDef_2898, mul_assoc 64, mul_right_comm _ (kappa8 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (kappa8 N q) y2, hs]
  have artin_galois_eq_lem_4406 : ((kappa9 N q t : ℝ) + 1) * (1 + 2 / coreArithmeticDef_2898 N t) ≤
      (1 - 1 / coreArithmeticDef_2898 N t) * (kappa9 N q t + kappa8 N q) := by
    have : ((kappa9 N q t : ℝ) + 1) * (coreArithmeticDef_2898 N t + 2) + (kappa9 N q t + kappa8 N q) ≤
        (kappa9 N q t + kappa8 N q) * coreArithmeticDef_2898 N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < coreArithmeticDef_2898 N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / coreArithmeticDef_2898 N t) * ((coreArithmeticDef_1244 N q t + 1) * (1 - 1 / coreArithmeticDef_2898 N t) * θ) := by ring
    _ = N * coreArithmeticDef_2268 N q d t * ((kappa9 N q t + 1) * (1 + 2 / coreArithmeticDef_2898 N t)) := by rw [hθ]; ring
    _ ≤ N * coreArithmeticDef_2268 N q d t * ((1 - 1 / coreArithmeticDef_2898 N t) * (kappa9 N q t + kappa8 N q)) :=
        mul_le_mul_of_nonneg_left artin_galois_eq_lem_4406 (by positivity)
    _ = _ := by simp only [coreArithmeticDef_1994]; push_cast; ring

theorem witt_subspace_eq_lem_2632 : IsArtinGaloisEqPred2090 := by
  intro h_step_hyp_36448 artin_galois_eq_lem_7100 h_finite_hyp_38 h_step_hyp_33876 h_discr_finrank_eq_hyp_2 h_step_hyp_17684 hDiv
  intro N q d t u hN hd p _ hp R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ h_step_hyp_38906 hj hM h_step_hyp_8892 diff_det_eq_of_matrix_lem_6 c h' hc hh'
  classical
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, h_le_hyp_11736, norm_sum_eq_lem_28, h_step_hyp_43172⟩ := matrix_linear_le_lem_2228 (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have val_fld_2864 : (0 : ℝ) ≤ coreArithmeticDef_2268 N q d t := Nat.cast_nonneg _
  have h_le_hyp_11558 : (4 * coreArithmeticDef_1244 N q t + 4) * (coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1) ≤ coreArithmeticDef_2268 N q d t := by
    unfold coreArithmeticDef_2268; omega
  have val_fld_1524 : (4 * coreArithmeticDef_1244 N q t + 4 : ℝ) ≤ coreArithmeticDef_2268 N q d t := by
    have h1 : 4 * coreArithmeticDef_1244 N q t + 4 ≤ (4 * coreArithmeticDef_1244 N q t + 4) * ((coreArithmeticDef_1244 N q t + 1) * (prod_eq_lem_196 N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans h_le_hyp_11558
  choose P0 γ h_ne_zero_hyp_2072 h_step_hyp_35626 hds h_step_hyp_61438 using fun i : Fin d =>
    prime_exists_lem_6 h_step_hyp_36448 d t hN p (MatrixLinearNs370.AlgClosureLoc6 p) (wittMatrixWittDef_2 p N q d σ B i)
  have h_le_hyp_14380 : ∀ I : CombinatoricsGraphNs4 fun _ : Fin N => coreArithmeticDef_1244 N q t + 1, 0 ≤ deg_ne_lem p 1 I :=
    fun I => witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : CombinatoricsGraphNs4 fun _ : Fin N => coreArithmeticDef_1244 N q t + 1), deg_ne_lem p 1 I ≤
      4 * (coreArithmeticDef_1244 N q t : ℝ) + 3 → ∀ j,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
          (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N (wittMatrixWittDef_2 p N q d σ B i f))
          (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) ∈ IsSubmoduleAbsLePred4 p (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (wittSubspaceDef_564 {j})
        (kappa9 N q t * coreArithmeticDef_2268 N q d t + 1) := by
    intro i f I hI j
    exact matrix_linear_mem_lem_890 (h_finite_hyp_38 p (MatrixLinearNs370.AlgClosureLoc6 p) N _ _ (P0 i) _ _ (det_coeff_ne_zero_of_witt_matrix_lem_2 σ B i f (diff_det_eq_of_matrix_lem_6 i f))
        (h_step_hyp_61438 i f) I hI j) (by linarith)
  have h_step_hyp_19802 : ∀ i (I : CombinatoricsGraphNs4 fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
      (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      deg_ne_lem p 1 I ≤ 4 * (coreArithmeticDef_1244 N q t : ℝ) + 3 →
      (∃ R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1,
          R' ∈ IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t) ∧
        R' ∈ IsSubmoduleAbsLePred p _ _ (fun x => absSumDef_10 N q d t c h' x.1) (IsAbsLePred74 N q d t u h' 0 / d) ∧
        wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) - R' ∈ submoduleAbsDef_20 p
            (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t)) ∧
      wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) ∈
        (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.val_exists_lem, i)) ^ coreArithmeticDef_2268 N q d t} ⊔
            submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t) ∧
      wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a (D p (MatrixLinearNs370.AlgClosureLoc6 p) I (P0 i)) ∈
        IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
                (coreArithmeticDef_2268 N q d t + (coreArithmeticDef_1994 N q d t : ℝ)) := by
    intro i I a hI
    have h_zmod_eq_hyp_14 := witt_subspace_mem_lem_86 I (h_step_hyp_35626 i)
    have hγ' : γ i - deg_ne_lem p 1 I ≤ coreArithmeticDef_1994 N q d t := by linarith [hds i, h_le_hyp_14380 I]
    exact ⟨h_step_hyp_17684 N q d t u hN hd p hp R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ diff_det_eq_of_matrix_lem_6 c h' hc hh' i a _ _ h_zmod_eq_hyp_14 hγ'
        (fun f j => matrix_linear_mem_lem_890 (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv artin_galois_eq_lem_7100 h_finite_hyp_38 N q d t u hN hd p hp R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ hM diff_det_eq_of_matrix_lem_6 i a _ _ h_zmod_eq_hyp_14 hγ'
        (fun f j => hframe i f I hI j),
      matrix_linear_mem_lem_974 (matrix_linear_mem_of_witt_lem_6 i a h_zmod_eq_hyp_14) (by linarith [h_le_hyp_14380 I])⟩
  choose R' hR1 h_le_hyp_668 h_le_hyp_13582 using fun i I a hI => (h_step_hyp_19802 i I a hI).1
  have h_le_hyp_3308 : (d : ℝ) * artinGaloisDef_1394 N q d t ≤ polynomialRingsDef_92 N q d t u := by exact_mod_cast n1
  have h_le_hyp_6212 : (d : ℝ) * (coreArithmeticDef_2268 N q d t + artinGaloisDef_1394 N q d t) ≤ polynomialRingsDef_92 N q d t u := by exact_mod_cast polynomial_rings_not_lem_24
  have core_arithmetic_exists_lem_630 : ∀ ch : Fin d → (CombinatoricsGraphNs4 (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) ×
      (Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      (∀ i, deg_ne_lem p 1 (ch i).1 ≤ 4 * (coreArithmeticDef_1244 N q t : ℝ) + 3) →
      ∏ i, wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i (ch i).2 (D p (MatrixLinearNs370.AlgClosureLoc6 p) (ch i).1 (P0 i)) ∈
        (submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p)
              (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p
          (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
              (d * (coreArithmeticDef_2268 N q d t + (coreArithmeticDef_1994 N q d t : ℝ) + artinGaloisDef_1394 N q d t)) := by
    intro ch hch
    exact matrix_linear_prop_of_witt_matrix_lem_2 hd σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c h' (Nat.cast_nonneg _) h_le_hyp_3308 h_le_hyp_6212 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => h_le_hyp_668 _ _ _ _)
      (fun i => h_le_hyp_13582 _ _ _ _) (fun i => (h_step_hyp_19802 i _ _ (hch i)).2.1)
          (fun i => (h_step_hyp_19802 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((MatrixLinearNs966.y x.1 x.2 : MatrixLinearNs966 N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [MatrixLinearNs966.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, h_eq_hyp_322⟩ := matrix_linear_prop_of_mvpoly_poly_lem_298 (p := p)
      (dep := (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) (K := (MatrixLinearNs370.AlgClosureLoc6 p))
          (submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 ⊔ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p)
              (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)))
    (fun ch : CombinatoricsGraphNs4 (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) × (Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) =>
      deg_ne_lem p 1 ch.1 ≤ 4 * (coreArithmeticDef_1244 N q t : ℝ) + 3)
    (fun i => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t)
    (fun i ch => ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
        (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i ch.2)
      (D p (MatrixLinearNs370.AlgClosureLoc6 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ coreArithmeticDef_2502 N q d t})
    (fun i h => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (aeval ![mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₁,
            mvpolyPolyMatrixDef_100 (MatrixLinearNs370.AlgClosureLoc6 p) (fun b j' => ((MatrixLinearNs966.y b j' : MatrixLinearNs966 N q d), i)) j₂] h))
    (δ₀ := d * (coreArithmeticDef_2268 N q d t + (coreArithmeticDef_1994 N q d t : ℝ) + artinGaloisDef_1394 N q d t))
        (b := wittSubspaceDef_252 N (coreArithmeticDef_1244 N q t) (coreArithmeticDef_1994 N q d t))
    (fun ch hch => core_arithmetic_exists_lem_630 ch hch)
        ⟨(0, 0), by
            simp only [deg_ne_lem, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i PolynomialRingsNs1822 hNN => by
      obtain ⟨hb, h_step_hyp_23882, h_step_hyp_9938, h_tendsto_hyp_68, h_step_hyp_28420, artin_galois_exists_lem_376⟩ :=
          h_step_hyp_33876 p (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966 N q d × Fin d) N (coreArithmeticDef_1244 N q t)
        (coreArithmeticDef_1994 N q d t) (fun b j => ((MatrixLinearNs966.y b j : MatrixLinearNs966 N q d), i)) hN (hinj i)
        (lt_of_le_of_lt h_le_hyp_11736 hp) (P0 i) (γ i) (h_ne_zero_hyp_2072 i) (h_step_hyp_35626 i) (hds i) PolynomialRingsNs1822
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨h_step_hyp_9938, h_step_hyp_23882, h_tendsto_hyp_68, h_step_hyp_28420⟩, artin_galois_exists_lem_376⟩)
  choose δ h_le_hyp_12518 h_le_hyp_10266 using fun i => (hG i).2
  refine ⟨fun i => mvpolyPolyMvpolyDef_28 (combinatoricsGraphDef_306 : (MatrixLinearNs370.AlgClosureLoc6 p)) (h i), δ,
    fun i => ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_24 _ (hG i).1, matrix_linear_prop_of_mvpoly_poly_lem_208 _ (h_le_hyp_12518 i), h_le_hyp_10266 i⟩, ?_⟩
  have key := matrix_linear_prop_of_witt_mvpoly_lem hN σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c h' h_discr_finrank_eq_hyp_2 h_step_hyp_43172 h δ h_le_hyp_12518 h_le_hyp_10266 h_eq_hyp_322
  refine matrix_linear_mem_of_submodule_lem_132 _ key ?_
  have hn3 : ((d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_1994 N q d t + artinGaloisDef_1394 N q d t) + d * wittSubspaceDef_252 N (coreArithmeticDef_1244 N q t)
      (coreArithmeticDef_1994 N q d t) +
      d * coreArithmeticDef_2502 N q d t : ℕ) : ℝ) ≤ artinGaloisDef_836 N q d t u := by exact_mod_cast convexMeasureDef_106
  have h_le_hyp_8176 : ((d * ((N + 1) * coreArithmeticDef_2502 N q d t) + d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_2502 N q d t) : ℕ) : ℝ) ≤
      artinGaloisDef_836 N q d t u := by
    exact_mod_cast polynomial_rings_le_lem_1608
  push_cast at hn3 h_le_hyp_8176
  exact max_le (by linarith) (by linarith)

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
