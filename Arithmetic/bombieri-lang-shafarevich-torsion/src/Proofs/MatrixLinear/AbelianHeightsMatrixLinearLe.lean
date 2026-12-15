module
public import Proofs.PolynomialRings.AbelianHeightsPrimeStruct106

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

private theorem matrix_linear_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem matrix_linear_le_of_prime_lem_36 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k' :=
      matrix_linear_le_of_prime_lem_10 (by exact_mod_cast hk)
    have h0 : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
      unfold submoduleAbsDef_20
      exact Submodule.map_mono (inf_le_inf_left _ (matrix_linear_le_of_prime_lem_10 (by exact_mod_cast hk)))
    have ih := matrix_linear_le_of_prime_lem_36 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (matrix_linear_le_of_prime_lem_10 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem witt_subspace_mem_lem_518 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
  classical
  have := Fintype.ofFinite ι
  have h := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (dep := fun _ : ι => 2) (K := MatrixLinearNs370.AlgClosureLoc6 p)
    (fun _ => by norm_num) (isHomogeneous_X (MatrixLinearNs370.AlgClosureLoc6 p) u)
  exact supp_iff_lem_50.2 fun a ha => by rw [supp_iff_lem_32.1 h a ha]; norm_num

private theorem mvpoly_poly_prop_lem_348 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (u : ι) :
    ArtinGaloisNs60 K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [artinGaloisDef] using matrix_eq_zero_lem_168

private theorem log_le_of_abs_lem_2 {x : ℤ} {N : ℕ} (h : |x| ≤ N) : artinGaloisDef x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold artinGaloisDef
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem linear_recurrence_prop_lem_166 {ι : Type} [Fintype ι] [DecidableEq ι] {V : WittSubspaceNs72 ι}
    {N N' : ℕ} (h : V.AbelianHeightsNs38 N) (hN : N ≤ N') : V.AbelianHeightsNs38 N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def matrixLinearDef_64 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def matrixLinearDef_600 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (matrixLinearDef_64 T k₁ N) + 1) * (n + 1) + 1

private def matrixLinearDef_290 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (matrixLinearDef_64 T k₁ N) (matrixLinearDef_600 C₀ T k₁ N n) + matrixLinearDef_600 C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (matrixLinearDef_64 T k₁ N) + 2 * N + 2

private def matrixLinearDef_756 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (matrixLinearDef_290 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem computable_prop_lem_20 {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (artinGaloisDef_92 : Computable B) (convexMeasureDef_830 : Computable₂ T) (h_computable_hyp_36 : Computable₂ k₁)
    (h_computable_hyp_66 : Computable₂ p₀) (h_computable_hyp_70 : Computable C₀) (h_computable_hyp : Computable p₁) (h_computable_hyp_40 : Computable₂ k') :
    Computable₂ (matrixLinearDef_756 B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := mvpoly_poly_deriv_exists_lem_52 hN (computable_eq_lem_58 1)
  have hS : Computable fun q : ℕ × ℕ => matrixLinearDef_64 T k₁ q.1 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hN1 (convexMeasureDef_830.comp hN hN1)) (h_computable_hyp_36.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => matrixLinearDef_600 C₀ T k₁ q.1 q.2 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (h_computable_hyp_70.comp hS) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 1))) (computable_eq_lem_58 1)
  have hK : Computable fun q : ℕ × ℕ => matrixLinearDef_290 T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hN (h_computable_hyp_40.comp hS ha)) ha) (h_computable_hyp_66.comp hN hN1))
      (h_computable_hyp.comp hS)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hN)) (computable_eq_lem_58 2)
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (artinGaloisDef_92.comp hK) hN1) (computable_eq_lem_58 1)

theorem matrix_linear_eq_lem_1472 : IsComputableEqPred72 := by
  intro B artinGaloisDef_92 h_step_hyp_10860 h_step_hyp_36676 h_step_hyp_10462
  obtain ⟨T, k₁, p₀, convexMeasureDef_830, h_computable_hyp_36, h_computable_hyp_66, matrix_eq_zero_lem_168⟩ := h_step_hyp_36676
  obtain ⟨C₀, p₁, k', h_computable_hyp_70, h_computable_hyp, h_computable_hyp_40, hT⟩ := h_step_hyp_10462
  refine ⟨matrixLinearDef_756 B T k₁ p₀ C₀ p₁ k',
    computable_prop_lem_20 artinGaloisDef_92 convexMeasureDef_830 h_computable_hyp_36 h_computable_hyp_66 h_computable_hyp_70 h_computable_hyp h_computable_hyp_40, ?_⟩
  intro ι _ _ V N k n hprim hV hk h_le_hyp_13218 J z τ u γ M hJ₀ hτ hz hzu hγ hM h_sum_hyp_274 h_matrix_hyp_10 hP
  set N' := matrixLinearDef_64 T k₁ N with hN'
  set a := matrixLinearDef_600 C₀ T k₁ N n with ha
  set K := matrixLinearDef_290 T k₁ p₀ C₀ p₁ k' N n with hK
  have h_step_hyp_44064 : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have h_step_hyp_44200 : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have h_step_hyp_26958 : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have h_finrank_le_hyp_52 : ((matrixLinearDef_756 B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [matrixLinearDef_756, hK]; push_cast; ring
  rw [h_finrank_le_hyp_52] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have h_card_le_hyp_292 : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have h_le_hyp_3042 : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [h_step_hyp_44200, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have h_le_hyp_8136 : (B K : ℝ) ≤ J := by nlinarith
  have h_le_hyp_2108 : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := h_step_hyp_10860 ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have h_step_hyp_30148 : ∀ i, ArtinGaloisNs60 K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * artinGaloisDef ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (log_le_of_abs_lem_2 ((hV.2.1 i).2 m)) hB0
      _ ≤ J := h_le_hyp_2108
  have h_step_hyp_58670 : artinGaloisDef (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_eq_hyp_4880 : a * γ + C + 1 / (K : ℝ) ≤ a * (artinGaloisDef (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < artinGaloisDef (z u) / J := by rw [lt_div_iff₀ h_lt_hyp_1466]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (artinGaloisDef (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_not_hyp_164, h_eq_hyp_3408, h_step_hyp_34084⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M h_le_hyp_8136 (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) h_step_hyp_30148
    (fun j _ => ⟨fun _ => ⟨mvpoly_poly_prop_lem_348 K (B K) (by omega) h_lt_hyp_1466.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using h_step_hyp_58670⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_eq_hyp_4880⟩)
    hM (h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) h_lt_hyp_1466.le))
  have h_le_hyp_4468 : (k : ℝ) ≤ N := by exact_mod_cast h_le_hyp_13218
  obtain ⟨P, R, h_mem_hyp_1110, h_mem_hyp_4110, h_mem_hyp_528, hPz, hPR⟩ := hP p (by omega) h_not_hyp_164
  have hA : P - IsPolynomialRingsExistsPred102 p _ _ (X u) * R ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (matrix_linear_le_of_prime_lem_10 (by push_cast; linarith) h_mem_hyp_1110) ?_
    exact matrix_linear_le_of_prime_lem_10 (by push_cast; linarith) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_518 p u) h_mem_hyp_4110)
  obtain ⟨B', hB', h_step_hyp_62222⟩ := matrix_eq_zero_lem_168 ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_not_hyp_164 (h.trans h_sum_hyp_274)
  obtain ⟨P', hP', h_eq_hyp_5210⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (linear_recurrence_prop_lem_166 hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (matrix_linear_le_of_prime_lem_10 (by exact_mod_cast h_le_hyp_13218) h_mem_hyp_1110) (matrix_linear_le_of_prime_lem_10 (by exact_mod_cast h_le_hyp_13218) h_mem_hyp_4110)
    h_mem_hyp_528 hB' h_step_hyp_62222 z hz hΔ hPz
  apply h_eq_hyp_5210
  apply h_step_hyp_34084
  have hmono := matrix_linear_le_of_prime_lem_36 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 (show k' N' a ≤ K by omega) (V.primePrimeDef p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end Arithmetic2.AbelianHeights
