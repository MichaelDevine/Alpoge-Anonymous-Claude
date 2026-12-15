import Proofs.WittSubspace.ConvexMeasureNs2232IntegralLogHeightFinrank

noncomputable section
namespace Arithmetic2.D.CombinatoricsGraphShiftNs
open NumberField Polynomial Arithmetic2.D.CoreArithmeticNs160 Arithmetic2.D.ConvexMeasureNs2232

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem inf_place_finrank_card_le_lem_6 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem card_le_of_inf_place_lem (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have mvpoly_poly_eq_lem_1986 : j₁ < j₂ + 1 := by exact_mod_cast a1
  have polynomial_rings_eq_lem_4406 : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem log_sum_ne_zero_lem (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_le_of_inf_place_lem w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact inf_place_finrank_card_le_lem_6
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, h_mem_hyp_3684, h_val_hyp_168⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at h_val_hyp_168
  refine ⟨j, by rw [hS, Finset.mem_range] at h_mem_hyp_3684; omega, fun h0 => h_val_hyp_168.2 (Finset.mem_filter.2 ⟨h_mem_hyp_3684, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact h_val_hyp_168.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_mem_hyp_3684, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem PolynomialRingsBoxNs2.combinatorics_graph_prop_of_mvpoly_poly_lem_34 {a N : ℕ} {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534) :
    PolynomialRingsNs232 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_158 {cr : ℕ → ℕ → ℕ → ℕ} (hs : IsMvpolyPolyFinrankLePred8 cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534) {L : ℝ} (hL : 0 ≤ L)
    (h_eq_hyp_9156 : ∀ i e, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative ArtinGaloisNs1534).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)) =
      tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) := by
    rw [derivative_map]
    exact matrix_linear_eq_lem_9520 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative ArtinGaloisNs1534)
  have h_eq_hyp_198 := deriv_prop_lem_34 (PolynomialRingsBoxNs2.combinatorics_graph_prop_of_mvpoly_poly_lem_34 hG)
  have hh : (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)).IsHomogeneous (N * (a * (N - 1))) :=
    witt_subspace_prop_of_mvpoly_poly_lem_116 hinj (by rw [mvpoly_poly_coeff_eq_lem_106]; exact h_eq_hyp_198)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)) with h_step_hyp_50862
  have h_step_hyp_29500 : Polynomial.aeval t P = 0 := by rw [h_step_hyp_50862, mvpoly_poly_eq_lem_878, mvpoly_poly_coeff_eq_lem_106]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply matrix_linear_le_lem_662
    rw [coeff_eq_of_mvpoly_poly_lem_394 h_eq_hyp_198, ← mvpoly_poly_coeff_eq_lem_106, MvPolynomial.coeff_map, ← mvpoly_poly_coeff_eq_lem_176 hh, ← h_step_hyp_50862,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_step_hyp_29500)
  rw [Algebra.smul_def] at hy
  have h1 := log_le_of_inf_place_lem_16 hc0 hy hw
  have hlc : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases mvpoly_poly_coeff_exists_lem_24 hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have log_height_finrank_log_le_lem_8 := hs a N d F hd ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (deriv_coeff_prop_of_mvpoly_poly_lem hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) h_eq_hyp_9156 hDL e
      have matrix_linear_eq_zero_lem_1192 : P.coeff P.natDegree = (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)).coeff e := he
      unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
      rw [leadingCoeff, matrix_linear_eq_zero_lem_1192]
      exact log_height_finrank_log_le_lem_8
  linarith

end Root

end Arithmetic2.D.CombinatoricsGraphShiftNs

namespace Arithmetic2.D
open NumberField Polynomial Arithmetic2.D.CoreArithmeticNs160 Arithmetic2.D.ConvexMeasureNs2232 Arithmetic2.D.CombinatoricsGraphShiftNs

section MatrixLinearNs1402
variable {F : Type} [Field F] [NumberField F]
open Module

def combinatoricsGraphDef_656 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def combinatoricsGraphDef_468 (a N d : ℕ) : ℕ := (a * N + 2) * (combinatoricsGraphDef_656 a N d + d + 2)

def IsCombinatoricsGraphLePred84 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + combinatoricsGraphDef_468 a N d) + 1 + combinatoricsGraphDef_656 a N d + combinatoricsGraphDef_468 a N d

theorem combinatorics_graph_le_lem_166 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ combinatoricsGraphDef_656 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ combinatoricsGraphDef_468 a N d * X := by
  have key : n + (1 + n + c) * d + n * combinatoricsGraphDef_656 a N d ≤ combinatoricsGraphDef_468 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (combinatoricsGraphDef_656 a N d) hn
    unfold combinatoricsGraphDef_468
    nlinarith
  have artin_galois_eq_lem_4406 : ((n + (1 + n + c) * d + n * combinatoricsGraphDef_656 a N d : ℕ) : ℝ) ≤ combinatoricsGraphDef_468 a N d := by
    exact_mod_cast key
  push_cast at artin_galois_eq_lem_4406
  have hj' : (j : ℝ) ≤ combinatoricsGraphDef_656 a N d := by exact_mod_cast hj
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right core_arithmetic_le_lem_1142 hX
  have e2 : (n : ℝ) * j ≤ n * combinatoricsGraphDef_656 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' core_arithmetic_le_lem_1142).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * combinatoricsGraphDef_656 a N d) * X := by nlinarith
    _ ≤ combinatoricsGraphDef_468 a N d * X := mul_le_mul_of_nonneg_right artin_galois_eq_lem_4406 (by linarith)

theorem log_eq_zero_lem_38 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

theorem log_eq_zero_lem_6 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem combinatorics_graph_eq_lem_4902 (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem combinatorics_graph_eq_lem_1150 {cr : ℕ → ℕ → ℕ → ℕ} (hs : IsMvpolyPolyFinrankLePred8 cr) : IsMvpolyPolyFinrankExistsPred46 (IsCombinatoricsGraphLePred84 cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set h_eq_hyp_9196 := mvpolyPolyDiscrDef G α β lam with h_step_hyp_53260
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have h_prod_le_hyp_2 : ∀ p : ArtinGaloisNs1316 F, 0 ≤ hP_2 p := fun p => Finset.sum_nonneg fun _ _ => log_height_finrank_log_exists_lem _
  have h_le_hyp_4812 : 0 ≤ suppCoeffSumDef G := Finset.sum_nonneg fun _ _ => h_prod_le_hyp_2 _
  have h_log_abs_le_hyp_18 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := log_height_finrank_log_exists_lem α
  have h_ne_zero_hyp_1696 := log_height_finrank_log_exists_lem β
  have h_le_hyp_11608 := h_prod_le_hyp_2 lam
  have hX1 : 1 ≤ h_eq_hyp_9196 := by simp only [h_step_hyp_53260, mvpolyPolyDiscrDef]; linarith
  have h_step_hyp_61424 : 0 ≤ h_eq_hyp_9196 := by linarith
  have hsum : suppCoeffSumDef G + hP_2 lam + AbcStatement.ht α + AbcStatement.ht β ≤ h_eq_hyp_9196 := by simp only [h_step_hyp_53260, mvpolyPolyDiscrDef]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := combinatoricsGraphDef_656 a N d with h_log_height_sum_hyp_2
  set K0 := combinatoricsGraphDef_468 a N d with h_step_hyp_60462
  have abs_eq_lem_1044 : ((IsCombinatoricsGraphLePred84 cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [IsCombinatoricsGraphLePred84, h_log_height_sum_hyp_2, h_step_hyp_60462]
    push_cast
    ring
  have h_le_hyp_5692 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have h_le_hyp_9126 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_le_hyp_4320 : (0 : ℝ) ≤ (IsCombinatoricsGraphLePred84 cr a N d : ℝ) * h_eq_hyp_9196 := by positivity
  have h_le_hyp_9758 : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg h_le_hyp_5692 (by positivity)
  have h_le_hyp_2594 : (K0 : ℝ) * h_eq_hyp_9196 ≤ (IsCombinatoricsGraphLePred84 cr a N d : ℝ) * h_eq_hyp_9196 := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_61424
    rw [abs_eq_lem_1044]
    linarith only [h_le_hyp_9758, h_lt_hyp_1466]
  have h_le_hyp_3474 : (J : ℝ) * h_eq_hyp_9196 ≤ (IsCombinatoricsGraphLePred84 cr a N d : ℝ) * h_eq_hyp_9196 := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_61424
    rw [abs_eq_lem_1044]
    linarith only [h_le_hyp_9758, h_le_hyp_9126]
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_log_lt_hyp_34 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : ArtinGaloisNs1316 F).coeff e = 0 := fun e => by simp
  have h_step_hyp_31008 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases matrix_linear_exists_lem_1318 : t = 0
  · left
    rw [matrix_linear_exists_lem_1318, log_eq_zero_lem_38]
    exact h_le_hyp_4320
  have h_eq_hyp_5818 := deriv_prop_lem_34 hD.form
  have h_le_hyp_10234 := deriv_ne_zero_lem_10 hD
  obtain ⟨j, h_le_hyp_950, h_ne_zero_hyp_424, h_eq_hyp_1886⟩ := log_sum_ne_zero_lem t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (tensor_liouville_le_lem_2 G (derivative G))) (mvpoly_poly_ne_zero_lem_176 h_eq_hyp_5818 h_le_hyp_10234)
  have h_mem_hyp_632 : j ≤ J := h_le_hyp_950.trans (by
    rw [hd, h_log_height_sum_hyp_2, combinatoricsGraphDef_656]
    exact Nat.add_le_add_left (mvpoly_poly_nat_deg_le_lem_22 h_eq_hyp_5818) _)
  have h_mvpoly_poly_hyp_140 : MvPolynomial.eval ![-(j : F), 1] (tensor_liouville_le_lem_2 G (derivative G)) ≠ 0 := by
    rwa [mvpoly_poly_eq_lem_1256] at h_ne_zero_hyp_424
  have h_lt_hyp_1456 : (j : ℝ) ≤ J := by exact_mod_cast h_mem_hyp_632
  have h_log_le_hyp_276 : (j : ℝ) * Real.log 2 ≤ J * h_eq_hyp_9196 :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul h_lt_hyp_1456 h_log_eq_hyp_6 h_log_lt_hyp_34 h_lt_hyp_1466
      _ ≤ J * h_eq_hyp_9196 := mul_le_mul_of_nonneg_left hX1 h_lt_hyp_1466
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_eq_hyp_1886 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have h_step_hyp_17044 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ matrix_linear_exists_lem_1318]; ring
    rw [e]
    exact mul_ne_zero matrix_linear_exists_lem_1318 hu0
  have h_step_hyp_17588 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff matrix_linear_exists_lem_1318, add_mul, inv_mul_cancel₀ matrix_linear_exists_lem_1318],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := h_eq_hyp_1886 w
    rw [h_step_hyp_17588, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_eq_hyp_996 := (Arithmetic2.F.finrank_lt_lem_104 F (t⁻¹ + (j : F))).2.2.1
  have h_eq_hyp_4764 := (Arithmetic2.F.finrank_lt_lem_104 F t).2.2.1
  have h_step_hyp_28054 : AbcStatement.ht (t / (1 + (j : F) * t)) ≤ AbcStatement.ht t + j * Real.log 2 := by
    rw [h_step_hyp_17588, h_eq_hyp_996]
    have := log_abs_le_lem_2 t⁻¹ j
    rwa [h_eq_hyp_4764] at this
  have h_le_hyp_10836 : AbcStatement.ht t ≤ AbcStatement.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_step_hyp_17588, h_eq_hyp_996]
    have := log_le_lem_806 (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, h_eq_hyp_4764] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := finrank_log_sum_exists_lem (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := finrank_log_sum_exists_lem lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, h_le_hyp_13718, h_ne_zero_hyp_1500, h_step_hyp_1076⟩ := finrank_log_sum_exists_lem (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) h_le_hyp_13718
  have polynomial_rings_exists_lem_126 : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with h_eq_hyp_7114
  have h_step_hyp_19426 : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have h_step_hyp_60822 : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have h_mem_hyp_1506 : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := h_step_hyp_60822 m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (h_step_hyp_19426 _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have h_step_hyp_8482 : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := h_step_hyp_60822 m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (h_step_hyp_19426 _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have h_step_hyp_23726 : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := h_step_hyp_60822 m₃ _ (h_ne_zero_hyp_1500 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (h_step_hyp_19426 _) h
  have h_mem_hyp_3546 : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := h_step_hyp_60822 m₃ _ (h_ne_zero_hyp_1500 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (h_step_hyp_19426 _) h
  have h_log_le_hyp_546 : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * h_eq_hyp_9196 := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * suppCoeffSumDef G := by
      rw [Finset.sum_sigma, suppCoeffSumDef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP_2, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement.ht (lam.coeff e) = finrank ℚ F * hP_2 lam := by
      rw [hP_2, Finset.mul_sum]
    have matrix_linear_eq_lem_9940 : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement.ht α + AbcStatement.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [matrix_linear_eq_lem_9940, hdR] at h_step_hyp_1076
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum core_arithmetic_exists_lem_828
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at h_step_hyp_1076
    linarith only [this, hl₁, hl₂, h_step_hyp_1076]
  have h_step_hyp_47216 : ∀ x : F, AbcStatement.ht x ≤ h_eq_hyp_9196 → Real.log (max 1 (house x)) ≤ d * h_eq_hyp_9196 := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := finrank_log_exists_lem_2 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx core_arithmetic_exists_lem_828)
  have h_cont_hyp_150 : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * h_eq_hyp_9196 := by
    intro i e
    refine h_step_hyp_47216 _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc AbcStatement.ht ((G.coeff i).coeff e) ≤ hP_2 (G.coeff i) :=
            Finset.single_le_sum (f := fun e => AbcStatement.ht ((G.coeff i).coeff e)) (fun _ _ => log_height_finrank_log_exists_lem _) he
          _ ≤ suppCoeffSumDef G := Finset.single_le_sum (f := fun i => hP_2 (G.coeff i)) (fun _ _ => h_prod_le_hyp_2 _) hi
          _ ≤ h_eq_hyp_9196 := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, log_eq_zero_lem_38]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, log_eq_zero_lem_38]
      linarith
  have h_log_hyp_438 : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * h_eq_hyp_9196 := by
    intro e
    refine h_step_hyp_47216 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement.ht (lam.coeff e) ≤ hP_2 lam :=
          Finset.single_le_sum (f := fun e => AbcStatement.ht (lam.coeff e)) (fun _ _ => log_height_finrank_log_exists_lem _) he
        _ ≤ h_eq_hyp_9196 := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, log_eq_zero_lem_38]
      linarith
  have h_cont_hyp_258 : Real.log (max 1 (house α)) ≤ d * h_eq_hyp_9196 := h_step_hyp_47216 α (by linarith)
  have h_step_hyp_61750 : Real.log (max 1 (house β)) ≤ d * h_eq_hyp_9196 := h_step_hyp_47216 β (by linarith)
  generalize m₁ * m₂ * m₃ = m at h_mem_hyp_1506 h_step_hyp_8482 h_step_hyp_23726 h_mem_hyp_3546 h_log_le_hyp_546 hm1 polynomial_rings_exists_lem_126
  have h_log_exp_le_hyp_2 : (m : ℝ) ≤ Real.exp (d * h_eq_hyp_9196) := (Real.log_le_iff_le_exp (by positivity)).1 h_log_le_hyp_546
  have h_step_hyp_45194 : ∀ i, (G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := mvpoly_poly_mem_of_supp_coeff_lem (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [polynomial_rings_eq_zero_lem_390] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_step_hyp_19426 m) (e 0 + e 1 - 1)) (h_mem_hyp_1506 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨ArtinGaloisNs1534, h_step_hyp_31806⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_step_hyp_45194 i))
  have h_step_hyp_24648 : wittMvpolyPolyDef_48 ArtinGaloisNs1534 = G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F) := h_step_hyp_31806
  obtain ⟨h_mvpoly_poly_hyp_52, h_log_le_hyp_68⟩ := RingHom.mem_range.1 (mvpoly_poly_mem_of_supp_coeff_lem lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_step_hyp_19426 m) (e 0 + e 1 + 1)) (h_step_hyp_8482 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_step_hyp_23726 (R.mul_mem (h_step_hyp_19426 j) h_mem_hyp_3546))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 h_mem_hyp_3546
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_eq_hyp_7774 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have h_step_hyp_12456 : Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) := by
    rw [h_step_hyp_24648, h_log_le_hyp_68, hα₁', h_eq_hyp_7774]
    exact mvpoly_poly_prop_lem_300 hD polynomial_rings_exists_lem_126 (j : F)
  have h_step_hyp_46990 : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 := polynomial_rings_prop_of_mvpoly_poly_lem_60 RingOfIntegers.coe_injective (PolynomialRingsNs232.mvpoly_poly_deriv_eq_lem_242 h_step_hyp_12456.form)
  have h_step_hyp_55418 : tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)) =
      mvpolyPolyDef_1044 (m : F) (j : F) (tensor_liouville_le_lem_2 G (derivative G)) := by
    rw [h_step_hyp_24648]
    exact deriv_eq_lem_178 hD.form.monic _ _
  have matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 := by
    rw [h_step_hyp_55418, mvpoly_poly_eq_lem_1098, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      mvpoly_poly_eq_lem_336 h_eq_hyp_5818]
    exact mul_ne_zero (pow_ne_zero _ polynomial_rings_exists_lem_126) h_mvpoly_poly_hyp_140
  have core_arithmetic_eq_lem_15176 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h_mvpoly_poly_hyp_20 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) := by
    rw [h_step_hyp_55418, mvpoly_poly_eq_lem_1098, core_arithmetic_eq_lem_15176, mvpoly_poly_eq_lem_336 h_eq_hyp_5818]
  have matrix_linear_exists_lem_288 : (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_step_hyp_24648, mvpoly_poly_eq_lem_658 hD.form (m : F) (j : F) s t h_step_hyp_17044, hst, mul_zero]
  have h_step_hyp_23650 : ∀ i e, (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (mvpolyPolyDef_1044 (m : F) (j : F) : ArtinGaloisNs1316 F →+* ArtinGaloisNs1316 F)).coeff i).coeff e := by
    intro i e
    rw [← h_step_hyp_24648, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_eq_hyp_696 : ∀ i e, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * h_eq_hyp_9196 := by
    intro i e
    rw [h_step_hyp_23650, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := mvpoly_poly_le_of_coeff_lem_2 (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (h_cont_hyp_150 i)
        h_log_le_hyp_546 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (combinatorics_graph_le_lem_166 hn (by omega) h_mem_hyp_632 hX1)
    · have hle : house (((mvpolyPolyDef_1044 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            witt_subspace_eq_zero_lem_18]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [witt_subspace_le_lem_220]
          · rw [witt_subspace_eq_zero_lem_18]
            exact zero_le_one
      rw [log_eq_zero_lem_6 hle]
      positivity
  have h_log_hyp_290 : ∀ e, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff e : 𝓞 F) : F))) ≤ K0 * h_eq_hyp_9196 := by
    intro e
    have hce : ((h_mvpoly_poly_hyp_52.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * mvpolyPolyDef_1044 (m : F) (j : F) lam).coeff e := by
      rw [← h_log_le_hyp_68, MvPolynomial.coeff_map]
    rw [hce]
    have h := mvpoly_poly_le_of_coeff_lem_2 hD.val_fld_4140 m j 2 hm1 (by positivity) h_log_hyp_438 h_log_le_hyp_546 e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (combinatorics_graph_le_lem_166 (by omega) (by omega) h_mem_hyp_632 hX1)
  have h_eq_hyp_1476 : ∀ x : F, Real.log (max 1 (house x)) ≤ d * h_eq_hyp_9196 → house ((m : F) * x) ≤ Real.exp (2 * (d * h_eq_hyp_9196)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * h_eq_hyp_9196) * Real.exp (d * h_eq_hyp_9196) := by
          rw [combinatorics_graph_eq_lem_4902]
          exact mul_le_mul h_log_exp_le_hyp_2 (exp_le_of_log_lem_26 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * h_eq_hyp_9196)) := by rw [← Real.exp_add]; ring_nf
  have h_eq_zero_hyp_76 := combinatorics_graph_le_lem_166 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h_mem_hyp_632 hX1
  push_cast at h_eq_zero_hyp_76
  have h_step_hyp_14310 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * h_eq_hyp_9196 := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * h_eq_hyp_9196)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * h_eq_hyp_9196)) + j * Real.exp (2 * (d * h_eq_hyp_9196)) := by
            rw [combinatorics_graph_eq_lem_4902]
            exact add_le_add (h_eq_hyp_1476 α h_cont_hyp_258) (mul_le_mul_of_nonneg_left (h_eq_hyp_1476 β h_step_hyp_61750) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * h_eq_hyp_9196)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * h_eq_hyp_9196)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * h_eq_hyp_9196)) := (Real.exp_add _ _).symm
    refine (log_le_of_exp_lem_52 (by positivity) h).trans ?_
    linarith only [h_eq_zero_hyp_76]
  have h_log_hyp_264 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * h_eq_hyp_9196 := by
    rw [h_eq_hyp_7774]
    refine (log_le_of_exp_lem_52 (by positivity) (h_eq_hyp_1476 β h_step_hyp_61750)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [h_eq_zero_hyp_76, this]
  have h_le_hyp_7808 : (K0 : ℝ) * h_eq_hyp_9196 ≤ (N + K0) * h_eq_hyp_9196 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left val_fld_4070) h_step_hyp_61424
  have h_step_hyp_52604 : ∀ i e, Real.log (max 1 (house ((((derivative ArtinGaloisNs1534).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * h_eq_hyp_9196 := by
    intro i e
    rw [mvpoly_poly_deriv_eq_lem_280, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * h_eq_hyp_9196) := by
        have e1 : ((((i : 𝓞 F) + 1) * (ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((ArtinGaloisNs1534.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [combinatorics_graph_eq_lem_4902, Real.exp_add]
        refine mul_le_mul ?_ (exp_le_of_log_lem_26 (h_eq_hyp_696 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_le_of_exp_lem_52 (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * h_eq_hyp_9196 := le_mul_of_one_le_right val_fld_4070 hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_step_hyp_46990.deg]; omega), h_step_hyp_31008, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, witt_subspace_eq_zero_lem_18]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) = 0 := by
      rw [h_mvpoly_poly_hyp_20, hz, mul_zero]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := combinatorics_graph_prop_of_mvpoly_poly_lem_158 hs hd h_step_hyp_46990 (L := (N + K0) * h_eq_hyp_9196) (by positivity)
      (fun i e => (h_eq_hyp_696 i e).trans h_le_hyp_7808) h_step_hyp_52604 matrix_linear_le_lem_662 hz' hw'
    rw [abs_eq_lem_1044]
    have h3 := mul_le_mul_of_nonneg_left hX1 h_le_hyp_5692
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * h_eq_hyp_9196) = cr a N d + cr a N d * N * h_eq_hyp_9196 + cr a N d * K0 * h_eq_hyp_9196 := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * h_eq_hyp_9196 =
        cr a N d * h_eq_hyp_9196 + cr a N d * N * h_eq_hyp_9196 + cr a N d * K0 * h_eq_hyp_9196 + h_eq_hyp_9196 + J * h_eq_hyp_9196 + K0 * h_eq_hyp_9196 := by ring
    have h_le_hyp_13824 : (0 : ℝ) ≤ K0 * h_eq_hyp_9196 := mul_nonneg h_le_hyp_9126 h_step_hyp_61424
    rw [e2]
    linarith only [h_le_hyp_10836, witt_subspace_prop_of_mvpoly_poly_lem_138, h_log_le_hyp_276, h3, h_log_eq_hyp_6, hX1, e1, h_le_hyp_13824]
  · right
    refine ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), h_step_hyp_46990, h_step_hyp_12456,
      fun i e => (h_eq_hyp_696 i e).trans h_le_hyp_2594, h_step_hyp_14310.trans h_le_hyp_2594, h_log_hyp_264.trans h_le_hyp_2594, fun e => (h_log_hyp_290 e).trans h_le_hyp_2594, matrix_linear_le_lem_662,
      ?_, matrix_linear_exists_lem_288, by linarith only [h_le_hyp_10836, h_log_le_hyp_276, h_le_hyp_3474], by linarith only [h_step_hyp_28054, h_log_le_hyp_276, h_le_hyp_3474], hw'⟩
    rw [h_mvpoly_poly_hyp_20]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero polynomial_rings_exists_lem_126 h_step_hyp_17044)) hz

end MatrixLinearNs1402

end Arithmetic2.D
