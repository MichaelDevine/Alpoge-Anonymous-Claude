import Proofs.MatrixLinear.ArtinGaloisNs678SubmoduleAbsExists
import Proofs.AbelianHeights.ArtinGaloisNs678AbelianHeightsMem
import Proofs.ArtinGalois.ArtinGaloisNs678SumExists256
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open NumberField
open MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548 (PolynomialRingsNs1260)
set_option maxHeartbeats 600000 in
theorem artin_galois_eq_lem_4934 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (h0 : CardStruct) : IsFinrankExistsPred → IsValMemPred2 → IsArtinGaloisExistsPred458 → IsFinrankLtPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68 → CoreArithmeticNs3752 → ConvexMeasureNs1604 → IsArtinGaloisLePred60 := by
  intro hC h1 artin_galois_eq_lem_6502 matrix_linear_le_lem_378 matrix_eq_zero_lem_168 wt hM g M lw r R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 h_step_hyp_9956
  have M0 := polynomial_rings_lt_lem_180 lw
  classical
  obtain ⟨m, I, h_step_hyp_28810, hI⟩ := matrix_linear_prop_of_card_lem_14 g r M
  have h_eq_hyp_8764 := ArtinGaloisNs298.R.card_le_lem_370 hB₀ hg₀ hr₀ h_step_hyp_8892
  have h_eq_hyp_8474 := ArtinGaloisNs298.R.card_le_lem_324 hB₀ hg₀ h_step_hyp_8892
  have h_le_hyp_3726 : m ≤ CoreArithmeticNs1418.E 2 R₀ := (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_hyp_28810]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  clear h_step_hyp_28810
  obtain ⟨C, c, h_step_hyp_25192, h_le_hyp_3574, hC⟩ := hC g r M m lw _ (hB₀.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hg₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hr₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 h_step_hyp_8892) h_le_hyp_3726
    (h_step_hyp_9956.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_25192 h_le_hyp_3574 hC
  obtain ⟨N₀, h_step_hyp_1508, diag⟩ := matrix_linear_le_lem_894 ArtinGaloisNs516 l g r
  obtain ⟨c', 𝒯, tac_step_4, -⟩ := lw.2.1 g (.inl rfl)
  have coreArithmeticDef_2492 := hM g r M c' 𝒯 tac_step_4
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (MatrixLinearNs1568 g M × Finset (tensorLiouvilleDef_74 g r M) × tensorLiouvilleDef_74 g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) = q := ⟨_, rfl⟩
  have h_eq_hyp_5542 : n ≤ CoreArithmeticNs1418.E 2 R₀ := (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  rw [hq] at h_eq_hyp_8764
  obtain ⟨coreArithmeticDef_660, h_step_hyp_7700, h_mem_hyp_4246⟩ := ((((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul (CoreArithmeticNs1418.ArtinGaloisNs394.const (n * (m * (q + 6))))).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)).ex
  have h_le_hyp_1370 : coreArithmeticDef_660 ≤ CoreArithmeticNs1418.E 70 R₀ := (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hB₀ ?_) (by norm_num); rw [h_step_hyp_7700]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  obtain ⟨e, h_step_hyp_16620, he⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (CoreArithmeticNs1418.ArtinGaloisNs394.const (M + 1 + N₀)).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const (n + 1)).mul
    (((((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul (CoreArithmeticNs1418.ArtinGaloisNs394.const (n * (m * (q + 6))))).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)).pow c))
  refine ⟨2 * e, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 68) hB₀ ?_) (by norm_num); rw [h_step_hyp_16620, h_step_hyp_1508]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun A A2 => ?_⟩
  clear h_step_hyp_16620 h_step_hyp_1508 h_step_hyp_7700 h_eq_hyp_8764 h_eq_hyp_8474 h_le_hyp_3726 h_step_hyp_25192 h_le_hyp_3574 h_eq_hyp_5542
  obtain ⟨a, h_step_hyp_58420, a2, a1, top⟩ := matrix_linear_le_lem_956 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have abelianHeightsDef_260 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) polynomial_rings_lt_lem_158
  have complexAnalyticDef_38 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have complexAnalyticDef_128 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, h_step_hyp_22658, hC⟩ := hC P (by omega)
  refine ⟨B, h_step_hyp_58420 ▸ CoreArithmeticNs1418.up (ArtinGaloisNs298.R.shift (hB₀.E 70) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _) h_le_hyp_1370
    ((hP.symm.trans_le (h_mem_hyp_4246 a a2)).trans Nat.lt_two_pow_self.le) h_step_hyp_22658), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear h_step_hyp_22658 h_le_hyp_1370 h_mem_hyp_4246
  have h_step_hyp_49946 := log_height_le_lem_88 y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) → ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧
      (IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O) ∧ (T' ∉ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) ∨ WittSubspaceNs24 M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => abelian_heights_eq_lem_2878 (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [injDef_100], t⟩
  by_cases eq : IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') = IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)
  · obtain ⟨x, hx⟩ := (coreArithmeticDef_2492.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := coreArithmeticDef_2492.sep T hy.1 T' hy'.1 (artin_galois_iff_lem_850 (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (tensor_liouville_eq_lem_816 l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, matrix_linear_mem_lem_1500 _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, CoreArithmeticNs96 (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, polynomial_rings_not_lem_24, convexMeasureDef_106, γ, g1, T₁, g2, coreArithmeticDef_2204⟩ := artin_galois_prop_lem_1366 o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, convexMeasureDef_106, fun s => h (emp ?_), polynomial_rings_not_lem_24⟩⟩
    have := artin_galois_eq_lem_7948 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) 𝔲 hy'.1 (s g2)
    rw [← coreArithmeticDef_2204] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨polynomial_rings_mem_lem_578 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (matrix_linear_eq_lem_4446 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := abelian_heights_exists_lem_28 y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have matrix_linear_mem_lem_1776 : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := MatrixLinearNs2372.ComplexAnalyticNs108.R.polynomial_rings_ne_zero_lem_82 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, ConvexMeasureNs1494 k (ArtinGaloisNs1956 y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, ArtinGaloisNs1956 y y' (c₀, U, c₁) O
    swap
    · exact abelian_heights_eq_lem_2878 (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : tensorLiouvilleDef_74 g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : tensorLiouvilleDef_74 g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have norm_sum_le_lem_4 : ∀ x, (u x : ℂ) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have h_step_hyp_26254 : ∀ x, (u' x : ℂ) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, CoreArithmeticNs2000 H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have h_eq_hyp_2376 : ∀ x, CoreArithmeticNs2000 H (u' x) 1 := fun x => ⟨(bu x).1, (artin_galois_le_of_card_lem_20 h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have h_eq_hyp_4660 : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => h_eq_hyp_4660 x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((norm_sum_le_lem_4 _).trans (by rw [F.linear_recurrence_le_lem, z, div_zero]; rfl)))
    have d' : OptimalSubvarieties.co M T' (none, c₀) ≠ 0 := fun z =>
      h_eq_hyp_4660 _ hx₀ (Subtype.ext ((h_step_hyp_26254 _).trans (by rw [F.linear_recurrence_le_lem, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, h_step_hyp_56290, h_step_hyp_52004, h_step_hyp_28316, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, -, core_arithmetic_eq_lem_7230⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : ArtinGaloisNs1958 I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [h_step_hyp_56290], fun x => ⟨by simp only [log_eventually_fld, norm_sum_le_lem_4], by simp only [h_step_hyp_5724, h_step_hyp_26254]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, log_eventually_fld, h_step_hyp_5724], fun x => by rw [yz, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, mul_div_cancel₀ _ z0]⟩
      · simp only [h_step_hyp_52004, log_eventually_fld]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [h_step_hyp_28316, h_step_hyp_5724]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 h_eq_hyp_4660)
    have h_step_hyp_60980 : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have h_step_hyp_6034 : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := artin_galois_eq_lem_6502 g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_eq_of_val_lem_14 i₁ h_step_hyp_6034 matrix_linear_mem_lem_1776) fun x => by rw [← norm_sum_le_lem_4, ← h_step_hyp_26254, s₁]
    have val_fld_1148 : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine combinatorics_graph_le_lem_994 ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (matrix_linear_le_lem_378 g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (core_arithmetic_eq_lem_7230 (CoreArithmeticNs2000 H · (q + 6))
        (((bu _).core_arithmetic_prop_lem_12 (h_eq_hyp_2376 _)).mono (by omega)) ((bu c₁).core_arithmetic_ne_lem (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 (Subtype.ext matrix_linear_mem_lem_1776)) _)
        (((bu c₁).sum_prod_mem_of_mvpoly_poly_lem U bu).core_arithmetic_eq_lem_90.mono val_fld_1148) (((bu c₁).sum_prod_mem_of_mvpoly_poly_lem U h_eq_hyp_2376).core_arithmetic_eq_lem_90.mono val_fld_1148) (fun x => (bu x).mono (by omega))
        (fun x => (h_eq_hyp_2376 x).mono (by omega)) (fun x => (((bu x).core_arithmetic_prop_lem_12 (h_eq_hyp_2376 x)).core_arithmetic_eq_lem_300 ((bu _).core_arithmetic_prop_lem_12 (h_eq_hyp_2376 _))).mono (by omega))
        fun _ => (bu c₁).core_arithmetic_ne_lem Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_eq_hyp_8952, -, -, m', matrix_linear_exists_of_matrix_lem_28, IsMatrixLinearLePred76, σ, polynomial_rings_eq_lem_5384, s⟩
    simp only [hu₁, hu₂] at m' matrix_linear_exists_of_matrix_lem_28 IsMatrixLinearLePred76
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => abelian_heights_mem_lem_48 polynomial_rings_eq_lem_5384 (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact polynomial_rings_eq_lem_5384 _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [matrix_linear_exists_of_matrix_lem_28 x h]; exact lt x), matrix_linear_exists_of_matrix_lem_28 x h]
    have wittSubspaceDef_1018 : ∀ i, (ξ i : ℂ) ∈ O := by
      refine core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_lem_260 O h_ne_zero_hyp_1104 matrix_linear_mem_lem_1776).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one matrix_linear_exists_of_matrix_lem_28]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (IsMatrixLinearLePred76 x) zero_le
    refine ⟨wittSubspaceDef_1018, by rw [yz]; exact lt c₁, fun O' e p j pp MatrixLinearNs2128 _ vp => ?_⟩
    obtain ⟨σ', h_step_hyp_43948, hσ'⟩ := matrix_eq_zero_lem_168 k O O' σ e.symm polynomial_rings_eq_lem_5384
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat h_step_hyp_60980 (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, val_eq_lem_190 e h_eq_hyp_8952, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) h_step_hyp_43948 fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := wittSubspaceDef_1018 i
      rwa [← e] at this
    · simp only [log_eventually_fld, h_step_hyp_5724]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine combinatorics_graph_le_lem_994 ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (ArtinGaloisNs1956 y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := abelian_heights_exists_of_val_lem M0 hy hy' ((coreArithmeticDef_2492.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := abelian_heights_le_lem_802 (n := n) (w := m * (q + 6)) (P := P) h_step_hyp_49946 A2 a1 (by omega)
      have := Real.log_le_self complexAnalyticDef_38
      linarith
  exact ⟨.inl main, .inl (combinatorics_graph_le_lem_994 main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open NumberField
open MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548 (PolynomialRingsNs1260)
set_option maxHeartbeats 600000 in
theorem artin_galois_eq_lem_3172 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (hM : ConvexMeasureNs1604) : IsFinrankExistsPred → IsPrimeCoprimeValExistsPred → CoreArithmeticNs3752 → WittSubspaceNs1172 → IsArtinGaloisExistsPred204 := by
  intro hC h2 wt mvpoly_poly_eq_lem_1986 g M lw r R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 h_step_hyp_9956
  classical
  have M0 := polynomial_rings_lt_lem_180 lw
  obtain ⟨m, I, h_step_hyp_28810, hI⟩ := matrix_linear_prop_of_card_lem_14 g r M
  have h_eq_hyp_8764 := ArtinGaloisNs298.R.card_le_lem_370 hB₀ hg₀ hr₀ h_step_hyp_8892
  have h_eq_hyp_8474 := ArtinGaloisNs298.R.card_le_lem_324 hB₀ hg₀ h_step_hyp_8892
  have h_le_hyp_3726 : m ≤ CoreArithmeticNs1418.E 2 R₀ := (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_hyp_28810]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  clear h_step_hyp_28810
  obtain ⟨C, c, h_step_hyp_25192, h_le_hyp_3574, hC⟩ := hC g r M m lw _ (hB₀.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hg₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hr₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 h_step_hyp_8892) h_le_hyp_3726
    (h_step_hyp_9956.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_25192 h_le_hyp_3574 hC
  obtain ⟨matrixDef_726, n0, n1⟩ := card_abs_eq_zero_lem_14 r
  obtain ⟨c', 𝒯, tac_step_4, hT⟩ := lw.2.1 g (.inl rfl)
  have coreArithmeticDef_2492 := hM g r M c' 𝒯 tac_step_4
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (MatrixLinearNs1568 g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) = q := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_1446 := (CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have matrix_linear_eq_lem_1198 := (CoreArithmeticNs1418.ArtinGaloisNs394.const (C + 1)).mul polynomial_rings_eq_lem_1446
  have pE := polynomial_rings_eq_lem_1446.add ((matrix_linear_eq_lem_1198.mul polynomial_rings_eq_lem_1446).mul (CoreArithmeticNs1418.ArtinGaloisNs394.const r))
  have suppCoeffSumDef_2 := (CoreArithmeticNs1418.ArtinGaloisNs394.const q₀).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const q₀).mul (pE.pow q))
  have matrix_linear_eq_lem_7568 := (((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul pE).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const 1).add (matrix_linear_eq_lem_1198.mul (CoreArithmeticNs1418.ArtinGaloisNs394.const r)))
  have polynomial_rings_eq_lem_3520 := ((polynomial_rings_eq_lem_1446.mul (suppCoeffSumDef_2.mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const m).mul matrix_linear_eq_lem_7568))).add pE).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)
  rw [hq] at h_eq_hyp_8764
  rw [hq₀] at h_eq_hyp_8474
  obtain ⟨e, h_step_hyp_16620, he⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (CoreArithmeticNs1418.ArtinGaloisNs394.const (M + 1)).add ((suppCoeffSumDef_2.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul (polynomial_rings_eq_lem_3520.pow c))
  refine ⟨2 * e, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 68) hB₀ ?_) (by norm_num); rw [h_step_hyp_16620]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear h_step_hyp_16620 polynomial_rings_eq_lem_1446 matrix_linear_eq_lem_1198 pE suppCoeffSumDef_2 matrix_linear_eq_lem_7568 polynomial_rings_eq_lem_3520 h_eq_hyp_8764 h_eq_hyp_8474 h_le_hyp_3726 h_step_hyp_25192 h_le_hyp_3574
  obtain ⟨a, a2, a1, top⟩ := abelian_heights_le_lem_914 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := coreArithmeticDef_2492.off T hy.1
  have polynomial_rings_iff_lem_290 := fun O p => artin_galois_prop_of_prime_val_lem (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_20322) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top polynomial_rings_iff_lem_290
  generalize (C + 1) * (2 * a) = N₀ at top polynomial_rings_iff_lem_290
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have abelianHeightsDef_260 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have complexAnalyticDef_38 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have h_step_hyp_49946 := log_height_le_lem_88 y
  obtain ⟨H, hb, hH⟩ := abelian_heights_exists_lem_28 y
  have matrix_linear_mem_lem_1776 : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := MatrixLinearNs2372.ComplexAnalyticNs108.R.polynomial_rings_ne_zero_lem_82 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : MatrixLinearNs1568 g M) (o : tensorLiouvilleDef_74 g r M → ℕ), (∀ x, o x ≤ E) →
      ConvexMeasureNs1494 k (ArtinGaloisNs2232 (fun x => y (x, none, c₀)) matrixDef_726 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o h_step_hyp_49314
    by_cases ex : ∃ O, ArtinGaloisNs2232 (fun x => y (x, none, c₀)) matrixDef_726 C N₀ c₁ o O
    swap
    · exact abelian_heights_eq_lem_2878 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, artin_galois_eq_lem_252, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have coreArithmeticDef_2886 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun e => coreArithmeticDef_2886 (by rw [← hz, hy.2.2, IsMvpolyPolyCoeffNeZeroPred, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : ArtinGaloisNs1088 r) ∈ submoduleMatrixSubmoduleDef ℂ (submoduleAbsDef_24 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := matrix_linear_eq_lem_11548 l mvpoly_poly_eq_lem_1986 M submodule_abs_mem_lem_10 hy.1 hS
    have w₁ := (((l.val_fld_3830 g r).2.2 T hy.1).2.2.2.2.2 _ submodule_abs_mem_lem_10).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + IsMatrixCoeffMatrixEqZeroPred g _ = T₁ at sh w₁
    replace sh : ∀ x, OptimalSubvarieties.co M T₁ x = OptimalSubvarieties.co M T x * z ^ (N₀ * matrixDef_726 x.1) := fun x => by
      have e : mvpoly_poly_tot_deg_eq_lem_16 1 x.1 = matrixDef_726 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [mvpoly_poly_tot_deg_eq_lem_16, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, matrix_linear_eq_zero_lem_1112, e, MatrixLinearNs2372.ex]
      nth_rewrite 2 [← exp_log coreArithmeticDef_2886]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : OptimalSubvarieties.co M T₁ (none, c₀) = OptimalSubvarieties.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : PolynomialRingsNs1702 M T₁ k fun i => y i * z ^ (N₀ * matrixDef_726 i.1.1) / z ^ (N₀ * matrixDef_726 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [IsMvpolyPolyCoeffNeZeroPred, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, IsMvpolyPolyCoeffNeZeroPred]⟩
    obtain ⟨u, hu⟩ : ∃ u : tensorLiouvilleDef_74 g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * matrixDef_726 x.1) = u x := ⟨_, fun _ => rfl⟩
    have val_eq_lem_462 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have IsSubmoduleAbsExistsPred82 : ∀ x, OptimalSubvarieties.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have norm_sum_le_lem_4 : ∀ x, (u x : ℂ) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T₁ x := fun x => by
      rw [F.linear_recurrence_le_lem, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, IsMvpolyPolyCoeffNeZeroPred]
    have bu : ∀ x, CoreArithmeticNs2000 H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : CoreArithmeticNs2000 H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have combinatoricsGraphDef_180 : ∀ x, CoreArithmeticNs2000 H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have h_step_hyp_51214 : ∀ x, CoreArithmeticNs2000 H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).core_arithmetic_eq_lem_300 ((val_eq_lem_462 ▸ bu _ : CoreArithmeticNs2000 H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := h_step_hyp_49314 x; have := h_step_hyp_49314 (none, c₁); omega))
    obtain ⟨ξ, yz, h_step_hyp_56290, -, -, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, h_step_hyp_10850, core_arithmetic_eq_lem_7230⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : ArtinGaloisNs1958 I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [h_step_hyp_56290],
      fun x => ⟨by simp only [log_eventually_fld, norm_sum_le_lem_4], by simp only [h_step_hyp_5724, norm_sum_le_lem_4]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [val_eq_lem_462] using z0, artin_galois_eq_lem_252, fun x => (h_step_hyp_49314 x).trans (by omega), by rw [yz, log_eventually_fld, val_eq_lem_462], fun x => by rw [log_eventually_fld, h_step_hyp_5724],
        fun x h => by simpa [log_eventually_fld] using h, fun x h => ⟨by rw [log_eventually_fld, yz, h_step_hyp_42266, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, IsSubmoduleAbsExistsPred82 _ (Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_20322 x h)⟩⟩, fun o => (wittMvpolyPolyDef_84 o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, IsSubmoduleAbsExistsPred82 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [h_step_hyp_42266, h_step_hyp_10850]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have matrix_linear_eq_lem_4104 := (combinatoricsGraphDef_180 (none, c₁)).core_arithmetic_ne_lem (y := 0) Height.logHeight₁_zero W
    refine combinatorics_graph_le_lem_994 ((hC I c₀ _ T₁ T₁ (submoduleAbsDef_24 r) k ξ hat his (by rwa [yz]) submodule_abs_mem_lem_10 rfl).resolve_left
      fun o => nd (abelian_heights_prop_lem_302 ArtinGaloisNs516 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (core_arithmetic_eq_lem_7230 (CoreArithmeticNs2000 H · W) (val_eq_lem_462 ▸ combinatoricsGraphDef_180 _) (matrix_linear_eq_lem_4104.core_arithmetic_ne_lem (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 (Subtype.ext matrix_linear_mem_lem_1776)) _) matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104 combinatoricsGraphDef_180 combinatoricsGraphDef_180 h_step_hyp_51214
          fun x => (h_step_hyp_51214 x).core_arithmetic_eq_lem_90)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_eq_hyp_8952, -, -, -, -, π, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have matrixLinearDef_936 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => h_eq_hyp_8246 (Subtype.ext e)
    have coreArithmeticDef_1360 : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := val_eq_lem_462 ▸ ord _ (val_eq_lem_462 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' h_step_hyp_35446.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow artin_galois_eq_lem_252.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, coreArithmeticDef_1360, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ matrixLinearDef_936)
    refine ⟨core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) (val_eq_lem_462 ▸ mem _) ((O.valuation_le_one_iff _).1 (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_lem_260 O h_ne_zero_hyp_1104 matrix_linear_mem_lem_1776).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, coreArithmeticDef_1360]; exact pow_lt_one' h_step_hyp_35446 artin_galois_eq_lem_252.ne',
      fun O' e p j pp MatrixLinearNs2128 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := statement_type_bridge e
    obtain ⟨N, s', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := h2 g r M lw c₀ T₁ k _ (submoduleAbsDef_24 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) submodule_abs_mem_lem_10 pp (by omega)
      (by rw [map_mul, val_eq_lem_190 e h_eq_hyp_8952, vp, one_mul]) π.2 (fun e => h_eq_hyp_8246 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 h_step_hyp_35446)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (IsMatrixLinearLePred76 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using coreArithmeticDef_1360))
      fun h => by have := Nat.le_of_dvd artin_galois_eq_lem_252 h; have := h_step_hyp_49314 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, fun a η D i _ => linear_recurrence_eq_lem_844 a η D i⟩
  have f1 := sum_exists_lem_256 wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases sumDef_200 : y i = 0
      · exact abelian_heights_eq_lem_2878 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 sumDef_200
      · exact combinatorics_graph_le_lem_994 ((wt k).2.2.1 (y i) (2 * a) sumDef_200 (by omega)) (fun O h => h.2) le_rfl
  have f2 := sum_exists_lem_256 wt _ _ fun c₀ => sum_exists_lem_256 wt _ _ fun c₁ => sum_exists_lem_256 wt _ _ fun o : tensorLiouvilleDef_74 g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 wt ((wt k).2.1 M M0) (artin_galois_prop_of_prime_val_lem_2 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact polynomial_rings_iff_lem_290 O p pp vp v h fun i sumDef_200 π h_step_hyp_35446 => not_le.1 fun le => hn ⟨i, sumDef_200, π, h_step_hyp_35446, le⟩
  · have := abelian_heights_le_lem_802 (n := n) (w := m * W) (P := P) h_step_hyp_49946 A2 a1 (by omega)
    have := Real.log_le_self complexAnalyticDef_38
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h_step_hyp_49946 (by positivity) (by push_cast; linarith)
    linarith
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
end
