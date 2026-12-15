import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308
import Proofs.WittSubspace.WittSubspaceNs894LogLe968
import Proofs.WittSubspace.WittSubspaceNs894FinPlaceFinite
import Proofs.WittSubspace.WittSubspaceNs894FinPlaceIdeal

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

def absDef_490 {K L : Type} {n M c s : ℕ} : CoreArithmeticNs156 K L n M c s → ℕ
  | .integer n => n + 2
  | _ => 1

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

namespace Arithmetic2.WittSubspaceNs904

theorem witt_subspace_eq_lem_3212 : IsCoreArithmeticEqPred526 := by
  intro compactness val_fld_3928 val_fld_5802 val_fld_5008 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ h_step_hyp_26934 hbase
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hs⟩ := compactness K (ArtinGaloisNs2698 Δ P) (wittSubspaceDef_550 Δ P ι m f) (IsNormAbsSumExistsPred Δ P) fun O =>
    let ⟨c, _, hA, hB⟩ := artin_galois_ne_zero_lem_574 Δ P ι m f val_fld_5008 h_step_hyp_26934 hbase O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_ne_zero_hyp_810, -⟩ := val_fld_5008 k K Y Δ p m τ f P ι h τ₀ f₀ h_step_hyp_26934 hbase ⊤ fun _ => trivial
  set U : Finset (Fin P.n → P.K) :=
    insert u₀ ((s.filter (CoreArithmeticModelNs Δ P)).biUnion fun c => (matrixDef_10 Δ P c).toFinset) with h_step_hyp_7584
  have hU : ∀ u ∈ U, P.matrixDetDef_90 u ≠ 0 := by
    intro u hu
    rw [h_step_hyp_7584, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact h_ne_zero_hyp_810
    · exact polynomial_rings_ne_zero_lem_134 Δ P (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have h_mem_hyp_3358 : ∀ c ∈ s, ∀ u, CoreArithmeticModelNs Δ P c → matrixDef_10 Δ P c = some u → u ∈ U := fun c hc u core_arithmetic_eq_lem_15176 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, core_arithmetic_eq_lem_15176⟩, Option.mem_toFinset.2 hu⟩)
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ IsNormAbsSumExistsPred Δ P c, O.valuation b < 1) → CoreArithmeticModelNs Δ P c := by
    intro O c hB
    by_contra core_arithmetic_eq_lem_15176
    have := hB 1 (by simp [IsNormAbsSumExistsPred, core_arithmetic_eq_lem_15176])
    simp at this
  set e := U.equivFin
  set sumDef_606 : Fin U.card → Fin P.n → P.K := fun β => (e.symm β).1 with h_step_hyp_34958
  have h_step_hyp_24928 : ∀ β, P.matrixDetDef_90 (sumDef_606 β) ≠ 0 := fun β => hU _ (e.symm β).2
  have h_ne_zero_hyp_682 : ∀ β i, sumDef_606 β i ≠ 0 := by
    intro β i h0
    apply h_step_hyp_24928 β
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [h0]
  have hcov : ∀ (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) → ∀ i,
      ∃ β, f i / (ι (P.matrixDetDef_90 (sumDef_606 β))) ^ m ∈ O := by
    intro O hQ i
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have core_arithmetic_eq_lem_15176 := hvalid O c hB
    cases hfr : matrixDef_10 Δ P c with
    | none =>
      obtain ⟨n, rfl⟩ := polynomial_rings_exists_lem_624 Δ P hfr
      exfalso
      have h1 : O.valuation ((n + 2 : ℕ) : K) < 1 := hB _ (by simp [IsNormAbsSumExistsPred, core_arithmetic_eq_lem_15176, absDef_82])
      have h2 : (((n + 2 : ℕ) : K))⁻¹ ∈ O := by simpa using hQ ((n + 2 : ℚ))⁻¹
      have h3 : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have h4 := (O.valuation_le_one_iff _).2 h2
      have h5 : O.valuation (((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K))⁻¹) < 1 := by
        rw [map_mul]
        calc O.valuation ((n + 2 : ℕ) : K) * O.valuation (((n + 2 : ℕ) : K))⁻¹
            ≤ O.valuation ((n + 2 : ℕ) : K) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [mul_inv_cancel₀ h3, map_one] at h5
      exact lt_irrefl _ h5
    | some u =>
      refine ⟨e ⟨u, h_mem_hyp_3358 c hc u core_arithmetic_eq_lem_15176 hfr⟩, ?_⟩
      simp only [h_step_hyp_34958, Equiv.symm_apply_apply]
      exact witt_subspace_mem_of_val_lem_4 Δ P ι m f core_arithmetic_eq_lem_15176 hfr hA hB i
  have hg : ∀ β, (ι (P.matrixDetDef_90 (sumDef_606 β))) ^ m ≠ 0 := fun β => pow_ne_zero _ ((map_ne_zero ι).2 (h_step_hyp_24928 β))
  choose MatrixLinearNs2738 ConvexMeasureNs918 CoreArithmeticNs2008 hNB hCB using fun i => val_fld_5802 K (Fin U.card)
    (fun β => (ι (P.matrixDetDef_90 (sumDef_606 β))) ^ m) (f i) hg (fun O hO => hcov O hO i)
  choose h_step_hyp_9104 h_step_hyp_33854 using Δ.proper
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by
    intro h0
    apply h_step_hyp_26934.2.1.1
    simp [power_2, h0]
  set h_step_hyp_5316 : ℕ := ∏ i, ConvexMeasureNs918 i with h_prod_le_hyp_6
  have h_lt_hyp_796 : 0 < h_step_hyp_5316 := Finset.prod_pos fun i _ => hNB i
  set LinearRecurrenceNatNs8 : ℝ := 1 + ∑ i, (CoreArithmeticNs2008 i : ℝ) with h_mvpoly_poly_ne_zero_hyp_6
  have h_step_hyp_28128 : ∀ i, (CoreArithmeticNs2008 i : ℝ) ≤ LinearRecurrenceNatNs8 := fun i => by
    have := Finset.single_le_sum (f := fun i => (CoreArithmeticNs2008 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have h_le_hyp_5904 : 1 ≤ LinearRecurrenceNatNs8 := by
    have : 0 ≤ ∑ i, (CoreArithmeticNs2008 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have h_le_hyp_4082 : 0 < LinearRecurrenceNatNs8 := by linarith
  set L : ℕ := ∏ c ∈ s, absDef_490 c with hL
  have h_lt_hyp_258 : 0 < L := Finset.prod_pos fun c _ => by cases c <;> simp [absDef_490]
  set K1 : ℝ := m + Real.log LinearRecurrenceNatNs8 / Real.log 2 with hK1
  have h_le_hyp_456 : 0 ≤ K1 := by
    have := Real.log_nonneg h_le_hyp_5904
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set G : Finset K := Finset.univ.biUnion MatrixLinearNs2738 ∪ s.biUnion (fun c => wittSubspaceDef_550 Δ P ι m f c ∪ IsNormAbsSumExistsPred Δ P c) ∪
    Finset.univ.image Y.x ∪ Finset.univ.image (fun i => (Y.x i)⁻¹) ∪
    Finset.univ.image (fun matrix_det_prod_ne_zero_lem : Fin Δ.count × Fin Δ.size => wittSubspaceDef_988 Δ matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2) ∪
    Finset.univ.image (fun j => (wittSubspaceDef_988 Δ j (h_step_hyp_9104 j))⁻¹) ∪ Finset.univ.image f ∪ {(f 0)⁻¹} ∪
    Finset.univ.biUnion (fun β => {ι (P.matrixDetDef_90 (sumDef_606 β)), (ι (P.matrixDetDef_90 (sumDef_606 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (sumDef_606 β i)) ∪ Finset.univ.image (fun i => (ι (sumDef_606 β i))⁻¹)) with h_step_hyp_17858
  refine ⟨U.card, sumDef_606, G, Real.log LinearRecurrenceNatNs8 + K1 * Real.log L + Real.log h_step_hyp_5316, h_step_hyp_24928, ?_⟩
  intro F _ _ _ z hG hk
  have h_mem_hyp_1204 : ∀ i, ∀ a ∈ MatrixLinearNs2738 i, a ∈ z.A := fun i a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)))))))))
  have polynomial_rings_le_lem_1280 : ∀ c ∈ s, ∀ a ∈ wittSubspaceDef_550 Δ P ι m f c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_left _ ha⟩)))))))))
  have coreArithmeticDef_2210 : ∀ c ∈ s, ∀ a ∈ IsNormAbsSumExistsPred Δ P c, a ∈ z.A := fun c hc a ha =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_union_right _ ha⟩)))))))))
  have IsMatrixLinearLePred76 : ∀ i, Y.x i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))))))
  have h_step_hyp_25772 : ∀ i, (Y.x i)⁻¹ ∈ z.A := fun i =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (Y.x i)⁻¹) (Finset.mem_univ i))))))))
  have core_arithmetic_eq_lem_15772 : ∀ j l, wittSubspaceDef_988 Δ j l ∈ z.A := fun j l =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun matrix_det_prod_ne_zero_lem : Fin Δ.count × Fin Δ.size => wittSubspaceDef_988 Δ matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2) (Finset.mem_univ (j, l))))))))
  have mE' : ∀ j, (wittSubspaceDef_988 Δ j (h_step_hyp_9104 j))⁻¹ ∈ z.A := fun j =>
    hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (wittSubspaceDef_988 Δ j (h_step_hyp_9104 j))⁻¹) (Finset.mem_univ j))))))
  have supp_coeff_eq_lem_2 : ∀ i, f i ∈ z.A := fun i => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : (f 0)⁻¹ ∈ z.A := hG _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have coreArithmeticDef_504 : ∀ β, ∀ a ∈ ({ι (P.matrixDetDef_90 (sumDef_606 β)), (ι (P.matrixDetDef_90 (sumDef_606 β)))⁻¹} ∪
      Finset.univ.image (fun i => ι (sumDef_606 β i)) ∪ Finset.univ.image (fun i => (ι (sumDef_606 β i))⁻¹) : Finset K),
      a ∈ z.A := fun β a ha => hG _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩))
  have h_step_hyp_22870 : ∀ β, ι (P.matrixDetDef_90 (sumDef_606 β)) ∈ z.A := fun β => coreArithmeticDef_504 β _ (by simp)
  have h_step_hyp_48402 : ∀ β, (ι (P.matrixDetDef_90 (sumDef_606 β)))⁻¹ ∈ z.A := fun β => coreArithmeticDef_504 β _ (by simp)
  have mu : ∀ β i, ι (sumDef_606 β i) ∈ z.A := fun β i => coreArithmeticDef_504 β _ (by simp)
  have mu' : ∀ β i, (ι (sumDef_606 β i))⁻¹ ∈ z.A := fun β i => coreArithmeticDef_504 β _ (by simp)
  set J : Fin U.card → F := fun β => z.val (ι (P.matrixDetDef_90 (sumDef_606 β))) with h_log_height_sum_hyp_2
  set combinatoricsGraphDef_338 : Fin U.card → Fin P.n → F := fun β i => z.val (ι (sumDef_606 β i)) with h_step_hyp_43724
  set artinGaloisDef_864 : Fin (Y.M + 1) → F := fun i => z.val (Y.x i) with h_step_hyp_48064
  have h_ideal_ne_zero_hyp : ∀ β, J β ≠ 0 := fun β => polynomial_rings_ne_zero_lem_4 z (h_step_hyp_22870 β) (h_step_hyp_48402 β) ((map_ne_zero ι).2 (h_step_hyp_24928 β))
  have hUne : ∀ β i, combinatoricsGraphDef_338 β i ≠ 0 := fun β i => polynomial_rings_ne_zero_lem_4 z (mu β i) (mu' β i) ((map_ne_zero ι).2 (h_ne_zero_hyp_682 β i))
  have h_step_hyp_7946 : z.val (f 0) ≠ 0 := polynomial_rings_ne_zero_lem_4 z (supp_coeff_eq_lem_2 0) mf' core_arithmetic_eq_zero_lem_46
  have h_ne_zero_hyp_1830 : ∀ i, artinGaloisDef_864 i ≠ 0 := fun i => polynomial_rings_ne_zero_lem_4 z (IsMatrixLinearLePred76 i) (h_step_hyp_25772 i) (Y.x_ne i)
  have h_step_hyp_38680 : ∀ j l, aeval artinGaloisDef_864 (Δ.eqn j l) = z.val (wittSubspaceDef_988 Δ j l) := fun j l =>
    ((polynomial_rings_mem_of_mvpoly_poly_lem_140 z hk Y.x IsMatrixLinearLePred76 (Δ.eqn j l)).2).symm
  have h_nat_deg_ne_zero_hyp_8 : ∀ j, ∃ l, aeval artinGaloisDef_864 (Δ.eqn j l) ≠ 0 := fun j =>
    ⟨h_step_hyp_9104 j, by rw [h_step_hyp_38680]; exact polynomial_rings_ne_zero_lem_4 z (core_arithmetic_eq_lem_15772 j (h_step_hyp_9104 j)) (mE' j) (h_step_hyp_33854 j)⟩
  have h_step_hyp_39352 : ∀ β, z.val ((ι (P.matrixDetDef_90 (sumDef_606 β))) ^ m) = J β ^ m := fun β => artin_galois_eq_zero_lem_8 z (h_step_hyp_22870 β) m
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_step_hyp_28324 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose IsValIffPred14 h_step_hyp_29090 using fun w : FinitePlace F => val_fld_3928 K F z w.1 (hna w)
  choose mvpolyPolyDef_574 h_step_hyp_46568 h_step_hyp_44662 h_step_hyp_25162 using fun w => hs (IsValIffPred14 w)
  have h_step_hyp_12348 : ∀ w, CoreArithmeticModelNs Δ P (mvpolyPolyDef_574 w) := fun w => hvalid _ _ (h_step_hyp_25162 w)
  set idealDef_142 : FinitePlace F → Fin U.card := fun w => if hfr : (matrixDef_10 Δ P (mvpolyPolyDef_574 w)).isSome then
    e ⟨(matrixDef_10 Δ P (mvpolyPolyDef_574 w)).get hfr, h_mem_hyp_3358 _ (h_step_hyp_46568 w) _ (h_step_hyp_12348 w) (Option.some_get hfr).symm⟩ else h_step_hyp_28324 w with h_step_hyp_51660
  have h_deg_tot_deg_le_hyp : ∀ w : FinitePlace F, Real.log 2 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w => by
    have h1 := ideal_norm_ideal_ne_of_fin_place_lem w
    have h2 : (2 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      have : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast h1
      exact_mod_cast this
    exact Real.log_le_log (by norm_num) h2
  have h_step_hyp_44522 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    le_trans (Real.log_nonneg (by norm_num)) (h_deg_tot_deg_le_hyp w)
  set T : FinitePlace F → ℝ := fun w => Real.log (w (J (idealDef_142 w))) -
    if ∃ i, w (combinatoricsGraphDef_338 (idealDef_142 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_hyp_60652
  set AbelianHeightsNs314 : FinitePlace F → ℝ := fun w =>
    if Δ.IsIdealNormIdealFinPlaceExistsPred artinGaloisDef_864 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_hyp_16954
  set WittSubspaceNs304 : FinitePlace F → ℝ := fun w =>
    (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      -Real.log (w (h_step_hyp_5316 : F)) with h_step_hyp_45342
  have h_ne_zero_hyp_1826 : (h_step_hyp_5316 : F) ≠ 0 := by exact_mod_cast h_lt_hyp_796.ne'
  have h_le_hyp_9900 : ∀ w : FinitePlace F, 0 < w (h_step_hyp_5316 : F) := fun w => FinitePlace.pos_iff.2 h_ne_zero_hyp_1826
  have h_le_hyp_11428 : ∀ w, 0 ≤ WittSubspaceNs304 w := fun w => by
    have h1 : Real.log (w (h_step_hyp_5316 : F)) ≤ 0 := Real.log_nonpos (h_le_hyp_9900 w).le (finrank_coeff_nat_deg_eq_zero_lem_2 w _)
    have h2 : 0 ≤ (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      split_ifs
      · exact mul_nonneg h_le_hyp_456 (h_step_hyp_44522 w)
      · exact le_rfl
    simp only [h_step_hyp_45342]
    linarith
  have h_step_hyp_40716 : ∀ (a : AbsoluteValue F ℝ) (β : Fin U.card), (∀ γ, a (J γ) ≤ a (J β)) → ∀ i,
      a (ConvexMeasureNs918 i) * a (z.val (f i)) ≤ CoreArithmeticNs2008 i * a (J β) ^ m := by
    intro a β hβ i
    refine (hCB i F z (h_mem_hyp_1204 i) a).trans ?_
    gcongr
    refine ciSup_le fun γ => ?_
    rw [h_step_hyp_39352, map_pow]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hβ γ) m
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ m * Real.log (v (J (aI v))) + Real.log LinearRecurrenceNatNs8 := by
    intro v
    refine (log_le_lem_968 v.1 (fun i => z.val (f i)) h_step_hyp_7946 one_pos h_le_hyp_4082 (v.pos_iff.2 (h_ideal_ne_zero_hyp _)) m fun i => ?_).trans
      (by simp only [Real.log_one, sub_zero]; linarith)
    have h1 := h_step_hyp_40716 v.1 (aI v) (haI v) i
    have h2 : (1 : ℝ) ≤ v.1 (ConvexMeasureNs918 i) := by
      rw [show v.1 (ConvexMeasureNs918 i : F) = v (ConvexMeasureNs918 i : F) from rfl, mvpoly_poly_inf_place_exists_lem]
      exact_mod_cast hNB i
    have h3 : 0 ≤ v.1 (z.val (f i)) := AbsoluteValue.nonneg _ _
    have h4 : 0 ≤ v.1 (J (aI v)) ^ m := pow_nonneg (AbsoluteValue.nonneg _ _) m
    calc 1 * v.1 (z.val (f i)) ≤ v.1 (ConvexMeasureNs918 i) * v.1 (z.val (f i)) := by gcongr
      _ ≤ CoreArithmeticNs2008 i * v.1 (J (aI v)) ^ m := h1
      _ ≤ LinearRecurrenceNatNs8 * v.1 (J (aI v)) ^ m := by gcongr; exact h_step_hyp_28128 i
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * T w + m * AbelianHeightsNs314 w + WittSubspaceNs304 w := by
    intro w
    have h_log_hyp_410 : Real.log (w (J (idealDef_142 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ T w := by
      simp only [h_step_hyp_60652]
      split_ifs <;> linarith [h_step_hyp_44522 w]
    have h_le_hyp_982 : 0 ≤ AbelianHeightsNs314 w := by
      simp only [h_step_hyp_16954]
      split_ifs
      exacts [h_step_hyp_44522 w, le_rfl]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hfr : (matrixDef_10 Δ P (mvpolyPolyDef_574 w)).isSome
    · obtain ⟨u, hu⟩ : ∃ u, matrixDef_10 Δ P (mvpolyPolyDef_574 w) = some u := Option.isSome_iff_exists.1 hfr
      have h_eq_hyp_5016 : (matrixDef_10 Δ P (mvpolyPolyDef_574 w)).get hfr = u := Option.some_injective _ (by rw [Option.some_get, hu])
      have h_eq_hyp_5670 : sumDef_606 (idealDef_142 w) = u := by simp [h_step_hyp_51660, hfr, h_step_hyp_34958, h_eq_hyp_5016]
      have h_eq_hyp_822 : ∀ a ∈ wittSubspaceDef_550 Δ P ι m f (mvpolyPolyDef_574 w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        ⟨polynomial_rings_le_lem_1280 _ (h_step_hyp_46568 w) a ha, (h_step_hyp_29090 w a (polynomial_rings_le_lem_1280 _ (h_step_hyp_46568 w) a ha)).1.1 (h_step_hyp_44662 w a ha)⟩
      have h_mem_hyp_2510 : ∀ b ∈ IsNormAbsSumExistsPred Δ P (mvpolyPolyDef_574 w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        ⟨coreArithmeticDef_2210 _ (h_step_hyp_46568 w) b hb, (h_step_hyp_29090 w b (coreArithmeticDef_2210 _ (h_step_hyp_46568 w) b hb)).2.1 (h_step_hyp_25162 w b hb)⟩
      have h_step_hyp_57224 : ι (P.matrixDetDef_90 u) ∈ z.A := h_eq_hyp_5670 ▸ h_step_hyp_22870 (idealDef_142 w)
      have h_mem_hyp_1516 : (ι (P.matrixDetDef_90 u))⁻¹ ∈ z.A := h_eq_hyp_5670 ▸ h_step_hyp_48402 (idealDef_142 w)
      have key := artin_galois_prop_of_galois_matrix_lem Δ P ι m f z w (mvpolyPolyDef_574 w) u (h_step_hyp_12348 w) hu hk h_eq_hyp_822 h_mem_hyp_2510 supp_coeff_eq_lem_2 h_step_hyp_7946 h_step_hyp_57224 h_mem_hyp_1516 IsMatrixLinearLePred76 h_step_hyp_25772 core_arithmetic_eq_lem_15772
      have hT : T w = Real.log (w (z.val (ι (P.matrixDetDef_90 u)))) -
          if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_step_hyp_60652, h_log_height_sum_hyp_2, h_step_hyp_43724, h_eq_hyp_5670]
      rw [hT]
      linarith [h_le_hyp_11428 w]
    · have h_sum_eq_hyp_18 : matrixDef_10 Δ P (mvpolyPolyDef_574 w) = none := Option.not_isSome_iff_eq_none.1 hfr
      obtain ⟨n, hn⟩ := polynomial_rings_exists_lem_624 Δ P h_sum_eq_hyp_18
      have h_eq_hyp_5670 : idealDef_142 w = h_step_hyp_28324 w := by simp [h_step_hyp_51660, hfr]
      have hnB : ((n + 2 : ℕ) : K) ∈ IsNormAbsSumExistsPred Δ P (mvpolyPolyDef_574 w) := by
        have core_arithmetic_eq_lem_15176 := h_step_hyp_12348 w
        rw [hn] at core_arithmetic_eq_lem_15176 ⊢
        simp [IsNormAbsSumExistsPred, absDef_82, core_arithmetic_eq_lem_15176]
      have hnA := coreArithmeticDef_2210 _ (h_step_hyp_46568 w) _ hnB
      have hn1 : w (z.val ((n + 2 : ℕ) : K)) < 1 := (h_step_hyp_29090 w _ hnA).2.1 (h_step_hyp_25162 w _ hnB)
      have zmodDef_48 : z.val ((n + 2 : ℕ) : K) = ((n + 2 : ℕ) : F) := by
        have := hk ((n + 2 : ℕ) : k)
        simpa only [map_natCast] using this
      rw [zmodDef_48] at hn1
      have val_fld_5668 : w (L : F) < 1 := by
        have hmem : mvpolyPolyDef_574 w ∈ s := h_step_hyp_46568 w
        have h2 : absDef_490 (mvpolyPolyDef_574 w) = n + 2 := by rw [hn]; rfl
        rw [hL, ← Finset.mul_prod_erase s _ hmem, Nat.cast_mul, map_mul, h2]
        have h1 : w ((∏ c ∈ s.erase (mvpolyPolyDef_574 w), absDef_490 c : ℕ) : F) ≤ 1 := finrank_coeff_nat_deg_eq_zero_lem_2 w _
        have h3 : 0 ≤ w ((n + 2 : ℕ) : F) := apply_nonneg w _
        calc w ((n + 2 : ℕ) : F) * w ((∏ c ∈ s.erase (mvpolyPolyDef_574 w), absDef_490 c : ℕ) : F)
            ≤ w ((n + 2 : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left h1 h3
          _ < 1 := by rwa [mul_one]
      have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i, w (h_step_hyp_5316 : F) * w (z.val (f i)) ≤ LinearRecurrenceNatNs8 * w (J (h_step_hyp_28324 w)) ^ m := by
        intro i
        have h1 := h_step_hyp_40716 w.1 (h_step_hyp_28324 w) (hbmax w) i
        have h2 : w (h_step_hyp_5316 : F) ≤ w (ConvexMeasureNs918 i : F) := by
          rw [h_prod_le_hyp_6, ← Finset.mul_prod_erase Finset.univ ConvexMeasureNs918 (Finset.mem_univ i), Nat.cast_mul, map_mul]
          have h4 := finrank_coeff_nat_deg_eq_zero_lem_2 w (∏ j ∈ Finset.univ.erase i, ConvexMeasureNs918 j)
          have h5 : 0 ≤ w (ConvexMeasureNs918 i : F) := apply_nonneg w _
          calc w (ConvexMeasureNs918 i : F) * w ((∏ j ∈ Finset.univ.erase i, ConvexMeasureNs918 j : ℕ) : F) ≤ w (ConvexMeasureNs918 i : F) * 1 :=
                mul_le_mul_of_nonneg_left h4 h5
            _ = w (ConvexMeasureNs918 i : F) := mul_one _
        have core_arithmetic_eq_lem_23628 : 0 ≤ w (z.val (f i)) := apply_nonneg w _
        have h7 : 0 ≤ w (J (h_step_hyp_28324 w)) ^ m := pow_nonneg (apply_nonneg w _) m
        calc w (h_step_hyp_5316 : F) * w (z.val (f i)) ≤ w (ConvexMeasureNs918 i : F) * w (z.val (f i)) :=
              mul_le_mul_of_nonneg_right h2 core_arithmetic_eq_lem_23628
          _ ≤ CoreArithmeticNs2008 i * w (J (h_step_hyp_28324 w)) ^ m := h1
          _ ≤ LinearRecurrenceNatNs8 * w (J (h_step_hyp_28324 w)) ^ m := mul_le_mul_of_nonneg_right (h_step_hyp_28128 i) h7
      have key := log_le_lem_968 w.1 (fun i => z.val (f i)) h_step_hyp_7946 (h_le_hyp_9900 w) h_le_hyp_4082 (w.pos_iff.2 (h_ideal_ne_zero_hyp _)) m supp_coeff_le_of_mvpoly_poly_lem_80
      have h_log_le_hyp_218 : Real.log LinearRecurrenceNatNs8 ≤ Real.log LinearRecurrenceNatNs8 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        exact mul_le_mul_of_nonneg_left (h_deg_tot_deg_le_hyp w) (Real.log_nonneg h_le_hyp_5904)
      have h_step_hyp_10822 : WittSubspaceNs304 w = K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + -Real.log (w (h_step_hyp_5316 : F)) := by
        simp only [h_step_hyp_45342, val_fld_5668, ↓reduceIte]
      rw [h_eq_hyp_5670] at h_log_hyp_410
      have e1 : (m : ℝ) * (Real.log (w (J (h_step_hyp_28324 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ m * T w :=
        mul_le_mul_of_nonneg_left h_log_hyp_410 hm0
      have e2 : 0 ≤ (m : ℝ) * AbelianHeightsNs314 w := mul_nonneg hm0 h_le_hyp_982
      have matrix_linear_eq_lem_9940 : K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          Real.log LinearRecurrenceNatNs8 / Real.log 2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [hK1]; ring
      have matrix_linear_eq_lem_662 : (m : ℝ) * (Real.log (w (J (h_step_hyp_28324 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
          m * Real.log (w (J (h_step_hyp_28324 w))) - m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_sub _ _ _
      have artin_galois_eq_lem_4406 : Real.log (⨆ i, w (z.val (f i))) ≤
          Real.log LinearRecurrenceNatNs8 + m * Real.log (w (J (h_step_hyp_28324 w))) - Real.log (w (h_step_hyp_5316 : F)) := key
      rw [h_step_hyp_10822]
      linarith
  have val_fld_5822 : T.support.Finite := by
    rw [h_step_hyp_60652]
    convert fin_place_ideal_norm_ideal_exists_lem_4 J combinatoricsGraphDef_338 h_ideal_ne_zero_hyp hUne idealDef_142
  have h_supp_finite_hyp : AbelianHeightsNs314.support.Finite := (fin_place_abs_finite_lem Δ artinGaloisDef_864 h_ne_zero_hyp_1830 h_nat_deg_ne_zero_hyp_8).subset fun w hw => by
    by_contra hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hw (by simp only [h_step_hyp_16954, hb, ↓reduceIte])
  have val_fld_2826 : (fun w : FinitePlace F => if w (L : F) < 1 then
      K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite :=
    (fin_place_abs_ne_zero_lem (F := F) L h_lt_hyp_258).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc
      exact hw (by simp only [hc, ↓reduceIte])
  have val_fld_1674 : (fun w : FinitePlace F => -Real.log (w (h_step_hyp_5316 : F))).support.Finite :=
    (FinitePlace.hasFiniteMulSupport h_ne_zero_hyp_1826).subset fun w hw => by
      by_contra hc
      apply hw
      have : w (h_step_hyp_5316 : F) = 1 := by simpa [Function.mem_mulSupport] using hc
      simp [this]
  have h_supp_finite_hyp_10 : WittSubspaceNs304.support.Finite := (val_fld_2826.union val_fld_1674).subset (Function.support_add _ _)
  have h_le_hyp_7224 : (fun w => (m : ℝ) * T w).support.Finite := val_fld_5822.subset (Function.support_mul_subset_right _ _)
  have h_abs_le_hyp_60 : (fun w => (m : ℝ) * AbelianHeightsNs314 w).support.Finite := h_supp_finite_hyp.subset (Function.support_mul_subset_right _ _)
  have h_supp_eq_hyp_40 : (fun w => (m : ℝ) * T w + m * AbelianHeightsNs314 w).support.Finite :=
    (h_le_hyp_7224.union h_abs_le_hyp_60).subset (Function.support_add _ _)
  have hsupp : (fun w => m * T w + m * AbelianHeightsNs314 w + WittSubspaceNs304 w).support.Finite :=
    (h_supp_eq_hyp_40.union h_supp_finite_hyp_10).subset (Function.support_add _ _)
  have hx : (fun i => z.val (f i)) ≠ 0 := fun h0 => h_step_hyp_7946 (congr_fun h0 0)
  refine ⟨aI, idealDef_142, (combinatorics_graph_prop_lem_1594 hx _ _ hsupp hinf hfin).trans ?_⟩
  have matrix_eq_lem_1888 : infPlaceFinPlaceDef_4 J combinatoricsGraphDef_338 aI idealDef_142 = ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w := by
    unfold infPlaceFinPlaceDef_4
    rw [h_step_hyp_60652]
    try congr!
  have hbc : Δ.primeSpectrumIdealNormIdealDef_4 artinGaloisDef_864 = ∑ᶠ w, AbelianHeightsNs314 w := by
    simp only [PolynomialRingsNs1372.primeSpectrumIdealNormIdealDef_4, h_step_hyp_16954, finsum_eq_if]
  have hsum : ∑ᶠ w, ((m : ℝ) * T w + m * AbelianHeightsNs314 w + WittSubspaceNs304 w) = m * ∑ᶠ w, T w + m * ∑ᶠ w, AbelianHeightsNs314 w + ∑ᶠ w, WittSubspaceNs304 w := by
    rw [finsum_add_distrib h_supp_eq_hyp_40 h_supp_finite_hyp_10, finsum_add_distrib h_le_hyp_7224 h_abs_le_hyp_60, mul_finsum, mul_finsum]
  have h_eq_hyp_1042 := fin_place_ideal_norm_ideal_le_lem_2 (F := F) L h_lt_hyp_258
  have h_sum_le_hyp_70 : ∑ᶠ w, WittSubspaceNs304 w ≤ K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log h_step_hyp_5316 := by
    simp only [h_step_hyp_45342]
    rw [finsum_add_distrib val_fld_2826 val_fld_1674, fin_place_finrank_eq_of_sum_lem_4 h_step_hyp_5316 h_lt_hyp_796]
    have : ∑ᶠ w : FinitePlace F, (if w (L : F) < 1 then K1 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
        K1 * ∑ᶠ (w : FinitePlace F) (_ : w (L : F) < 1), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
      rw [mul_finsum]
      refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      split_ifs <;> simp
    rw [this]
    have := mul_le_mul_of_nonneg_left h_eq_hyp_1042 h_le_hyp_456
    linarith
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_sum_hyp_260 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (m * Real.log (v (J (aI v))) + Real.log LinearRecurrenceNatNs8) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + Real.log LinearRecurrenceNatNs8 * finrank ℚ F := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, h_sum_hyp_260, matrix_eq_lem_1888, hbc]
  have e1 : (Real.log LinearRecurrenceNatNs8 + K1 * Real.log L + Real.log h_step_hyp_5316) * finrank ℚ F =
      Real.log LinearRecurrenceNatNs8 * finrank ℚ F + K1 * (finrank ℚ F * Real.log L) + finrank ℚ F * Real.log h_step_hyp_5316 := by ring
  have e2 : (m : ℝ) * (∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + ∑ᶠ w, T w) =
      m * ∑ v : InfinitePlace F, v.mult * Real.log (v (J (aI v))) + m * ∑ᶠ w, T w := mul_add _ _ _
  rw [e1, e2]
  linarith

end Arithmetic2.WittSubspaceNs904
