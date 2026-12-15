import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.CoreArithmetic.LocDone

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662 Val Loc
open scoped NNReal Classical

namespace MatrixLinearNs550

variable {k : Type} [Field k] (v : Valuation k ℝ≥0) {r : ℕ}

theorem norm_le_lem_688 {a w : Fin r → k} {s : ℝ≥0} (ha : ∀ j, v (a j) ≤ 1) (hw : ∀ j, v (w j) ≤ s) :
    v (∑ j, a j * w j) ≤ s :=
  v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (ha j) (hw j)).trans (one_mul s).le

theorem matrix_linear_eq_lem_192 (w : Fin r → k) (c : k) (hc : v c ≤ 1) (hw : ∀ j, v (w j) ≤ 1) :
    ∃ δ : Matrix (Fin r) (Fin r) k, (∀ i j, v (δ i j) ≤ 1) ∧ v c ≤ v δ.det ∧ ∀ i, v (∑ j, δ i j * w j) ≤ v c := by
  have one (i j : Fin r) : v ((1 : Matrix (Fin r) (Fin r) k) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases h : ∀ j, w j = 0
  · exact ⟨1, one, by simpa using hc, fun i => by simp [h]⟩
  obtain ⟨j₁, h₁⟩ := not_forall.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (w j)) ⟨j₁, Finset.mem_univ _⟩
  have m0 : v (w m) ≠ 0 := fun e => h₁ (v.zero_iff.mp (le_zero_iff.mp (e ▸ hm j₁ (Finset.mem_univ _))))
  have m1 : w m ≠ 0 := v.ne_zero_iff.mp m0
  refine ⟨Matrix.updateCol 1 m fun i => if i = m then c else -(w i / w m), fun i j => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hc
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) zero_le
    · exact one i j
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Matrix.updateCol_self,
      Finset.sum_congr rfl (g := fun j => if i = j then w j else 0) fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq]
    by_cases e : i = m
    · subst e
      simpa using mul_le_of_le_one_right zero_le (hw i)
    · simp [e, m1]

theorem kernel {ι : Type} (E : Finset ι) (w : ι → Fin r → k) (c : ι → k) (hc : ∀ β ∈ E, v (c β) ≤ 1)
    (hw : ∀ β ∈ E, ∀ j, v (w β j) ≤ 1) : ∃ γ : Matrix (Fin r) (Fin r) k, (∀ i j, v (γ i j) ≤ 1) ∧
      ∏ β ∈ E, v (c β) ≤ v γ.det ∧ ∀ β ∈ E, ∀ i, v (∑ j, γ i j * w β j) ≤ v (c β) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨δ, h1, h2, -⟩ := matrix_linear_eq_lem_192 v (0 : Fin r → k) 1 (by simp) (by simp)
    exact ⟨δ, h1, by simpa using h2, by simp⟩
  | insert β E hβ ih =>
    obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := ih (fun a h => hc a (Finset.mem_insert_of_mem h))
      fun a h => hw a (Finset.mem_insert_of_mem h)
    obtain ⟨δ, d1, d2, d3⟩ := matrix_linear_eq_lem_192 v (fun i => ∑ j, γ i j * w β j) (c β) (hc β (Finset.mem_insert_self ..))
      fun i => norm_le_lem_688 v (g1 i) (hw β (Finset.mem_insert_self ..))
    have e (a i) : ∑ j, (δ * γ) i j * w a j = ∑ l, δ i l * ∑ j, γ l j * w a j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨δ * γ, fun i j => norm_le_lem_688 v (d1 i) fun l => g1 l j, ?_, fun a ha i => ?_⟩
    · rw [Finset.prod_insert hβ, Matrix.det_mul, map_mul]
      exact mul_le_mul' d2 g2
    · rw [e]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact d3 i
      · exact norm_le_lem_688 v (d1 i) (coreArithmeticDef_2204 a ha)

theorem sum_le_lem_854 {L : Type} [Field L] (S : MatrixLinearNs2202 L) (hS : S.IsMatrixLinearIffPred42) (f : S.CoreArithmeticNs3758 → ℝ)
    (hf : ∀ β ∈ S.convexMeasureDef_14, 0 < f β ∧ f (S.matrix_linear_eq_lem_3368 β) = f β) (E : Finset S.CoreArithmeticNs3758) (hE : E ⊆ S.coreArithmeticDef_324) :
    ∑ β ∈ E, f β ≤ (∑ β ∈ S.convexMeasureDef_14, f β) / 2 := by
  have h1 (β) (h : β ∈ E) : β ∈ S.convexMeasureDef_14 ∧ 0 < S.d β.1 := Finset.mem_filter.mp (hE h)
  have hd : Disjoint E (E.image S.matrix_linear_eq_lem_3368) := Finset.disjoint_left.mpr fun β h h' => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h'
    exact (h1 γ hγ).2.ne' ((hS.2 γ (h1 γ hγ).1).mpr (h1 _ h).2)
  have h2 : ∑ β ∈ E ∪ E.image S.matrix_linear_eq_lem_3368, f β ≤ ∑ β ∈ S.convexMeasureDef_14, f β := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun β h => ?_) fun β h _ => (hf β h).1.le
    rcases Finset.mem_union.mp h with h | h
    · exact (h1 β h).1
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
      exact S.artin_galois_ne_zero_lem_92.mpr (h1 γ hγ).1
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => S.inj_bij_eq_lem_2 h,
    Finset.sum_congr rfl (f := fun β => f (S.matrix_linear_eq_lem_3368 β)) fun β h => (hf β (h1 β h).1).2] at h2
  linarith

theorem ideal_exists_of_prime_lem (T : PolynomialRingsNs54) (hb : WittSubspaceNormsNs4) (hm : ArtinGaloisNs2264) (hs : CoreArithmeticNs1004) (hp : Span) : WittSubspaceNs16 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C b r e η hη he hon
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t hB C.X b hg (η / (2 * r + 1)) (by positivity)
  have hn (β) (h : β ∈ E) : β ∈ S.convexMeasureDef_14 := (Finset.mem_filter.mp (hE.det_eq_lem_278.1 h)).1
  have hball (a : Fin r → Ω) (ha : ∀ j, b.1 (a j) ≤ 1) : ∑ j, a j • e j ∈ core_arithmetic_mem_lem_4 C.X b.1 32 :=
    ⟨he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      (hon a).trans_le (Finset.sup_le fun j _ => ha j)⟩
  have hO := (hb L Ω F t hB C.X b S M hM.pre 32).1
  have hlen (β) (h : β ∈ S.convexMeasureDef_14) : 0 < M.mvpolyPolySuppDef β ∧ M.mvpolyPolySuppDef (S.matrix_linear_eq_lem_3368 β) = M.mvpolyPolySuppDef β :=
    (T.loc.coord L Ω F t hB C.X b S M hM.pre β).2.2.2 h
  choose! l _ hl using hm L Ω F t hB C.X b S M hM.pre
  choose c hc using fun β : S.CoreArithmeticNs3758 => hM.group (S.matrix_linear_eq_lem_3368 β).1 (M.par β)
  have c0 (β) (h : β ∈ E) : b.1 (c β) ≠ 0 := fun e => by
    have := (hlen β (hn β h)).1
    rw [ComplexAnalyticNs64.mvpolyPolySuppDef, hc, e] at this
    simp [matrixLinearDef_900] at this
  obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := kernel b.1 E (fun β j => l β (e j * M.gen C.X β ^ 32)) c
    (fun β _ => hc β ▸ (hM.par β).1.2.2) fun β h j => by
      have h1 : e j ∈ core_arithmetic_mem_lem_4 C.X b.1 32 := by
        simpa [Pi.single_apply] using hball (Pi.single j 1) fun i => by
          rw [Pi.single_apply]
          split_ifs <;> simp
      have h2 := (hl β (hn β h) _ ((hO _).mp h1 β)).1
      have h3 := b.1.map_add_le h2.le (b.artin_galois_exists_lem_4 (M.ev β (e j * M.gen C.X β ^ 32)))
      rwa [sub_add_cancel] at h3
  have p0 : ∏ β ∈ E, b.1 (c β) ≠ 0 := Finset.prod_ne_zero_iff.mpr c0
  have h_det_ne_zero_hyp_26 : b.1 γ.det ≠ 0 := fun e => p0 (le_zero_iff.mp (e ▸ g2))
  have core_arithmetic_ne_zero_lem_264 : b.1 μ ≠ 0 := b.1.ne_zero_iff.mpr hE.small.1
  refine ⟨μ ^ 2 • γ, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hE.small.1)) (b.1.ne_zero_iff.mp h_det_ne_zero_hyp_26)
  · have h1 : matrixLinearDef_900 (b.1 γ.det) ≤ ∑ β ∈ E, M.mvpolyPolySuppDef β := by
      refine (log_sum_prod_ne_zero_lem (pos_iff_ne_zero.mpr p0) g2).trans_eq ?_
      rw [sum_prod_mem_lem_42 _ _ c0]
      exact Finset.sum_congr rfl fun β _ => by rw [ComplexAnalyticNs64.mvpolyPolySuppDef, hc]
    have h2 := sum_le_lem_854 S hE.val_fld_652 M.mvpolyPolySuppDef hlen E hE.det_eq_lem_278.1
    have h3 : 0 < matrixLinearDef_900 (b.1 μ) := (log_iff_lem_10 core_arithmetic_ne_zero_lem_264).mpr hE.small.2
    rw [le_div_iff₀ (by positivity)] at hμ
    rw [Matrix.det_smul, map_mul, map_pow, map_pow, artin_galois_le_lem_1172 (pow_ne_zero _ (pow_ne_zero _ core_arithmetic_ne_zero_lem_264)) h_det_ne_zero_hyp_26, card_eq_lem_550, card_eq_lem_550,
      (T.matrix_linear_eq_lem_7804.val_fld_3044 L Ω F t hB hg C).2.1 b S M hM hE.val_fld_652, ComplexAnalyticNs64.matrix_linear_eq_lem_60, Fintype.card_fin]
    push_cast
    nlinarith
  · have := hp L Ω F t hB hg C.X b S M hM E μ hE _ (hball (γ i) (g1 i)) fun β h => by
      refine (hl β (hn β h) _ ((hO _).mp (hball (γ i) (g1 i)) β)).2.mpr ?_
      rw [hc, Finset.sum_mul, map_sum]
      simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using coreArithmeticDef_2204 β h i
    simpa only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul] using this

end MatrixLinearNs550

theorem index (T : PolynomialRingsNs54) : WittSubspaceNs16 :=
  have abs_iff_lem_210 := core_arithmetic_eq_lem_10390 T
  have ideal := mvpolyPolyIdealDef_162 T
  have h_step_hyp_20304 := core_arithmetic_eq_lem_24074 T abs_iff_lem_210 ideal (core_arithmetic_eq_lem_17184 T ideal) (core_arithmetic_eq_lem_7496 T)
  have h_step_hyp_50118 := combinatorics_graph_eq_lem_3714 T
  have h_step_hyp_13600 := matrix_linear_eq_lem_3624 T
  have matrixLinearDef_1598 := core_arithmetic_eq_lem_16984 T h_step_hyp_50118 h_step_hyp_13600 (combinatorics_graph_eq_lem_146 T h_step_hyp_50118 h_step_hyp_13600)
  have coreArithmeticDef_1768 := core_arithmetic_eq_lem_9842 T abs_iff_lem_210 ideal (core_arithmetic_eq_lem_11744 T ideal) (core_arithmetic_eq_lem_14206 T abs_iff_lem_210 ideal)
  have pick := core_arithmetic_eq_lem_18016 T abs_iff_lem_210 h_step_hyp_20304 (core_arithmetic_eq_lem_2004 T ArtinGaloisNs1994 abs_iff_lem_210 ideal h_step_hyp_20304 matrixLinearDef_1598)
  MatrixLinearNs550.ideal_exists_of_prime_lem T abs_iff_lem_210 (matrix_linear_eq_lem_3810 T ideal) (core_arithmetic_eq_lem_1364 T (core_arithmetic_eq_lem_1428 T) (core_arithmetic_eq_lem_17156 T (combinatorics_graph_iff_lem_62 T.loc.skel)))
    (artin_galois_eq_lem_9884 T abs_iff_lem_210 ideal pick (matrix_linear_eq_lem_10772 T abs_iff_lem_210 ideal coreArithmeticDef_1768) (core_arithmetic_exists_lem_640 T abs_iff_lem_210 ideal))

end Arithmetic2.Parshin.AbelianHeightsNs112
