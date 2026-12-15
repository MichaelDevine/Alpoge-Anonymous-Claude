import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace Span

theorem mvpoly_poly_tot_deg_iff_lem_10 {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem artin_galois_ne_zero_lem {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_and] at coeff_ne_zero_of_val_lem
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (coeff_ne_zero_of_val_lem i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_eq_zero_lem_4 {k K : Type} [Field k] [Field K] [Algebra k K] (P : Place k K) : P.nat_deg_exists_lem 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [Place.nat_deg_exists_lem, h0, hn]

theorem artin_galois_ne_zero_lem_278 {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (hC : LinearRecurrenceNs64)
    (Φ : Frame k K) (P : Place k K) {z : K} (hz : P.nat_deg_exists_lem z = 1) :
    Φ.D z ≠ 0 ∧ P.nat_deg_exists_lem (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.val_fld_2682 k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, artin_galois_eq_zero_lem_4] at hz
      exact absurd hz (by norm_num)
    · rw [hC.val_fld_270 k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.val_fld_2444 k K z hnc
  have hD := hC.val_fld_2134 k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem artin_galois_eq_lem_7216 : IsPolynomialRingsEqPred952 := by
  intro hK hLK h_step_hyp_18150 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : LinearRecurrenceNs64 := hK.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨-, -, -, h_step_hyp_7254, -, h_step_hyp_7594⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (matrixDef_200 Ω (log_height_le_lem_26 M G)) := hC.val_fld_3990 Ω F (log_height_le_lem_26 M G)
  obtain ⟨r, e, h_mem_hyp_2074, h_step_hyp_2712⟩ := h_step_hyp_7594 (matrixDef_200 Ω (log_height_le_lem_26 M G)) inferInstance
  have he : ∀ k, e k ∈ IsAbsMemPred10 M G := fun k => by
    rw [h_step_hyp_7254]
    refine ⟨by rw [← h_mem_hyp_2074]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := h_step_hyp_2712 fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have h_step_hyp_40776 : ∀ φ ∈ IsAbsMemPred10 M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [h_step_hyp_7254] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [h_mem_hyp_2074]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := h_step_hyp_2712 c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have h_eq_hyp_4822 := hLK.core_arithmetic_eq_lem_17060 L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, h_step_hyp_49330, -, h_step_hyp_18912⟩ := hR β
  have hO : ∀ f ∈ IsAbsMemPred10 M G, f / G β ∈ M.CoreArithmeticNs16 β := fun f hf => hf β
  have matrixLinearDef_1018 : ∀ a ∈ M.CoreArithmeticNs16 β, M.ev β a ≠ 0 → (IsArtinGaloisIffPred16 M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((h_step_hyp_18912 a ha).2.2.2).1 h
    exact (Span.mvpoly_poly_tot_deg_iff_lem_10 _ (h_step_hyp_18912 a ha).1).1 ⟨h0, (h_step_hyp_18912 a⁻¹ hi).1⟩
  have h_mem_hyp_612 : ∀ a ∈ M.CoreArithmeticNs16 β, (IsArtinGaloisIffPred16 M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.CoreArithmeticNs16 β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.mvpoly_poly_tot_deg_iff_lem_10 _ (h_step_hyp_18912 a ha).1).2 h
    exact ⟨h0, (h_step_hyp_18912 a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (h_eq_hyp_4822 β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, h_step_hyp_24750⟩ := h_step_hyp_40776 φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← h_step_hyp_24750, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have h_mem_hyp_892 := matrixLinearDef_1018 _ (hO φ hφ) (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact one_ne_zero)
  rw [hsum] at h_mem_hyp_892
  obtain ⟨k, -, hk⟩ := Span.artin_galois_ne_zero_lem (IsArtinGaloisIffPred16 M β) Finset.univ _ _ (fun j _ => h_step_hyp_49330 _ (hc j))
    (fun j _ => (h_step_hyp_18912 _ (hO _ (he j))).1) h_mem_hyp_892
  obtain ⟨core_arithmetic_exists_lem_758, h_step_hyp_40180⟩ := h_mem_hyp_612 _ (hO _ (he k)) hk
  have h_le_hyp_12408 : e k ≠ 0 := (div_ne_zero_iff.1 core_arithmetic_exists_lem_758).1
  rw [inv_div] at h_step_hyp_40180
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), h_le_hyp_12408, h_step_hyp_40180, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have h_mem_hyp_90 : ∀ x ∈ M.CoreArithmeticNs16 β, ∀ y ∈ M.CoreArithmeticNs16 β, x * y ∈ M.CoreArithmeticNs16 β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have h_step_hyp_33722 : ∀ f ∈ IsAbsMemPred10 M G, f / e k ∈ M.CoreArithmeticNs16 β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact h_mem_hyp_90 _ (hO f hf) _ h_step_hyp_40180
  have h_witt_le_hyp : ∀ o ∈ M.CoreArithmeticNs16 β, M.gen X β * X.D o ∈ M.CoreArithmeticNs16 β := fun o ho =>
    (((h_step_hyp_18150 L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, h_step_hyp_30152, -⟩ := (h_eq_hyp_4822 β).2 hd
  obtain ⟨c₂, hc₂, h_step_hyp_61886⟩ := h_step_hyp_40776 φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.CoreArithmeticNs16 β := h_step_hyp_33722 _ hφ₂
  have h_ideal_mem_hyp_32 : M.gen X β * X.D (φ₂ / e k) ∈ M.CoreArithmeticNs16 β := h_witt_le_hyp _ hψ
  have hw : (IsArtinGaloisIffPred16 M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.toCoreArithmeticNs1792
    have coreArithmeticDef_1500 := hM.par β
    obtain ⟨-, h_step_hyp_8710, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have h_step_hyp_11082 := ((hK.loc.val_fld_4610 L Ω F t hB X b).1 _ _ h_step_hyp_8710).2
    have hrd := hK.loc.val_fld_5176 L Ω F t hB X b S M hM
    have IsSumExistsPred28 : ∀ a ∈ M.CoreArithmeticNs16 β, β.2.suppSumProdDef 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (h_step_hyp_18912 a ha).1).2
    have h_step_hyp_48176 : M.red β.1 1 = 1 := by simpa using hV.val_iff_lem_208 β.1 1
    have hu : e k / G β ∈ M.CoreArithmeticNs16 β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.zmod_le_lem_74 _ _ _ h_step_hyp_40180.2.1 hu.2.1, h1, h_step_hyp_48176]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have h_step_hyp_4112 : β.2.nat_deg_exists_lem (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.val_eq_lem_308 L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.nat_deg_exists_lem (1 : S.K β.1) = 0 := by
        simpa using hC.val_fld_270 L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (IsSumExistsPred28 _ h_step_hyp_40180).resolve_left hx0
      have h4 := (IsSumExistsPred28 _ hu).resolve_left hy0
      omega
    have h_ne_zero_hyp_34 : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.artin_galois_eq_zero_lem_4] at h_step_hyp_30152
      exact absurd h_step_hyp_30152 (by norm_num)
    have h_step_hyp_41458 : β.2.nat_deg_exists_lem (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.zmod_le_lem_74 _ _ _ (hO _ hφ₂).2.1 h_step_hyp_40180.2.1, hC.val_eq_lem_308 L (S.K β.1) β.2 _ _ h_ne_zero_hyp_34 hx0, h_step_hyp_30152,
        h_step_hyp_4112, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (h_step_hyp_11082 _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (h_step_hyp_11082 _).trans coreArithmeticDef_1500.1.2.1
    have h_le_hyp_3174 : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [ComplexAnalyticNs64.norm_le_lem_972] using hrd β.1 _ hψ.2.1
    have h_step_hyp_18696 : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [ComplexAnalyticNs64.norm_le_lem_972] using hrd β.1 _ coreArithmeticDef_1500.1.2.1
    obtain ⟨h_step_hyp_27670, h_det_eq_hyp_20⟩ := Span.artin_galois_ne_zero_lem_278 hC (S.X β.1) β.2 h_step_hyp_41458
    obtain ⟨h_le_hyp_12130, h_step_hyp_15138⟩ := Span.artin_galois_ne_zero_lem_278 hC (S.X β.1) β.2 coreArithmeticDef_1500.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => h_le_hyp_12130 (by
      rw [← h_step_hyp_18696, h, zero_div]
      exact (hV.core_arithmetic_eq_zero_lem_196 _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [ComplexAnalyticNs64.gen, hβ]
    have h_eq_hyp_822 : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have h_step_hyp_26672 : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← h_le_hyp_3174, ← h_step_hyp_18696, h_eq_hyp_822]
      exact hV.zmod_le_lem_74 _ _ _ h_ideal_mem_hyp_32.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => h_step_hyp_27670 (by rw [h_step_hyp_26672, h, zero_mul])
    have h_step_hyp_37850 : β.2.nat_deg_exists_lem (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.val_eq_lem_308 L (S.K β.1) β.2 _ _ hw0 h_le_hyp_12130
      rw [← h_step_hyp_26672] at h1
      omega
    refine matrixLinearDef_1018 _ h_ideal_mem_hyp_32 fun h0 => ?_
    have h1 := hC.val_fld_4816 L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have h_log_sum_mem_hyp_2 : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← h_step_hyp_61886, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [h_log_sum_mem_hyp_2] at hw
  obtain ⟨j, -, hj⟩ := Span.artin_galois_ne_zero_lem (IsArtinGaloisIffPred16 M β) Finset.univ _ _ (fun j _ => h_step_hyp_49330 _ (hc₂ j))
    (fun j _ => (h_step_hyp_18912 _ (h_witt_le_hyp _ (h_step_hyp_33722 _ (he j)))).1) hw
  obtain ⟨hj0, h_step_hyp_49746⟩ := h_mem_hyp_612 _ (h_witt_le_hyp _ (h_step_hyp_33722 _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    h_witt_le_hyp _ (h_step_hyp_33722 _ (he j)), h_step_hyp_49746⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
