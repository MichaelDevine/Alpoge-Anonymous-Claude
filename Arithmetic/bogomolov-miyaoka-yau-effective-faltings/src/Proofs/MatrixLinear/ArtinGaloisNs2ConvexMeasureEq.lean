import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical

namespace MatrixLinearNs2872

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem convex_measure_eq_zero_lem_314 {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, ArtinGaloisStruct12 W j ∈ W := fun j => by
    unfold ArtinGaloisStruct12
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have core_arithmetic_eq_lem_15176 : convex_measure_eq_lem_7024 Ω ν (ArtinGaloisStruct12 W) = convex_measure_eq_lem_7024 Ω ν' (ArtinGaloisStruct12 W) := by
    unfold convex_measure_eq_lem_7024
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, core_arithmetic_eq_lem_15176, sub_self]

theorem matrix_linear_le_of_submodule_lem_32 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (h_mem_hyp_2074 : Submodule.span Ω (Set.range η) = X.R 2 0) (h_step_hyp_2712 : MatrixLinearNs1310 b (IsAbsExistsPred188 X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (polynomial_rings_eq_lem_774 : IsAbsExistsPred188 X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← h_mem_hyp_2074, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [h_step_hyp_2712 c] at polynomial_rings_eq_lem_774
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans polynomial_rings_eq_lem_774) (hξ a j)

omit [Algebra L Ω] in
theorem matrix_linear_eq_zero_of_submodule_lem_46 {S : MatrixLinearNs2202 L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : ComplexAnalyticNs64 Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (h_mem_hyp_2074 : Submodule.span Ω (Set.range η) = X.R 2 0)
    (h_step_hyp_2712 : MatrixLinearNs1310 b (IsAbsExistsPred188 X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : sumDef_256 X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ IsAbsExistsPred282 X b M ∅ := fun j => by
    refine ⟨h_mem_hyp_2074 ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := h_step_hyp_2712 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ expDef_2 b (IsAbsExistsPred282 X b M ∅) v := by
    intro v core_arithmetic_eq_lem_15176 a
    have coeff_ne_zero_of_val_lem : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ IsAbsExistsPred282 X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := core_arithmetic_eq_lem_15176
      rw [← h_mem_hyp_2074, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf coeff_ne_zero_of_val_lem ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (matrix_linear_le_of_submodule_lem_32 X b η ξ h_mem_hyp_2074 h_step_hyp_2712 hξ (hq i).1 (hq i).2.1 a)
  unfold sumDef_256
  rw [convex_measure_eq_zero_lem_314 _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v core_arithmetic_eq_lem_15176 a)


theorem matrix_linear_prop_lem_896 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] {t : Ω} (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (X : Frame Ω F)
    (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : IsModel X b.1 M) (hn : S.convexMeasureDef_14 = ∅) : S.IsMatrixLinearIffPred42 := by
  have h_eq_hyp_3362 : ∀ β, S.matrix_linear_eq_lem_3368 β = β := fun β => by
    by_contra h
    have : β ∈ S.convexMeasureDef_14 := by
      unfold MatrixLinearNs2202.convexMeasureDef_14
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have IsPolyCoeffNatDegLePred6 := k.model.degree L Ω F t ht X b S M hM.pre
  have matrix_linear_le_lem_796 : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [h_eq_hyp_3362]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (matrix_linear_le_lem_796 j i) hj]
  have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem artin_galois_eq_zero_lem_8 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 Ω F] (P : Place Ω F) {a : F} (ha : P.suppSumProdDef 0 a) (n : ℕ) :
    P.suppSumProdDef 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.artin_galois_eq_lem_1500 hC.val_fld_270 (1 : Ω), ?_⟩
    simpa using P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 ih.1 ha, ?_⟩
    rw [P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ih.1 ha, ih.2]

theorem matrix_linear_eq_lem_9924 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 Ω F] (P : Place Ω F) {a : F} (ha : P.suppSumProdDef 0 a) :
    P.val (-a) = -P.val a := by
  apply P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
  have h := P.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (P.matrix_linear_prop_lem_254 hC.val_fld_4816 ha)
  rw [map_neg]
  convert h using 1
  ring


theorem matrix_linear_exists_lem_730 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] {t : Ω} (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (X : Frame Ω F)
    (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : IsModel X b.1 M) (hB : S.IsMatrixLinearIffPred42) (x : Place Ω F) :
    ∃ s ∈ X.R 3 0, IsAbsExistsPred188 X 3 b.1 s ≤ 1 ∧ x.suppSumProdDef 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨s, hs, hsn, h1⟩ := k.mvpolyPolyDef_784 L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.diff_deriv_sum_eq_lem_2, MatrixLinearNs86.coeff_eq_lem_6] at h1
  have matrix_linear_eq_lem_13028 : x.nat_deg_exists_lem x.polynomial_rings_exists_lem_18 = 1 := x.matrix_linear_exists_lem_1188 hC.val_fld_3306
  obtain ⟨hD, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 x matrix_linear_eq_lem_13028
  have h_step_hyp_21130 : x.nat_deg_exists_lem (M.gen X (M.sp x)) = X.K x := (k.form.forms L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.suppSumProdDef (-(3 * X.K x)) s := by simpa using (hC.val_fld_2362 Ω F _ s).1 hs x
  have core_arithmetic_eq_zero_lem_46 : x.suppSumProdDef 0 (s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hs0 (zpow_ne_zero _ hD), x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hD]
    have := hsx.resolve_left hs0
    omega
  have infPlaceFinPlaceDiscrDef : x.suppSumProdDef 0 (M.gen X (M.sp x) * X.D x.polynomial_rings_exists_lem_18) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.val_eq_lem_308 Ω F x _ _ hg0 hD, h_step_hyp_21130]
    omega
  have h_step_hyp_30152 : x.nat_deg_exists_lem (s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ) = 0
    · rw [hf', Place.artin_galois_eq_zero_lem_4]
    have hle : 0 ≤ x.nat_deg_exists_lem (s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ)) := core_arithmetic_eq_zero_lem_46.resolve_left hf'
    by_contra coeff_ne_zero_of_val_lem
    have hpos : 0 < x.nat_deg_exists_lem (s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm coeff_ne_zero_of_val_lem)
    simp only [Place.mvpoly_poly_tot_deg_exists_lem, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [Place.mvpoly_poly_tot_deg_exists_lem, h_step_hyp_30152] at h1
  simp only [sub_zero, Int.toNat_zero, Place.norm_exists_of_submodule_lem, h_step_hyp_30152, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.polynomial_rings_exists_lem_18) ^ 3 := by
    field_simp
  have hp := artin_galois_eq_zero_lem_8 hC x infPlaceFinPlaceDiscrDef 3
  rw [heq]
  refine ⟨by simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 core_arithmetic_eq_zero_lem_46 hp.1, ?_⟩
  rw [x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 core_arithmetic_eq_zero_lem_46 hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem matrix_linear_exists_lem_696 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] {t : Ω} (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (X : Frame Ω F)
    (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : IsModel X b.1 M) (hB : S.IsMatrixLinearIffPred42) (β : S.CoreArithmeticNs3758) :
    ∃ s ∈ X.R 3 0, IsAbsExistsPred188 X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨-, val_fld_2760, val_fld_6084, val_fld_4034, -⟩ := k.form.forms L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.core_arithmetic_le_of_exp_norm_lem β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := matrix_linear_exists_lem_730 k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have h_step_hyp_63322 : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.matrix_linear_eq_lem_3368 β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.convexMeasureDef_14 := by
          unfold MatrixLinearNs2202.convexMeasureDef_14
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.val_fld_974 L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : Place Ω F, P.suppSumProdDef (-(3 * X.K P)) s := fun P => by
    simpa using (hC.val_fld_2362 Ω F _ s).1 hs P
  have core_arithmetic_eq_lem_15176 : ∀ i, M.val_le_lem_110 X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold ComplexAnalyticNs64.val_le_lem_110 at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.val_le_lem_110 X 3 i s := rfl
      _ ≤ IsAbsExistsPred188 X 3 b.1 s := by
        rw [val_fld_4034 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.val_le_lem_110 X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.CoreArithmeticNs16 β := by
    refine ⟨fun x' hx' => ?_, core_arithmetic_eq_lem_15176 _ (val_fld_6084 β).1, core_arithmetic_eq_lem_15176 _ (val_fld_6084 β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.suppSumProdDef (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.artin_galois_eq_lem_18 hC.val_eq_lem_308 hg0, val_fld_2760 β x' hx']; push_cast; rfl)
    simpa using x'.matrix_linear_le_lem_176 hC.val_eq_lem_308 (hsx x') h3
  have matrix_linear_le_lem_796 : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases h_step_hyp_63322 with e | e
    · rw [e]; exact h1
    · rw [e, matrix_linear_eq_lem_9924 hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, matrix_linear_le_lem_796] at hlt
  exact lt_irrefl _ hlt


end MatrixLinearNs2872

open MatrixLinearNs2872 in
theorem matrix_linear_eq_lem_3174 : IsArtinGaloisEqPred1704 := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 ht
  have h_eq_hyp_8302 : ∀ (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}, IsModel E.X b.1 M → S.IsMatrixLinearIffPred42 →
      CoreArithmeticStruct400 E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, matrix_linear_exists_lem_696 k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.schemes_curves_eq_lem_248 L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, h_eq_hyp_8302 b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.val_fld_3582 L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ h1 (mvpolyPolySumDef_62.both _ _ h2 h3)) fun b ⟨hG, h_step_hyp_2712, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, h_eq_hyp_8302 b hM (matrix_linear_prop_lem_896 k ht hg E.X b hM hn), hn, ?_⟩
    have h_step_hyp_17228 : MatrixLinearNs1310 b.1 (IsAbsExistsPred188 E.X 2 b.1) η := by
      simpa [AbelianHeightsStateNs.ν, hCX] using h_step_hyp_2712
    rw [matrix_linear_eq_zero_of_submodule_lem_46 E.X b.1 M η ξ hE.span h_step_hyp_17228 fun a j => ?_]
    rw [← hE.forms]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end Arithmetic2.Parshin.ArtinGaloisNs2
