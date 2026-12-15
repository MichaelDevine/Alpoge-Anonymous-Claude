import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem matrix_linear_prop_lem_1320 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (hP : ArtinGaloisStruct334)
    {A : SchemesCurvesNs8 k F} {P : Place k F} {f : F} (hf : f ∈ matrixDef_200 k (A + Finsupp.single P 1)) :
    P.suppSumProdDef 0 (f * P.polynomial_rings_exists_lem_18 ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · exact Or.inl (by simp [core_arithmetic_eq_zero_lem_46])
  have ht := P.matrix_linear_ne_zero_lem_230 hP
  right
  rw [hM k F P _ _ core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ ht), P.artin_galois_eq_zero_lem_668 hM ht, P.matrix_linear_exists_lem_1188 hP]
  rcases h with h | h
  · exact absurd h core_arithmetic_eq_zero_lem_46
  · linarith

private theorem matrix_linear_mem_lem_1676 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (hP : ArtinGaloisStruct334)
    {A : SchemesCurvesNs8 k F} {P : Place k F} {f : F} (hf : f ∈ matrixDef_200 k (A + Finsupp.single P 1))
    (matrix_linear_le_lem_796 : P.suppSumProdDef 1 (f * P.polynomial_rings_exists_lem_18 ^ (A P + 1))) : f ∈ matrixDef_200 k A := by
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · rw [core_arithmetic_eq_zero_lem_46]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.matrix_linear_ne_zero_lem_230 hP
    right
    rcases matrix_linear_le_lem_796 with h | h
    · exact absurd h (mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ core_arithmetic_eq_zero_lem_46 (zpow_ne_zero _ ht), Q.artin_galois_eq_zero_lem_668 hM ht, Q.matrix_linear_exists_lem_1188 hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem submodule_le_lem_192 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (hC : ArtinGaloisStruct412) (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298) (A : SchemesCurvesNs8 k F) (P : Place k F) :
    ∃ g : F, matrixDef_200 k (A + Finsupp.single P 1) ≤ matrixDef_200 k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ matrixDef_200 k (A + Finsupp.single P 1), g ∉ matrixDef_200 k A
  · obtain ⟨g, h_ideal_mem_hyp_64, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.polynomial_rings_exists_lem_18 ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply matrix_linear_mem_lem_1676 hI hM hP h_ideal_mem_hyp_64
      simpa [h0] using P.matrix_linear_prop_lem_254 hV (matrix_linear_prop_lem_1320 hI hM hP h_ideal_mem_hyp_64)
    set c := P.val (f * P.polynomial_rings_exists_lem_18 ^ (A P + 1)) / P.val (g * P.polynomial_rings_exists_lem_18 ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ matrixDef_200 k A := by
      apply matrix_linear_mem_lem_1676 hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c h_ideal_mem_hyp_64))
      have hcb : c * P.val (g * P.polynomial_rings_exists_lem_18 ^ (A P + 1)) = P.val (f * P.polynomial_rings_exists_lem_18 ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.polynomial_rings_exists_lem_18 ^ (A P + 1) =
          (f * P.polynomial_rings_exists_lem_18 ^ (A P + 1) - algebraMap k F (P.val (f * P.polynomial_rings_exists_lem_18 ^ (A P + 1)))) -
            algebraMap k F c * (g * P.polynomial_rings_exists_lem_18 ^ (A P + 1) -
              algebraMap k F (P.val (g * P.polynomial_rings_exists_lem_18 ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.matrix_linear_eq_lem_4472 hM hA (P.matrix_linear_prop_lem_254 hV (matrix_linear_prop_lem_1320 hI hM hP hf)) ?_
      have h := P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (P.matrix_linear_prop_lem_254 hV (matrix_linear_prop_lem_1320 hI hM hP h_ideal_mem_hyp_64))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem finrank_le_lem_192 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298) (A : SchemesCurvesNs8 k F) (P : Place k F)
    [FiniteDimensional k (matrixDef_200 k A)] :
    FiniteDimensional k (matrixDef_200 k (A + Finsupp.single P 1)) ∧
      Module.finrank k (matrixDef_200 k (A + Finsupp.single P 1)) ≤ Module.finrank k (matrixDef_200 k A) + 1 := by
  obtain ⟨g, hg⟩ := submodule_le_lem_192 hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have h_mem_hyp_2074 : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (matrixDef_200 k (A + Finsupp.single P 1))
      ≤ Module.finrank k (matrixDef_200 k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (matrixDef_200 k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (matrixDef_200 k A) + 1 := by omega

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_1226 {D : SchemesCurvesNs8 k F} (hD : 0 ≤ D) : 0 ≤ D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_1134 {D : SchemesCurvesNs8 k F} (hD : 0 ≤ D)
    (IsPolyCoeffNatDegLePred6 : D.deg_ne_lem = 0) : D = 0 := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum at IsPolyCoeffNatDegLePred6
  have witt_subspace_eq_zero_lem_174 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp IsPolyCoeffNatDegLePred6
  ext P
  by_cases hP : P ∈ D.support
  · simpa using witt_subspace_eq_zero_lem_174 P hP
  · simpa using hP

omit [MatrixLinearNs232 k F] in
private theorem prime_le_lem_106 (P : Place k F) :
    SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (1 : ℤ) : SchemesCurvesNs8 k F) = 1 := by
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_single_index rfl]

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_le_lem_26 {A B : SchemesCurvesNs8 k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem finrank_le_lem_346 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298) (n : ℕ) :
    ∀ A B : SchemesCurvesNs8 k F, A ≤ B → (B - A).deg_ne_lem = n → FiniteDimensional k (matrixDef_200 k A) →
      FiniteDimensional k (matrixDef_200 k B) ∧
        (Module.finrank k (matrixDef_200 k B) : ℤ) ≤ Module.finrank k (matrixDef_200 k A) + n := by
  induction n with
  | zero =>
    intro A B hAB IsPolyCoeffNatDegLePred6 hfin
    have hBA : B - A = 0 :=
      matrix_linear_eq_zero_lem_1134 (matrix_linear_le_lem_26 hAB) (by simpa using IsPolyCoeffNatDegLePred6)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB IsPolyCoeffNatDegLePred6 hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra coeff_ne_zero_of_val_lem
      simp only [not_exists, not_lt] at coeff_ne_zero_of_val_lem
      exact hBA (le_antisymm (Finsupp.le_def.mpr coeff_ne_zero_of_val_lem) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have h_finrank_le_hyp_42 : (B - (A + Finsupp.single P 1)).deg_ne_lem = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, IsPolyCoeffNatDegLePred6, prime_le_lem_106]
      push_cast
      ring
    obtain ⟨h_prod_hyp_16, hrank⟩ := finrank_le_lem_192 hI hM hA hC hP hV A P
    obtain ⟨h_finite_hyp_64, h_step_hyp_37740⟩ := ih _ B hnext h_finrank_le_hyp_42 h_prod_hyp_16
    exact ⟨h_finite_hyp_64, by push_cast; omega⟩

theorem finrank_le_lem_248 : IsArtinGaloisEqPred1144 := by
  intro hI hM hA hC h_step_hyp_23996 hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
      (A B : SchemesCurvesNs8 k F), A ≤ B → FiniteDimensional k (matrixDef_200 k A) →
        FiniteDimensional k (matrixDef_200 k B) ∧
          (Module.finrank k (matrixDef_200 k B) : ℤ) ≤ Module.finrank k (matrixDef_200 k A) + (B - A).deg_ne_lem := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).deg_ne_lem := matrix_linear_eq_zero_lem_1226 (matrix_linear_le_lem_26 hAB)
    have h := finrank_le_lem_346 hI hM hA hC hP hV (B - A).deg_ne_lem.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : ArtinGaloisStruct182 := by
    intro k F _ _ _ _ E
    let D : SchemesCurvesNs8 k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have h_le_hyp_2940 : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : matrixDef_200 k (0 : SchemesCurvesNs8 k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (matrixDef_200 k (0 : SchemesCurvesNs8 k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (artin_galois_le_lem_3462 hI h_le_hyp_2940)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end Arithmetic2.CoreArithmeticNs3662
