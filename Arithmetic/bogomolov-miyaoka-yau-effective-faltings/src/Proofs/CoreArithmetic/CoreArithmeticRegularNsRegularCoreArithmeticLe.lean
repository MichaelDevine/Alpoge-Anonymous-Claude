import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticRegularNs

open Arithmetic2.CoreArithmeticNs3662

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [MatrixLinearNs232 K L]

theorem core_arithmetic_le_lem_3048 (hL : LinearRecurrenceNs64) (Y : Frame K L) (P : Place K L) (hx : P.suppSumProdDef 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.val_eq_lem_308
  have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
  have h_val_ne_zero_hyp_18 := hL.val_fld_2682 K L Y P P.polynomial_rings_exists_lem_18 hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.suppSumProdDef 0 (Y.D P.polynomial_rings_exists_lem_18) := Or.inr (by omega)
  have h_witt_le_hyp : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.val_fld_568 K L P P.polynomial_rings_exists_lem_18 (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.val_fld_892 K L P _).mpr hDz) f hf
  have h_step_hyp_6196 : ∀ f, P.suppSumProdDef 0 f → P.suppSumProdDef 0 (Y.D f) := fun f hf =>
    (hL.val_fld_892 K L P _).mp (h_witt_le_hyp f ((hL.val_fld_892 K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have core_arithmetic_eq_lem_1284 : P.suppSumProdDef 1 t := P.matrix_linear_prop_lem_254 hL.val_fld_4816 hx
  have h_step_hyp_24056 : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => by rw [h, map_zero] at h_step_hyp_24056; exact zero_ne_one h_step_hyp_24056
  have h_step_hyp_30152 : 1 ≤ P.nat_deg_exists_lem t := core_arithmetic_eq_lem_1284.resolve_left matrix_linear_exists_lem_1318
  rcases h_step_hyp_30152.lt_or_eq with h2 | h1
  ·
    set w := t / P.polynomial_rings_exists_lem_18 with hw
    have hw0 : w ≠ 0 := div_ne_zero matrix_linear_exists_lem_1318 h_step_hyp_21172
    have hw1 : P.suppSumProdDef 1 w := Or.inr (by rw [hw, P.sum_prod_ne_zero_lem_10 hM matrix_linear_exists_lem_1318 h_step_hyp_21172, hz]; omega)
    have h_step_hyp_57022 : t = P.polynomial_rings_exists_lem_18 * w := by rw [hw]; field_simp
    have hsum : P.suppSumProdDef 1 (P.polynomial_rings_exists_lem_18 • Y.D w + w • Y.D P.polynomial_rings_exists_lem_18) := by
      refine hL.artinGaloisDef_482 K L P 1 _ _ ?_ ?_
      · simpa using P.matrix_linear_le_lem_176 hM (Or.inr hz.ge : P.suppSumProdDef 1 P.polynomial_rings_exists_lem_18) (h_step_hyp_6196 w (P.sum_mem_lem_1812 (by norm_num) hw1))
      · simpa using P.matrix_linear_le_lem_176 hM hw1 hDz
    rw [← Derivation.leibniz, ← h_step_hyp_57022, h_step_hyp_24056] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.artin_galois_eq_zero_lem_10 hM] at h
      omega
  ·
    have h := hL.val_fld_2682 K L Y P t h1.symm
    rw [h_step_hyp_24056, P.artin_galois_eq_zero_lem_10 hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem core_arithmetic_eq_lem_9774 (hA : IsLinIndepExistsPred14) (hE : MatrixLinearNs2546 i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_12012⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := h_step_hyp_12012 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem core_arithmetic_eq_lem_1360 (hL : LinearRecurrenceNs64) [MatrixLinearNs232 k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : Place k F) (P' : Place k' F')
    (h : ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) : X'.K P' = X.K P := by
  have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
  have hz' : P'.nat_deg_exists_lem (j P.polynomial_rings_exists_lem_18) = 1 := by rw [h, hz]
  rw [hL.val_fld_2682 k' F' X' P' _ hz', hL.val_fld_2682 k F X P _ hz, hD, h]

theorem core_arithmetic_eq_zero_lem_566 (hL : LinearRecurrenceNs64) (hA : IsLinIndepExistsPred14) (hE : MatrixLinearNs2546 i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : Place k' F')
    (h : ∀ f, P'.suppSumProdDef 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, h_val_hyp_196, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.val_eq_lem_308
  have h_step_hyp_58732 : ∀ P : Place k F, ∃ Q : Place k' F', (∀ f, Q.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) ∧
      ∀ Q' : Place k' F', (∀ f, Q'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) → Q' = Q := h_val_hyp_196
  choose φ hφ hu using h_step_hyp_58732
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply Place.matrix_linear_eq_lem_12806
    ext f
    have hf : P.nat_deg_exists_lem f = Q.nat_deg_exists_lem f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.val_fld_892 k F P f, hL.val_fld_892 k F Q f]
    simp only [Place.suppSumProdDef, hf]
  have hnon : ∀ Q : Place k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | matrix_linear_eq_lem_12664
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact core_arithmetic_le_lem_3048 hL X' Q (by rw [hx]; exact matrix_linear_eq_lem_12664 X.x)
  have val_fld_1804 : ∀ P, X'.K (φ P) = X.K P := fun P => core_arithmetic_eq_lem_1360 hL X X' hD P (φ P) (hφ P)
  set N : SchemesCurvesNs8 k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have val_fld_4070 : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, val_fld_1804]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have IsPolyCoeffNatDegLePred6 : N.deg_ne_lem = 0 := by
    rw [hN, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hL.val_fld_2456 k' F' X', hg, ← hL.val_fld_2456 k F X]
    unfold SchemesCurvesNs8.deg_ne_lem
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := IsPolyCoeffNatDegLePred6
  have h_step_hyp_62912 : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => val_fld_4070 Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
    rcases h P.polynomial_rings_exists_lem_18⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.artin_galois_eq_lem_9850 hM hp0, P.matrix_linear_exists_lem_1188 hL.val_fld_3306] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using h_step_hyp_62912 P'

end Ext

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticRegularNs

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Arithmetic2.CoreArithmeticNs3662 CoreArithmeticRegularNs

theorem core_arithmetic_eq_lem_17304 : IsPolynomialRingsEqPred1094 := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, h_finrank_le_hyp_46, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := core_arithmetic_eq_lem_9774 hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine h_finrank_le_hyp_46 (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [core_arithmetic_eq_lem_1360 hL X X' hD' P P' h]
  · simp [core_arithmetic_eq_zero_lem_566 hL hA hE X X' rfl hD' P' h]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
