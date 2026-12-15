import Proofs.CoreArithmetic.CoreArithmeticLocalNsLocalCoreArithmeticNe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticLocalNs

open Arithmetic2.CoreArithmeticNs3662

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F']

omit [MatrixLinearNs232 k F] in
theorem artin_galois_iff_lem_648 (j : F →+* F') (P : Place k F) (P' : Place k' F')
    (hP : ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) (n : ℤ) (f : F) : P'.suppSumProdDef n (j f) ↔ P.suppSumProdDef n f := by
  unfold Place.suppSumProdDef
  rw [hP, map_eq_zero_iff j j.injective]

theorem artin_galois_eq_lem_2704 [MatrixLinearNs232 k' F'] (hL : LinearRecurrenceNs64) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : Place k F) (P' : Place k' F')
    (hP : ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) {z : F} (hz : P.nat_deg_exists_lem z = 1) (f : F) (l : ℤ) :
    P'.mvpoly_poly_tot_deg_exists_lem (j z) l (j f) = i (P.mvpoly_poly_tot_deg_exists_lem z l f) := by
  by_cases hl : l < P.nat_deg_exists_lem f
  · have hl' : l < P'.nat_deg_exists_lem (j f) := by rwa [hP]
    simp [Place.mvpoly_poly_tot_deg_exists_lem, hl, hl']
  have hz' : P'.nat_deg_exists_lem (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (sum_mem_lem_270 P hz f ((l - P.nat_deg_exists_lem f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (artin_galois_iff_lem_648 j P P' hP 0 _).mpr (core_arithmetic_prop_lem_1486 hL P hz f ((l - P.nat_deg_exists_lem f).toNat + 1))
  exact (hL.val_fld_2580 k' F' P' (j z) (j f) _ (P.nat_deg_exists_lem f) _ (fun l => i (P.mvpoly_poly_tot_deg_exists_lem z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem artin_galois_eq_lem_9090 (hL : LinearRecurrenceNs64) (hA : IsLinIndepExistsPred14) (hB : IsPolynomialRingsExistsPred392) : IsPolynomialRingsIffPred46 := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨h_mem_hyp_2336, -, -, -, matrix_linear_eq_lem_8968, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : Place k' F', (∀ f, P'.suppSumProdDef 0 (j f)) → ∀ z, P'.nat_deg_exists_lem z = 1 → P'.suppSumProdDef 0 (a' z) := by
    intro P' hP' z hz
    refine core_arithmetic_prop_lem_3664 hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.val_fld_892 k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.val_fld_892 k' F' P' _).mpr (hP' g)
      · exact P'.prop_fld_770
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases matrix_linear_eq_lem_8968 P' with ⟨P, hP⟩ | hg
    · have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
      have hz' : P'.nat_deg_exists_lem (j P.polynomial_rings_exists_lem_18) = 1 := by rw [hP, hz]
      have h1 : P'.suppSumProdDef 0 (a' (j P.polynomial_rings_exists_lem_18)) := by
        rw [hc]
        exact (artin_galois_iff_lem_648 j P P' hP 0 _).mpr (hF P)
      exact polynomial_rings_prop_lem_2038 hL P' d' a' hl' hz' (P'.matrix_linear_exists_lem_1188 hL.val_fld_3306) h1
    · exact hgen P' hg _ (P'.matrix_linear_exists_lem_1188 hL.val_fld_3306)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.nat_deg_exists_lem (j P.polynomial_rings_exists_lem_18) = 1 := by rw [hP', P.matrix_linear_exists_lem_1188 hL.val_fld_3306]
    have h1 := polynomial_rings_prop_lem_2038 hL P' d' a' hl' (P'.matrix_linear_exists_lem_1188 hL.val_fld_3306) hz' (hF' P')
    rw [hc] at h1
    exact (artin_galois_iff_lem_648 j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', h_step_hyp_27502, hR''⟩ := hB k F k' F' i j hE X
  have h_step_hyp_30444 : X' = X'' := by
    have hD := hL.val_fld_2134 k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst h_step_hyp_30444
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : Place k F → Place k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.nat_deg_exists_lem f = Q.nat_deg_exists_lem f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply Place.matrix_linear_eq_lem_12806
    ext f
    rw [hL.val_fld_892 k F P f, hL.val_fld_892 k F Q f]
    unfold Place.suppSumProdDef
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : Place k' F' => X'.tensor_liouville_le_lem_2 P' (j q * a' P'.polynomial_rings_exists_lem_18 / X'.D P'.polynomial_rings_exists_lem_18)),
      P' ∈ Set.range φ := by
    intro P' coeff_ne_zero_of_val_lem
    rcases matrix_linear_eq_lem_8968 P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (core_arithmetic_eq_zero_lem_50 hL X' a' hq' P' (P'.matrix_linear_exists_lem_1188 hL.val_fld_3306)
        (hgen P' hg _ (P'.matrix_linear_exists_lem_1188 hL.val_fld_3306))) coeff_ne_zero_of_val_lem
  have h_abs_hyp_36 : ∀ P : Place k F, X'.tensor_liouville_le_lem_2 (φ P) (j q * a' (φ P).polynomial_rings_exists_lem_18 / X'.D (φ P).polynomial_rings_exists_lem_18) =
      i (X.tensor_liouville_le_lem_2 P (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18)) := by
    intro P
    have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
    have hw : (φ P).nat_deg_exists_lem (j P.polynomial_rings_exists_lem_18) = 1 := by rw [hφ, hz]
    have hz' := (φ P).matrix_linear_exists_lem_1188 hL.val_fld_3306
    rw [core_arithmetic_eq_lem_13716 hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.tensor_liouville_le_lem_2
    rw [hL.val_fld_1764 k' F' X' (φ P) _ _ _ hz' hw, hc, h_step_hyp_27502, ← map_mul, ← map_div₀, ← map_div₀]
    exact artin_galois_eq_lem_2704 hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold sumDef_80
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr h_abs_hyp_36]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticLocalNs

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

theorem artin_galois_eq_lem_8584 : IsPolynomialRingsEqPred1268 := fun hL hA hB => CoreArithmeticLocalNs.artin_galois_eq_lem_9090 hL hA hB

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
