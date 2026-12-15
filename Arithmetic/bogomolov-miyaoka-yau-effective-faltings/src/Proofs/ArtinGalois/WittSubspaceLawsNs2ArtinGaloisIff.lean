import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs856

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

theorem artin_galois_iff_lem_208 (hM : ArtinGaloisStruct316) (hR : ArtinGaloisStruct296) (Q : Place k K) {a : K} (ha : a ≠ 0) :
    Q.suppSumProdDef 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.matrix_linear_iff_lem_570 ha, Q.matrix_linear_iff_lem_570 ha, Q.matrix_linear_iff_lem_570 (inv_ne_zero ha),
    Q.artin_galois_eq_lem_9850 hM ha]
  omega

theorem prod_mem_lem_92 (hM : ArtinGaloisStruct316) (Q : Place k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.suppSumProdDef 0 (f i)) : Q.suppSumProdDef 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.artin_galois_eq_zero_lem_10 hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.matrix_linear_le_lem_176 hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem abs_eq_lem_1306 (hM : ArtinGaloisStruct316) (Q : Place k K) {n : ℤ} {a : K} (ha : Q.suppSumProdDef n a) (m : ℕ) :
    Q.suppSumProdDef (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.artin_galois_eq_zero_lem_10 hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.matrix_linear_le_lem_176 hM ih ha
    convert this using 1
    push_cast
    ring

theorem artin_galois_prop_lem_3116 (hM : ArtinGaloisStruct316) (Q : Place k K) {a : K} (ha : Q.suppSumProdDef 1 a) {m : ℕ} (hm : 0 < m) :
    Q.suppSumProdDef 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.sum_mem_lem_1812 (by linarith) (abs_eq_lem_1306 hM Q ha m)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_26 (IsConvexMeasureExistsPred82 : AbsStruct76) (hD : ArtinGaloisStruct318) (hP : FinrankStruct102) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : Place k K, Q.suppSumProdDef 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : Place k K, Q.nat_deg_exists_lem a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.matrix_linear_iff_lem_570 ha0).2 (by omega)⟩
  obtain ⟨hfin, h_step_hyp_59630⟩ := hP k K a ha
  have IsPolyCoeffNatDegLePred6 := hD k K a ha0
  have h1 : (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k a).artinGaloisDef_748 = -(CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k a).deg_ne_lem := by
    unfold CoreArithmeticNs3662.SchemesCurvesNs8.artinGaloisDef_748 CoreArithmeticNs3662.SchemesCurvesNs8.deg_ne_lem
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [supp_eq_lem IsConvexMeasureExistsPred82 ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem artin_galois_prop_lem_768 (hC : LinearRecurrenceNs64) (hV : Val.CoreArithmeticNs134) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : MatrixLinearNs118 X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : Place k K) (hy : y.suppSumProdDef 1 (X.x - algebraMap k K (b l))) : y.suppSumProdDef 1 (φ * derivDef_8 X b ^ w) := by
  obtain ⟨matrix_linear_mem_lem_1702, -, -, -, hO⟩ := hV.coreArithmeticDef_992 k K X s b hB
  obtain ⟨-, -, hK, -, h_ne_hyp_92⟩ := (hO y).2 (b l) hy
  have h_step_hyp_10300 := (hC.val_fld_2362 k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h_step_hyp_10300
  rw [hK] at h_step_hyp_10300
  have coeff_ne_zero_of_val_lem : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply matrix_linear_mem_lem_1702
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.nat_deg_exists_lem (X.x - algebraMap k K (b l)) := (y.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).1 hy
  have h_step_hyp_28732 : derivDef_8 X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.suppSumProdDef (y.nat_deg_exists_lem (X.x - algebraMap k K (b l))) (derivDef_8 X b) := by
    rw [h_step_hyp_28732]
    have := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Or.inr le_rfl : y.suppSumProdDef (y.nat_deg_exists_lem (X.x - algebraMap k K (b l))) _)
      (prod_mem_lem_92 hC.val_eq_lem_308 y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (h_ne_hyp_92 (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 h_step_hyp_10300 (abs_eq_lem_1306 hC.val_eq_lem_308 y hd w)
  refine y.sum_mem_lem_1812 ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have h_eq_hyp_6194 : -((w : ℤ) * (y.nat_deg_exists_lem (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.nat_deg_exists_lem (X.x - algebraMap k K (b l)) = w := by ring
  omega

end ArtinGaloisNs856

theorem ArtinGaloisNs856 : IsWittSubspaceEqPred110 := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨matrix_linear_mem_lem_1702, hfd, -, -, -⟩ := hV.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K := hfd
  have h_step_hyp_37198 : IntermediateField.adjoin ArtinGaloisStruct462 {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin ArtinGaloisStruct462 {X.x} :=
      IntermediateField.mem_adjoin_simple_self ArtinGaloisStruct462 X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact matrix_linear_mem_lem_1702 (hc ▸ isAlgebraic_algebraMap c)
  have : MatrixLinearNs232 ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) :=
    (hC.val_fld_4124 ArtinGaloisStruct462 K _ h_step_hyp_37198).1
  have ha0 : ∀ c : ArtinGaloisStruct462, X.x - algebraMap ArtinGaloisStruct462 K (b l) ≠ algebraMap ArtinGaloisStruct462 K c := by
    intro c hc
    apply matrix_linear_mem_lem_1702
    have : X.x = algebraMap ArtinGaloisStruct462 K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap ArtinGaloisStruct462 K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := ArtinGaloisNs856.polynomial_rings_ne_zero_of_mvpoly_poly_lem_26 hC.val_fld_6160 hC.val_fld_6542 hC.artinGaloisDef_748 ha0
  let g := IntermediateField.AdjoinSimple.gen ArtinGaloisStruct462 X.x
  let u : IntermediateField.adjoin ArtinGaloisStruct462 {X.x} := g - algebraMap ArtinGaloisStruct462 _ (b l)
  have hu : algebraMap (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K u =
      X.x - algebraMap ArtinGaloisStruct462 K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.IsPolynomialRingsLePred (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})
  have h_step_hyp_63258 := (ArtinGaloisNs856.artin_galois_iff_lem_208 hC.val_eq_lem_308 hC.val_fld_892 Q hane).1 hQ
  have val_fld_1804 : ∀ Q' : Place ArtinGaloisStruct462 K, Q'.IsPolynomialRingsLePred (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) = P →
      Q'.suppSumProdDef 1 (X.x - algebraMap ArtinGaloisStruct462 K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin ArtinGaloisStruct462 {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.IsPolynomialRingsLePred (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, Place.IsPolynomialRingsLePred, ValuationSubring.mem_comap] using this
    rw [ArtinGaloisNs856.artin_galois_iff_lem_208 hC.val_eq_lem_308 hC.val_fld_892 Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact h_step_hyp_63258
  have h_supp_sum_mem_hyp_8 : P.suppSumProdDef 1 u := by
    rw [ArtinGaloisNs856.artin_galois_iff_lem_208 hC.val_eq_lem_308 hC.val_fld_892 P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, Place.IsPolynomialRingsLePred, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, Place.IsPolynomialRingsLePred, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact h_step_hyp_63258
  have hψ : ∀ Q' : Place ArtinGaloisStruct462 K, Q'.IsPolynomialRingsLePred (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) = P →
      Q'.suppSumProdDef 1 ((φ * derivDef_8 X b ^ w) ^ i) := fun Q' h =>
    ArtinGaloisNs856.artin_galois_prop_lem_3116 hC.val_eq_lem_308 Q'
      (ArtinGaloisNs856.artin_galois_prop_lem_768 hC hV X b hB hw hφ l Q' (val_fld_1804 Q' h)) hi
  have zmodDef_48 : ∀ Q' : Place ArtinGaloisStruct462 K, Q'.IsPolynomialRingsLePred (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) = P →
      Q'.val ((φ * derivDef_8 X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, h_step_hyp_40776, mvpoly_poly_tot_deg_le_lem_206⟩ := hC.val_fld_3166 ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K P
    ((φ * derivDef_8 X b ^ w) ^ i) (fun Q' h => Q'.sum_mem_lem_1812 (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K := Module.finrank_pos
  have log_height_abs_le_lem : (LinearMap.mulLeft (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})
      ((φ * derivDef_8 X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K := LinearMap.charpoly_natDegree _
  have h_step_hyp_18768 := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})
      ((φ * derivDef_8 X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * derivDef_8 X b ^ w) ^ i))) ^
      Q'.matrix_linear_ne_zero_lem_412 (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) =
      (Polynomial.X : ArtinGaloisStruct462[X]) ^ ∑ Q' ∈ S, Q'.matrix_linear_ne_zero_lem_412 (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [zmodDef_48 Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at mvpoly_poly_tot_deg_le_lem_206
  have matrix_linear_eq_lem_10524 : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})
        ((φ * derivDef_8 X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : ArtinGaloisStruct462[X]) ^
        ∑ Q' ∈ S, Q'.matrix_linear_ne_zero_lem_412 (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : ArtinGaloisStruct462[X] => p.coeff j) mvpoly_poly_tot_deg_le_lem_206
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, log_height_abs_le_lem] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := matrix_linear_eq_lem_10524 _ le_rfl
  rw [← log_height_abs_le_lem, h_step_hyp_18768.coeff_natDegree, log_height_abs_le_lem, Polynomial.coeff_X_pow] at htop
  have matrix_linear_le_lem_796 : P.val (1 : IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) = 1 := by
    have := P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (1 : ArtinGaloisStruct462)
    rwa [map_one] at this
  rw [matrix_linear_le_lem_796] at htop
  have hm : Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K =
      ∑ Q' ∈ S, Q'.matrix_linear_ne_zero_lem_412 (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) := by
    by_contra coeff_ne_zero_of_val_lem
    rw [ite_eq_right coeff_ne_zero_of_val_lem] at htop
    exact one_ne_zero htop
  have hsub := matrix_linear_eq_lem_10524 (Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K ((φ * derivDef_8 X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin ArtinGaloisStruct462 {X.x})
        ((φ * derivDef_8 X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.matrix_linear_prop_lem_254 hC.val_fld_4816
    (h_step_hyp_40776 (Module.finrank (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have h_eq_hyp_1724 : P.suppSumProdDef 1 (Algebra.trace (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K
      ((φ * derivDef_8 X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 hc1
  have h_eq_hyp_5470 := (hV.primeDef_30 ArtinGaloisStruct462 K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)) -
      algebraMap ArtinGaloisStruct462 _ ((mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have h_eq_hyp_9244 : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.val_fld_892 ArtinGaloisStruct462 _ P u).2 (P.sum_mem_lem_1812 (by norm_num) h_supp_sum_mem_hyp_8)
    have : g = u + algebraMap ArtinGaloisStruct462 _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.prop_fld_770 (b l))
  have h_step_hyp_16228 : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.prop_fld_770 _) (pow_mem h_eq_hyp_9244 _)
  have h_step_hyp_28966 : P.suppSumProdDef 1 (u * Polynomial.aeval g q) := by
    have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h_supp_sum_mem_hyp_8 ((hC.val_fld_892 ArtinGaloisStruct462 _ P _).1 h_step_hyp_16228)
    rwa [add_zero] at this
  rw [← hrel] at h_step_hyp_28966
  have h_poly_hyp_8 : Polynomial.aeval g (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin ArtinGaloisStruct462 {X.x}) K ((φ * derivDef_8 X b ^ w) ^ i) := h_eq_hyp_5470
  rw [h_poly_hyp_8] at h_step_hyp_28966
  have hfin := P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 h_eq_hyp_1724 h_step_hyp_28966
  rw [sub_sub_cancel] at hfin
  exact P.abs_eq_zero_lem_240 hC.val_fld_270 hfin

end Arithmetic2.Parshin.WittSubspaceLawsNs2
