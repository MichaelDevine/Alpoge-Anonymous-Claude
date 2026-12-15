module
public import Proofs.WittSubspace.CurvesDefsBase
public import Proofs.CoreArithmetic.PolynomialRingsNs518MatrixEq1724

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Polynomial IntermediateField

namespace ArtinGaloisNs1062

lemma det_nat_deg_le_of_poly_matrix_lem_2 {k : Type} [Field k] {m e : ℕ} (M : Matrix (Fin m) (Fin m) k[X])
    (hM : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ m * e := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, e := Finset.sum_le_sum fun i _ => hM _ _
    _ = m * e := by simp

lemma poly_nat_deg_le_of_coeff_lem {k : Type} [Field k] {e : ℕ} (f g : k[X][X]) (a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ e) (hg : ∀ i, (g.coeff i).natDegree ≤ e) :
    (resultant f g a b).natDegree ≤ (a + b) * e := by
  refine det_nat_deg_le_of_poly_matrix_lem_2 _ fun i j => ?_
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

lemma poly_eq_lem_314 {k : Type} [Field k] (f : k[X][X]) (x y : k) :
    f.evalEval x y = (f.map (evalRingHom x)).eval y := by
  rw [evalEval, eval_map, ← coe_evalRingHom, eval, hom_eval₂]
  simp

lemma artin_galois_eq_zero_of_nat_deg_lem_4 {k : Type} [Field k] (f g : k[X][X]) {a b : ℕ} (ha : a ≠ 0)
    (matrix_eq_lem_2288 : f.natDegree ≤ a) (hgb : g.natDegree ≤ b) {x y : k} (hf : f.evalEval x y = 0)
    (hg : g.evalEval x y = 0) : (resultant f g a b).eval x = 0 := by
  rw [← coe_evalRingHom, ← resultant_map_map]
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant (f.map (evalRingHom x)) (g.map (evalRingHom x))
    ((natDegree_map_le).trans matrix_eq_lem_2288) ((natDegree_map_le).trans hgb) (Or.inl ha)
  have := congrArg (eval y) huv
  rw [eval_add, eval_mul, eval_mul, eval_C, ← poly_eq_lem_314, ← poly_eq_lem_314, hf, hg] at this
  simpa using this.symm

end ArtinGaloisNs1062

namespace ArtinGaloisNs1062

lemma artin_galois_eq_of_coeff_lem_6 {k : Type} [Field k] {G H : k[X][X]} (hP : G.IsPrimitive) {d : ℕ}
    (hg0 : G.coeff d ≠ 0) (hGH : ∀ i, G.coeff d * H.coeff i = H.coeff d * G.coeff i) :
    ∃ s : k[X], H = C s * G := by
  classical
  obtain ⟨g', h', hg, hh, hu⟩ := extract_gcd (G.coeff d) (H.coeff d)
  have hq : gcd (G.coeff d) (H.coeff d) ≠ 0 := fun h0 => hg0 (by rw [hg, h0, zero_mul])
  have hcop : IsCoprime g' h' := (gcd_isUnit_iff_isRelPrime.mp hu).isCoprime
  have h_step_hyp_11644 : ∀ i, g' * H.coeff i = h' * G.coeff i := fun i => by
    apply mul_left_cancel₀ hq
    linear_combination hGH i - H.coeff i * hg + G.coeff i * hh
  have hunit : IsUnit g' := hP g' ((C_dvd_iff_dvd_coeff _ _).mpr fun i =>
    hcop.dvd_of_dvd_mul_left ⟨H.coeff i, (h_step_hyp_11644 i).symm⟩)
  refine ⟨↑hunit.unit⁻¹ * h', ext fun i => ?_⟩
  rw [coeff_C_mul, mul_assoc, ← h_step_hyp_11644 i, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

lemma artin_galois_eq_of_coeff_nat_deg_lem {k K : Type} [Field k] [Field K] [Algebra k K] {G H : k[X][X]} {t y : K}
    {e : ℕ} (hM : IsModel G t y) (hP : G.IsPrimitive) (hmax : ∃ i, G.coeff i ≠ 0 ∧ (G.coeff i).natDegree = e)
    (hH : H.natDegree ≤ G.natDegree) (h_mem_hyp_2294 : ∀ i, (H.coeff i).natDegree ≤ e)
    (hR : resultant G H G.natDegree G.natDegree = 0) : ∃ a : k, H = C (C a) * G := by
  set d := G.natDegree
  let φ : k[X] →+* k⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self k t⟩ : k⟮t⟯)).toRingHom
  have h_step_hyp_18098 : (algebraMap k⟮t⟯ K).comp φ = (aeval t : k[X] →ₐ[k] K).toRingHom :=
    ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  have hinj : Function.Injective φ := fun a b hab => by
    apply transcendental_iff_injective.mp hM.transcendental
    have := congrArg (algebraMap k⟮t⟯ K) hab
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, h_step_hyp_18098] at this
  have h_ne_zero_hyp_1506 : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have IsPolyCoeffNatDegLePred6 : (G.map φ).natDegree = d := natDegree_map_eq_of_injective hinj G
  have hlc : (G.map φ).coeff d ≠ 0 := by
    rw [coeff_map]; exact (map_ne_zero_iff φ hinj).mpr (leadingCoeff_ne_zero.mpr h_ne_zero_hyp_1506)
  have h_step_hyp_52890 : (H.map φ).natDegree ≤ d := natDegree_map_le.trans hH
  have hRE : resultant (G.map φ) (H.map φ) = 0 := by
    have h1 : resultant (G.map φ) (H.map φ) d ((H.map φ).natDegree + (d - (H.map φ).natDegree)) = 0 := by
      rw [Nat.add_sub_cancel' h_step_hyp_52890, resultant_map_map, hR, map_zero]
    rw [resultant_add_right_deg (hg := le_rfl)] at h1
    rw [IsPolyCoeffNatDegLePred6]
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hlc)
  have hnc : ¬ IsCoprime (G.map φ) (H.map φ) := (resultant_eq_zero_iff.mp hRE).2
  have hfin : Module.finrank k⟮t⟯ K = d := hM.natDegree_eq.symm
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (hfin ▸ hM.natDegree_pos)
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ y
  have htop : k⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective k
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hM.adjoin_eq
  have h_deg_hyp_10 : (minpoly k⟮t⟯ y).natDegree = d := by
    rw [← adjoin.finrank hint, htop, finrank_top', hfin]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map, h_step_hyp_18098]; exact hM.root
  have hm0 := minpoly.ne_zero hint
  obtain ⟨r, hr⟩ := minpoly.dvd _ y witt_subspace_prop_of_mvpoly_poly_lem_138
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Polynomial.map_ne_zero_iff hinj).mpr h_ne_zero_hyp_1506 (by simpa using hr)
  have h_nat_deg_le_hyp_66 : r.natDegree = 0 := by
    have := congrArg natDegree hr
    rw [natDegree_mul hm0 hr0, IsPolyCoeffNatDegLePred6, h_deg_hyp_10] at this
    omega
  have hdvd : minpoly k⟮t⟯ y ∣ H.map φ := by
    by_contra hnd
    apply hnc
    rw [hr, eq_C_of_natDegree_eq_zero h_nat_deg_le_hyp_66, mul_comm, isCoprime_mul_unit_left_left]
    · exact ((Irreducible.coprime_iff_not_dvd (minpoly.irreducible hint)).mpr hnd)
    · rw [isUnit_C, isUnit_iff_ne_zero]
      intro h0
      exact hr0 (by rw [eq_C_of_natDegree_eq_zero h_nat_deg_le_hyp_66, h0, map_zero])
  obtain ⟨s, hs⟩ := hdvd
  have h_deg_hyp_4 : s.natDegree = 0 := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have := congrArg natDegree hs
      rw [natDegree_mul hm0 hs0, h_deg_hyp_10] at this
      omega
  have hGH : ∀ i, G.coeff d * H.coeff i = H.coeff d * G.coeff i := fun i => by
    apply hinj
    have h_step_hyp_31806 := congrArg (coeff · i) hr
    have h_eq_hyp_7670 := congrArg (coeff · d) hr
    have h_step_hyp_58324 := congrArg (coeff · i) hs
    have h_coeff_eq_hyp_50 := congrArg (coeff · d) hs
    rw [eq_C_of_natDegree_eq_zero h_nat_deg_le_hyp_66] at h_step_hyp_31806 h_eq_hyp_7670
    rw [eq_C_of_natDegree_eq_zero h_deg_hyp_4] at h_step_hyp_58324 h_coeff_eq_hyp_50
    simp only [coeff_map, coeff_mul_C] at h_step_hyp_31806 h_eq_hyp_7670 h_step_hyp_58324 h_coeff_eq_hyp_50
    rw [map_mul, map_mul, h_step_hyp_31806, h_eq_hyp_7670, h_step_hyp_58324, h_coeff_eq_hyp_50]
    ring
  obtain ⟨s', rfl⟩ := artin_galois_eq_of_coeff_lem_6 hP (leadingCoeff_ne_zero.mpr h_ne_zero_hyp_1506) hGH
  refine ⟨s'.coeff 0, ?_⟩
  suffices s'.natDegree = 0 by rw [← eq_C_of_natDegree_eq_zero this]
  obtain ⟨i, matrix_linear_eq_zero_lem_1390, h_eq_hyp_2712⟩ := hmax
  rcases eq_or_ne s' 0 with rfl | hs0
  · simp
  · have := h_mem_hyp_2294 i
    rw [coeff_C_mul, natDegree_mul hs0 matrix_linear_eq_zero_lem_1390, h_eq_hyp_2712] at this
    omega

end ArtinGaloisNs1062

namespace ArtinGaloisNs1062

variable {k : Type} [Field k] {d e : ℕ}

def mvpolyPolyProdDef (d e : ℕ) (w : Fin ((d + 1) * (e + 1)) → k) : k[X][X] :=
  ∑ mvpolyPolyAbsDef_78 : Fin (d + 1) × Fin (e + 1), monomial (mvpolyPolyAbsDef_78.1 : ℕ) (monomial (mvpolyPolyAbsDef_78.2 : ℕ) (w (finProdFinEquiv mvpolyPolyAbsDef_78)))

lemma coeff_nat_deg_le_lem_32 (w : Fin ((d + 1) * (e + 1)) → k) : (mvpolyPolyProdDef d e w).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun mvpolyPolyAbsDef_78 _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.1.2)

lemma coeff_nat_deg_le_lem (w : Fin ((d + 1) * (e + 1)) → k) (i : ℕ) :
    ((mvpolyPolyProdDef d e w).coeff i).natDegree ≤ e := by
  rw [mvpolyPolyProdDef, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun mvpolyPolyAbsDef_78 _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp mvpolyPolyAbsDef_78.2.2)
  · simp

lemma coeff_eq_lem_36 (w : Fin ((d + 1) * (e + 1)) → k) (i : Fin (d + 1)) (j : Fin (e + 1)) :
    ((mvpolyPolyProdDef d e w).coeff i).coeff j = w (finProdFinEquiv (i, j)) := by
  simp [mvpolyPolyProdDef, coeff_monomial, Fin.val_inj, Fintype.sum_prod_type]

lemma sum_eq_lem_1886 (w : Fin ((d + 1) * (e + 1)) → k) (x y : k) :
    (mvpolyPolyProdDef d e w).evalEval x y =
      ∑ c, x ^ ((finProdFinEquiv.symm c).2 : ℕ) * y ^ ((finProdFinEquiv.symm c).1 : ℕ) * w c := by
  rw [mvpolyPolyProdDef, evalEval_finsetSum, ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 _ => ?_
  simp [evalEval, eval_monomial]
  ring

end ArtinGaloisNs1062

open ArtinGaloisNs1062 in
theorem artin_galois_eq_lem_9182 : ArtinGaloisNs1062 := by
  intro k K _ _ _ G t y n hM hP hD k₀ p hinj hp
  classical
  set d := G.natDegree
  have h_ne_zero_hyp_1506 : G ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  obtain ⟨i₀, hi₀, hmax⟩ :=
    G.support.exists_max_image (fun i => (G.coeff i).natDegree) (support_nonempty.mpr h_ne_zero_hyp_1506)
  set e := (G.coeff i₀).natDegree
  have he : ∀ i, (G.coeff i).natDegree ≤ e := fun i => by
    by_cases hi : i ∈ G.support
    · exact hmax i hi
    · simp [notMem_support_iff.mp hi]
  have abs_exists_lem_488 : e ≤ n := hD.2 i₀
  have hdn : d ≤ n := hD.1
  have core_arithmetic_exists_lem_828 : d ≠ 0 := hM.natDegree_pos.ne'
  let A : Matrix (Fin (2 * n ^ 2 + 1)) (Fin ((d + 1) * (e + 1))) k₀ := .of fun l c =>
    ⟨(p l).1, (hp l).1⟩ ^ ((finProdFinEquiv.symm c).2 : ℕ) * ⟨(p l).2, (hp l).2.1⟩ ^ ((finProdFinEquiv.symm c).1 : ℕ)
  have hA : ∀ w, (A.map k₀.subtype).mulVec w = fun l => (mvpolyPolyProdDef d e w).evalEval (p l).1 (p l).2 := fun w => by
    ext l
    simp only [Matrix.mulVec, dotProduct, sum_eq_lem_1886]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [A]
  let v : Fin ((d + 1) * (e + 1)) → k := fun c =>
    (G.coeff (finProdFinEquiv.symm c).1).coeff (finProdFinEquiv.symm c).2
  have core_arithmetic_eq_lem_15176 : mvpolyPolyProdDef d e v = G := by
    ext i j
    by_cases hi : i ≤ d
    · by_cases hj : j ≤ e
      · have := coeff_eq_lem_36 v ⟨i, by omega⟩ ⟨j, by omega⟩
        simp only [v, Equiv.symm_apply_apply] at this
        exact this
      · rw [coeff_eq_zero_of_natDegree_lt ((coeff_nat_deg_le_lem v i).trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega))]
    · rw [coeff_eq_zero_of_natDegree_lt ((coeff_nat_deg_le_lem_32 v).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (show d < i by omega)]
  have abs_sum_le_lem_246 : v ≠ 0 := fun h => h_ne_zero_hyp_1506 (by rw [← core_arithmetic_eq_lem_15176, h]; simp [mvpolyPolyProdDef])
  have hAv : (A.map k₀.subtype).mulVec v = 0 := by
    rw [hA, core_arithmetic_eq_lem_15176]
    ext l
    exact (hp l).2.2
  have h_step_hyp_45128 : ∀ w, (A.map k₀.subtype).mulVec w = 0 → ∃ a : k, w = a • v := by
    intro w hw
    rw [hA] at hw
    have hR : resultant G (mvpolyPolyProdDef d e w) d d = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
        (fun l => artin_galois_eq_zero_of_nat_deg_lem_4 _ _ core_arithmetic_exists_lem_828 le_rfl (coeff_nat_deg_le_lem_32 w) (hp l).2.2 (congrFun hw l)) ?_
      calc (resultant G (mvpolyPolyProdDef d e w) d d).natDegree ≤ (d + d) * e :=
            poly_nat_deg_le_of_coeff_lem _ _ _ _ he (coeff_nat_deg_le_lem w)
        _ ≤ 2 * n ^ 2 := by nlinarith
        _ < Fintype.card (Fin (2 * n ^ 2 + 1)) := by simp
    obtain ⟨a, ha⟩ := artin_galois_eq_of_coeff_nat_deg_lem hM hP ⟨i₀, mem_support_iff.mp hi₀, rfl⟩
      (coeff_nat_deg_le_lem_32 w) (coeff_nat_deg_le_lem w) hR
    refine ⟨a, funext fun c => ?_⟩
    have := coeff_eq_lem_36 w (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, ha] at this
    simpa [v, coeff_C_mul] using this.symm
  obtain ⟨c, hc0, hc⟩ := Arithmetic2.PolynomialRingsNs518.core_arithmetic_exists_lem_484 k k₀ _ _ A v abs_sum_le_lem_246 hAv h_step_hyp_45128
  refine ⟨c, hc0, fun i j => ?_⟩
  by_cases hi : i ≤ d
  · by_cases hj : j ≤ e
    · have := hc (finProdFinEquiv (⟨i, by omega⟩, ⟨j, by omega⟩))
      simp only [v, Equiv.symm_apply_apply] at this
      exact this
    · rw [coeff_eq_zero_of_natDegree_lt ((he i).trans_lt (by omega)), mul_zero]
      exact zero_mem _
  · rw [coeff_eq_zero_of_natDegree_lt (show d < i by omega), coeff_zero, mul_zero]
    exact zero_mem _

end Corollaries.Curves
