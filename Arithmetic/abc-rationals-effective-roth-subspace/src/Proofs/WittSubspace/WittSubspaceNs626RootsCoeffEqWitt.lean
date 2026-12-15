import Proofs.WittSubspace.WittSubspaceNs626Mono
import Proofs.WittSubspace.WittSubspaceNs626PolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs626WittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs626RootsMvpolyPolyMem
import Proofs.WittSubspace.WittSubspaceNs46WittLt2

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem coeff_eq_of_witt_prime_lem_8 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev wittDef_10 (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittCoeffDef_10 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem witt_coeff_eq_lem_2 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (wittDef_10 i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem witt_subspace_eq_of_witt_lem_12 {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, wittDef_10 i a = wittDef_10 i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [witt_coeff_eq_lem_2, witt_coeff_eq_lem_2, h]

private theorem witt_subspace_eq_of_witt_lem_2 (i : Fin N) (a : WittVector p Ω) :
    wittDef_10 i (wittCoeffDef_10 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_coeff_eq_lem_72 (i : Fin N) (f : Fin N → WittVector p Ω) :
    wittDef_10 i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_subspace_eq_of_witt_lem_62 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    wittDef_10 i ((q.map wittCoeffDef_10).eval t) = q.eval (wittDef_10 i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (wittDef_10 (p := p) (Ω := Ω) i).comp wittCoeffDef_10 = RingHom.id _ :=
    RingHom.ext (witt_subspace_eq_of_witt_lem_2 i)
  rw [this, Polynomial.map_id]

private theorem coeff_prop_of_witt_lem_14 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), wittCoeffDef_10 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem witt_subspace_eq_of_sum_lem_32 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem euclid_eq_of_matrix_inj_lem (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : CoreArithmeticNs16 K fun _ : ζ => n) (y : Ω),
      (∀ i, (derivProdDef ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ IsSubmoduleAbsLePred p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivProdDef ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ wittSubmoduleWittDef_2 p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := witt_subspace_eq_lem_2044 N 2 n
  obtain ⟨c₄, hc₄⟩ := witt_subspace_eq_lem_2044 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx IsConvexMeasureExistsPred82 h_mem_hyp_4110 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact witt_eq_lem_114 K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_le_hyp_7400 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Fin N → Ω, v = fun i => (derivProdDef ε i).coeff 0 := ⟨_, rfl⟩
  have h_step_hyp_12260 : ∀ i, v i = d i * e i := fun i => by
    simp only [core_arithmetic_eq_lem_15176, hd, he, derivProdDef, ← hg, WittVector.mul_coeff_zero]
  have abs_sum_le_lem_246 : ∀ i, v i ≠ 0 := fun i => by rw [core_arithmetic_eq_lem_15176]; exact hw i
  have core_arithmetic_exists_lem_828 : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (h_step_hyp_12260 i ▸ abs_sum_le_lem_246 i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (h_step_hyp_12260 i ▸ abs_sum_le_lem_246 i)
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_ne_zero_hyp_810]; exact mul_inv_cancel₀ (abs_sum_le_lem_246 i)
  have h_step_hyp_40776 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (wittCoeffDef_10 (x l))) →
        ∀ m, WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) ((g.map wittCoeffDef_10).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from h_le_hyp_7400 ▸ hgm.coeff_natDegree, map_one]
      simpa using (witt_eq_lem_200 K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (h_le_hyp_7400 ▸ hm), map_zero]; exact witt_teichmuller_coeff_eq_lem_36 K n F _
  have h_step_hyp_3904 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (wittCoeffDef_10 (x l))) →
        ∀ m, WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittCoeffDef_10).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : WittSubspaceCharPNs p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using witt_eq_lem_200 K n F (m + 1)
    simpa using (h_step_hyp_40776 F hF (m + 1)).mul h1
  have h_nat_deg_le_hyp_58 : (g.map (wittCoeffDef_10 (N := N))).natDegree ≤ N := natDegree_map_le.trans h_le_hyp_7400.le
  have h_le_hyp_7720 : ((derivative g).map (wittCoeffDef_10 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_le_hyp_7400]; exact Nat.sub_le N 1))
  have h_step_hyp_55708 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, WittSubspaceCharPNs p K n F ((1 : ℕ) : ℝ) (wittCoeffDef_10 (x l))) →
        WittSubspaceCharPNs p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map wittCoeffDef_10).eval (WittVector.teichmuller p e)) :=
    fun F matrix_linear_eq_zero_lem_1192 hF => WittSubspaceCharPNs.eval _ (h_step_hyp_3904 F hF) matrix_linear_eq_zero_lem_1192 h_le_hyp_7720
  have h_eq_hyp_4996 : (((derivative g).map wittCoeffDef_10).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [witt_coeff_eq_lem_2, witt_subspace_eq_of_witt_lem_62]
      simp only [wittDef_10, WittVector.map_teichmuller, hd]
      exact ExplicitBounds.WittSubspaceNs46.coeff_eq_of_witt_poly_lem _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittCoeffDef_10).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_eq_hyp_4996, WittVector.teichmuller_coeff_zero]
    funext i; exact (h_step_hyp_12260 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittCoeffDef_10 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_step_hyp_13054 : WittSubspaceCharPNs p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have h_step_hyp_39894 : WittSubspaceCharPNs p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have h_step_hyp_57586 : WittSubspaceCharPNs p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have h_step_hyp_25970 : ∀ l, WittSubspaceCharPNs p K n F₁ ((1 : ℕ) : ℝ) (wittCoeffDef_10 (x l)) := fun l => gen F₁ (some l)
  have h_step_hyp_39354 : ∀ l, WittSubspaceCharPNs p K n F₂ ((1 : ℕ) : ℝ) (wittCoeffDef_10 (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : WittSubspaceCharPNs p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((h_step_hyp_55708 F₁ h_step_hyp_13054 h_step_hyp_25970).mul h_step_hyp_13054).witt_teichmuller_coeff_prop_lem
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set MatrixLinearNs2386 := ((derivative g).map wittCoeffDef_10).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with h_eq_hyp_6924
  have hI : WittSubspaceCharPNs p K n F₂ ((N + 2 : ℕ) : ℝ) MatrixLinearNs2386 :=
    ((h_step_hyp_55708 F₂ h_step_hyp_57586 h_step_hyp_39354).mul h_step_hyp_39894).mono (Nat.cast_le.2 (by omega))
  have hI0 : MatrixLinearNs2386.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_eq_hyp_6924, WittVector.mul_coeff_zero, h_eq_hyp_4996, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_ne_zero_hyp_810]
    rw [h_step_hyp_12260 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (core_arithmetic_exists_lem_828 i), one_mul]
  set h_witt_hyp_8 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_matrix_eq_hyp_6
  have hε0 : h_witt_hyp_8.coeff 0 = e := by rw [h_matrix_eq_hyp_6, WittVector.coeff_mk, he]
  have h_deriv_coeff_eq_hyp_2 : (((derivative g).map wittCoeffDef_10).eval h_witt_hyp_8).coeff 0 = d := funext fun i => by
    rw [witt_coeff_eq_lem_2, witt_subspace_eq_of_witt_lem_62, h_matrix_eq_hyp_6, witt_coeff_eq_lem_72, hd]
  have h_step_hyp_10716 : WittSubspaceCharPNs p K n F₂ c₂ h_witt_hyp_8 := by
    refine hc₂ p K _ _ F₂ (g.map wittCoeffDef_10) h_witt_hyp_8 (e * u₀) h_nat_deg_le_hyp_58
      (fun m => (h_step_hyp_40776 F₂ h_step_hyp_39354 m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine witt_subspace_eq_of_witt_lem_12 fun i => ?_
      rw [witt_subspace_eq_of_witt_lem_62, h_matrix_eq_hyp_6, witt_coeff_eq_lem_72, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_deriv_coeff_eq_hyp_2]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_ne_zero_hyp_810]
      rw [h_step_hyp_12260 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (core_arithmetic_exists_lem_828 i)]
    · rw [hε0]; exact h_step_hyp_57586.mono (by norm_num)
    · rw [map_mul]; exact (h_step_hyp_57586.mul h_step_hyp_39894).mono (by norm_num)
  set CoreArithmeticNs2548 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with h_step_hyp_5646
  have h_diff_hyp : ∀ w, (∑ j : Fin (M + 1), wittCoeffDef_10 (x (a w j)) * MatrixLinearNs2386 ^ (j : ℕ)).coeff 0 =
      (CoreArithmeticNs2548 w).coeff 0 := fun w => by
    funext i
    rw [coeff_prop_of_witt_lem_14, hI0]
    simp only [h_step_hyp_5646, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (IsConvexMeasureExistsPred82 i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact witt_subspace_eq_of_sum_lem_32 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, WittSubspaceCharPNs p K n F₂ c₄ (CoreArithmeticNs2548 w) := fun w => by
    have hA : WittSubspaceCharPNs p K n F₂ (M * c₂ : ℕ) (h_witt_hyp_8 ^ M) := h_step_hyp_10716.pow M
    have hB : WittSubspaceCharPNs p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittCoeffDef_10 (x (a w j)) * h_witt_hyp_8 ^ (M - j))) :=
      WittSubspaceCharPNs.mvpoly_poly_eq_lem_14 <| sum_mem_of_witt_lem_2 _ _ fun j _ => ((h_step_hyp_39354 _).mul (h_step_hyp_10716.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : WittSubspaceCharPNs p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittCoeffDef_10 (x (a w j)) * MatrixLinearNs2386 ^ (j : ℕ)) :=
      sum_mem_of_witt_lem_2 _ _ fun j _ => ((h_step_hyp_39354 _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (h_witt_hyp_8 ^ M) * X + C (-(∑ j : Fin (M + 1), wittCoeffDef_10 (x (a w j)) * h_witt_hyp_8 ^ (M - j))))
      (CoreArithmeticNs2548 w) ((MatrixLinearNs2386 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine WittSubspaceCharPNs.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact witt_teichmuller_coeff_eq_lem_36 K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact witt_teichmuller_coeff_eq_lem_36 K n F₂ _
    · refine witt_subspace_eq_of_witt_lem_12 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_matrix_eq_hyp_6, h_step_hyp_5646, witt_coeff_eq_lem_72,
        witt_subspace_eq_of_witt_lem_2]
      rw [IsConvexMeasureExistsPred82 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_eq_of_witt_prime_lem_8, coeff_eq_of_witt_prime_lem_8, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_diff_hyp w]
      exact hΨ.witt_teichmuller_coeff_prop_lem.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).witt_teichmuller_coeff_prop_lem.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have h_step_hyp_35222 : ev K (fun _ : ζ => n) CoreArithmeticNs2548 R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ CoreArithmeticNs2548 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ wittSubmoduleWittDef_2 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := witt_subspace_le_of_witt_lem_8 hZc k (Submodule.mem_map_of_mem h_mem_hyp_4110)
    rw [AlgHom.toLinearMap_apply, h_step_hyp_35222] at h
    exact submodule_le_lem_70 p K n F₂ (by push_cast; linarith) h
  have polynomial_rings_eq_lem_148 := witt_subspace_eq_lem_498 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have h_exists_hyp_66 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, derivProdDef ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, core_arithmetic_eq_lem_15176]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert sum_mem_of_witt_teichmuller_lem x e hn h_exists_hyp_66 polynomial_rings_eq_lem_148 using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end ExplicitBounds.WittSubspaceNs626
