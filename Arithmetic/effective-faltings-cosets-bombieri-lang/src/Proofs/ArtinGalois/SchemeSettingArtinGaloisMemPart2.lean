module

public import Proofs.PolynomialRings.SchemeSettingPolynomialRingsStruct402

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Arithmetic2.V.EffectiveForm

private lemma artin_galois_mem_of_mvpoly_poly_lem_112 {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K)
    (P : MvPolynomial (Fin a) ℤ) : aeval y P ∈ gen y := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)

private lemma mvpoly_poly_ne_zero_lem_20 {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) {c : K}
    (hc : c ∈ gen y) :
    ∃ P D : MvPolynomial (Fin a) ℤ, aeval y D ≠ 0 ∧ aeval y P = aeval y D * c := by
  change c ∈ IntermediateField.adjoin ℚ (Set.range y) at hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap q =>
    have hd : ((q.den : ℤ) : K) ≠ 0 := by exact_mod_cast q.den_nz
    refine ⟨C q.num, C (q.den : ℤ), by simp, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast at hd ⊢
    field_simp
  | add x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * D₂ + P₂ * D₁, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | inv x hx ih =>
    obtain ⟨P, D, h, e⟩ := ih
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by simp, by simp [hx0]⟩
    · refine ⟨D, P, ?_, ?_⟩
      · rw [e]
        exact mul_ne_zero h hx0
      · rw [e]
        field_simp
  | mul x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * P₂, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_mul, e₁, e₂]
    ring

private lemma fin_place_ne_zero_of_matrix_lem {K : Type} [Field K] [CharZero K] {a N : ℕ} (y : Fin a → K)
    (p : MvPolynomial (Fin N) (gen y)) :
    ∃ (D : MvPolynomial (Fin a) ℤ) (G : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ)),
      aeval y D ≠ 0 ∧
        map (aeval y).toRingHom G = C (aeval y D) * map (algebraMap (gen y) K) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    obtain ⟨P, D, hD, e⟩ := mvpoly_poly_ne_zero_lem_20 y c.2
    refine ⟨D, monomial u P, hD, ?_⟩
    rw [map_monomial, map_monomial, C_mul_monomial]
    exact congrArg _ e
  | add p q hp hq =>
    obtain ⟨D₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨D₂, G₂, h₂, e₂⟩ := hq
    refine ⟨D₁ * D₂, C D₂ * G₁ + C D₁ * G₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

private lemma deriv_sum_eq_of_mvpoly_poly_lem_66 {R V ι : Type} [CommRing R] [Fintype ι]
    (f : R →+* MvPolynomial V ℤ) (ξ : ι → MvPolynomial V ℤ) (z : V)
    (hz : ∀ r, pderiv z (f r) = 0) (p : MvPolynomial ι R) :
    pderiv z (eval₂Hom f ξ p) = ∑ j, eval₂Hom f ξ (pderiv j p) * pderiv z (ξ j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [hz]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h1 : ∀ i, pderiv i (p * X j) =
        p * Pi.single (M := fun _ => MvPolynomial ι R) i 1 j + X j * pderiv i p := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [h1, map_mul, map_add, eval₂Hom_X', Derivation.leibniz, smul_eq_mul, hp, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval₂Hom f ξ), map_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.mul_sum]
    ring_nf

private lemma deriv_eq_zero_of_mvpoly_poly_lem_8 {α β : Type} (z : β) (r : MvPolynomial α ℤ) :
    pderiv (Sum.inr z) (rename (Sum.inl : α → α ⊕ β) r) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename Sum.inl r h
  simp at this

theorem mvpoly_poly_eq_lem_390 : MvpolyPolyMatrixStruct66 := by
  classical
  intro K _ _ a n N y x htop g e hg hΔ
  choose D G hD hG using fun i => fin_place_ne_zero_of_matrix_lem y (g i)
  set φ : MvPolynomial (Fin a) ℤ →+* K := (aeval y).toRingHom with hφ
  set ψ : (gen y) →+* K := algebraMap (gen y) K with hψ
  set Dc : MvPolynomial (Fin a) ℤ := ∏ i, D i with h_step_hyp_3686
  have h_ne_zero_hyp_1664 : φ Dc ≠ 0 := by
    rw [h_step_hyp_3686, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hD i
  set Gc : Fin (N - n) → MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) :=
    fun k => C (∏ j ∈ Finset.univ.erase k, D j) * G k with h_step_hyp_30386
  have h_cont_hyp_150 : ∀ k, map φ (Gc k) = C (φ Dc) * map ψ (g k) := by
    intro k
    simp only [h_step_hyp_30386, map_mul, map_C]
    rw [hG k, ← mul_assoc, ← C_mul]
    congr 2
    rw [h_step_hyp_3686, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul]
    rfl
  set ev : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+* K := eval₂Hom φ x with h_step_hyp_18638
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ q, ev q = eval x (map φ q) := fun q => (eval_map _ _ _).symm
  have h_step_hyp_23690 : ∀ q : MvPolynomial (Fin N) (gen y), aeval x q = eval x (map ψ q) := by
    intro q
    rw [aeval_def, eval_map]
  have hentry : ∀ k l, ev (pderiv (e l) (Gc k)) = φ Dc * aeval x (pderiv (e l) (g k)) := by
    intro k l
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← pderiv_map, h_cont_hyp_150, pderiv_C_mul, pderiv_map, map_mul, eval_C, h_step_hyp_23690]
  have zmodDef_48 : ∀ k, ev (Gc k) = 0 := by
    intro k
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_cont_hyp_150, map_mul, eval_C, ← h_step_hyp_23690, hg k, mul_zero]
  set h_matrix_det_eq_hyp_8 := (Matrix.of fun k l => pderiv (e l) (Gc k)).det with h_eq_hyp_5818
  set δ := ev h_matrix_det_eq_hyp_8 with h_step_hyp_59250
  have hδ : δ = φ Dc ^ (N - n) * aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det := by
    rw [h_step_hyp_59250, h_eq_hyp_5818, RingHom.map_det, AlgHom.map_det]
    have : ev.mapMatrix (Matrix.of fun k l => pderiv (e l) (Gc k)) =
        φ Dc • (aeval x).mapMatrix (Matrix.of fun i j => pderiv (e j) (g i)) := by
      ext k l
      simp [hentry]
    rw [this, Matrix.det_smul, Fintype.card_fin]
  have prop_fld_1244 : δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1664) hΔ
  set submoduleDef_248 : Fin N → ℤ := fun j => if x j = 0 then 1 else 0 with hcz
  set x' : Fin N → K := fun j => x j + submoduleDef_248 j with h_step_hyp_40498
  have h_log_height_le_hyp_4 : ∀ j, x' j ≠ 0 := by
    intro j
    by_cases h : x j = 0 <;> simp [h_step_hyp_40498, hcz, h]
  have hcard : Fintype.card {j : Fin N // j ∉ Set.range e} ≤ n := by
    have hinj : Function.Injective
        (Sum.elim (fun j : {j : Fin N // j ∉ Set.range e} => j.1) e) :=
      Function.Injective.sumElim Subtype.val_injective e.injective
        (fun j l h => j.2 ⟨l, h.symm⟩)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (hcard.trans (Fintype.card_fin n).symm.le)
  set ξ : Fin N → Fin n ⊕ Fin (N - n + 1) := fun j =>
    if h : j ∈ Set.range e then Sum.inr (Fin.succ (Classical.choose h)) else Sum.inl (ι ⟨j, h⟩)
    with h_step_hyp_45016
  have h_step_hyp_57360 : ∀ l, ξ (e l) = Sum.inr l.succ := by
    intro l
    have h : e l ∈ Set.range e := ⟨l, rfl⟩
    simp only [h_step_hyp_45016, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj]
    exact e.injective (Classical.choose_spec h)
  have hξ : ∀ j l, ξ j = Sum.inr l.succ → j = e l := by
    intro j l hj
    by_cases h : j ∈ Set.range e
    · simp only [h_step_hyp_45016, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj] at hj
      rw [← hj]
      exact (Classical.choose_spec h).symm
    · simp only [h_step_hyp_45016, h, ↓reduceDIte, reduceCtorEq] at hj
  have h_ne_zero_hyp_416 : ∀ j, ξ j ≠ Sum.inr 0 := by
    intro j
    by_cases h : j ∈ Set.range e
    · simp only [h_step_hyp_45016, h, ↓reduceDIte, ne_eq, Sum.inr.injEq]
      exact Fin.succ_ne_zero _
    · simp only [h_step_hyp_45016, h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
  set u : Fin n → K := Function.extend (fun j : {j : Fin N // j ∉ Set.range e} => ι j)
    (fun j => x' j.1) (fun _ => 1) with h_step_hyp_42056
  set X'' : Fin n ⊕ Fin (N - n + 1) → K :=
    Sum.elim u (Fin.cons δ⁻¹ (fun l => x' (e l)) : Fin (N - n + 1) → K) with h_step_hyp_7464
  have h_step_hyp_56816 : ∀ j, X'' (ξ j) = x' j := by
    intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      rw [h_step_hyp_57360]
      simp [h_step_hyp_7464]
    · simp only [h_step_hyp_45016, h, ↓reduceDIte, h_step_hyp_7464, Sum.elim_inl, h_step_hyp_42056]
      exact ι.injective.extend_apply _ _ ⟨j, h⟩
  set Ψ : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+*
      MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    eval₂Hom (rename Sum.inl).toRingHom (fun j => X (Sum.inr (ξ j)) - C (submoduleDef_248 j)) with h_step_hyp_60654
  set v : Fin a ⊕ Fin n ⊕ Fin (N - n + 1) → K := Sum.elim y X'' with h_step_hyp_52626
  have h_step_hyp_44360 : ∀ q, aeval v (Ψ q) = ev q := by
    intro q
    have : (aeval v).toRingHom.comp Ψ = ev := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [h_step_hyp_60654, h_step_hyp_18638, hφ, aeval_rename, h_step_hyp_52626]
      · intro j
        simp [h_step_hyp_60654, h_step_hyp_18638, h_step_hyp_52626, h_step_hyp_56816, h_step_hyp_40498]
    exact RingHom.congr_fun this q
  have h_step_hyp_4002 : ∀ (z : Fin (N - n + 1)) q, pderiv (Sum.inr (Sum.inr z)) (Ψ q) =
      ∑ j, Ψ (pderiv j q) * (if ξ j = Sum.inr z then 1 else 0) := by
    intro z q
    rw [h_step_hyp_60654, deriv_sum_eq_of_mvpoly_poly_lem_66 _ _ _ (fun r => deriv_eq_zero_of_mvpoly_poly_lem_8 _ r)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp [pderiv_X, Pi.single_apply]
  have h_deriv_hyp_10 : ∀ q, pderiv (Sum.inr (Sum.inr 0)) (Ψ q) = 0 := by
    intro q
    rw [h_step_hyp_4002]
    simp [h_ne_zero_hyp_416]
  have h_deriv_hyp_16 : ∀ l q, pderiv (Sum.inr (Sum.inr l.succ)) (Ψ q) = Ψ (pderiv (e l) q) := by
    intro l q
    rw [h_step_hyp_4002, Finset.sum_eq_single (e l)]
    · simp [h_step_hyp_57360]
    · intro j _ hj
      have coeff_ne_zero_of_val_lem : ¬ ξ j = Sum.inr l.succ := fun h => hj (hξ j l h)
      simp [coeff_ne_zero_of_val_lem]
    · simp
  set ρ : Fin (N - n + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    Fin.cons (X (Sum.inr (Sum.inr 0)) * Ψ h_matrix_det_eq_hyp_8 - 1) (fun k => Ψ (Gc k)) with h_step_hyp_49854
  have hvw : v (Sum.inr (Sum.inr 0)) = δ⁻¹ := by simp [h_step_hyp_52626, h_step_hyp_7464]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, aeval v (ρ i) = 0 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [h_step_hyp_49854, Fin.cons_zero, map_sub, map_mul, aeval_X, map_one, h_step_hyp_44360, hvw]
      rw [← h_step_hyp_59250, inv_mul_cancel₀ prop_fld_1244, sub_self]
    · simp only [h_step_hyp_49854, Fin.cons_succ, h_step_hyp_44360, zmodDef_48]
  set M := Matrix.of fun i j : Fin (N - n + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ i) with hM
  have diff_det_eq_of_matrix_lem_6 : aeval v M.det = δ * δ := by
    rw [AlgHom.map_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol : ∀ k : Fin (N - n), (aeval v).mapMatrix M k.succ 0 = 0 := by
      intro k
      simp [hM, h_step_hyp_49854, h_deriv_hyp_10]
    have h_step_hyp_49946 : (aeval v).mapMatrix M 0 0 = δ := by
      simp [hM, h_step_hyp_49854, Derivation.leibniz, h_deriv_hyp_10, h_step_hyp_44360, h_step_hyp_59250]
    have h_step_hyp_22058 : (((aeval v).mapMatrix M).submatrix (Fin.succAbove 0) Fin.succ).det = δ := by
      rw [h_step_hyp_59250, h_eq_hyp_5818, RingHom.map_det]
      congr 1
      ext k l
      simp [hM, h_step_hyp_49854, h_deriv_hyp_16, h_step_hyp_44360]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h_step_hyp_49946, h_step_hyp_22058,
      Fin.val_zero, pow_zero, one_mul]
  have hunit : aeval v (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)) * M.det) = 1 := by
    rw [map_mul, diff_det_eq_of_matrix_lem_6, map_mul, aeval_X, hvw]
    field_simp
  have h_mem_hyp_2526 : gen (Sum.elim y X'') = ⊤ := by
    rw [eq_top_iff, ← htop]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨i, rfl⟩
    rcases i with i | j
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · have h1 : X'' (ξ j) ∈ gen (Sum.elim y X'') :=
        IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr (ξ j), rfl⟩
      rw [h_step_hyp_56816] at h1
      have h2 := sub_mem h1 (intCast_mem (gen (Sum.elim y X'')) (submoduleDef_248 j))
      simpa [h_step_hyp_40498] using h2
  have coeff_ne_zero_of_val_lem : ∀ i, X'' i ≠ 0 := by
    rintro (i | z)
    · simp only [h_step_hyp_7464, Sum.elim_inl, h_step_hyp_42056]
      by_cases h : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := h
        rw [ι.injective.extend_apply]
        exact h_log_height_le_hyp_4 _
      · rw [Function.extend_apply' _ _ _ h]
        exact one_ne_zero
    · refine Fin.cases ?_ (fun l => ?_) z
      · simp [h_step_hyp_7464, prop_fld_1244]
      · simp [h_step_hyp_7464, h_log_height_le_hyp_4]
  refine ⟨⟨N - n + 1, X'', ρ, X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)), coeff_ne_zero_of_val_lem, witt_subspace_prop_of_mvpoly_poly_lem_138,
    hunit, h_mem_hyp_2526⟩, ?_⟩
  intro O h_mem_hyp_2612 h_eq_hyp_5250 h_mem_hyp_48 i
  change X'' i ∈ O
  have h_mem_hyp_2454 : ∀ j, x' j ∈ O := fun j => add_mem (h_eq_hyp_5250 j) (intCast_mem O _)
  have h_mem_hyp_2402 : δ⁻¹ ∈ O := by
    rw [hδ, mul_inv, ← inv_pow]
    exact mul_mem (pow_mem (h_mem_hyp_2612 _ (inv_mem (artin_galois_mem_of_mvpoly_poly_lem_112 y Dc))) _) h_mem_hyp_48
  rcases i with i | z
  · simp only [h_step_hyp_7464, Sum.elim_inl, h_step_hyp_42056]
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact h_mem_hyp_2454 _
    · rw [Function.extend_apply' _ _ _ h]
      exact one_mem O
  · refine Fin.cases ?_ (fun l => ?_) z
    · simpa [h_step_hyp_7464] using h_mem_hyp_2402
    · simpa [h_step_hyp_7464] using h_mem_hyp_2454 (e l)

end Arithmetic2.V.SchemeSetting
