module
public import Proofs.NumberField.NumberFieldPlacePoly33

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open Complex

private lemma complex_compact_lem (n : ℕ) : IsCompact {x : Fin n → ℂ | complexNormDef_5 x} := by
  have h : {x : Fin n → ℂ | complexNormDef_5 x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [complexNormDef_5, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

private lemma complex_continuous_lem_10 {n : ℕ} (k : Fin n) (p : ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => x k ^ p) {x | complexNormDef_5 x} :=
  (continuous_apply k).continuousOn.zpow₀ p fun x hx => Or.inl fun h => by
    have h1 : ‖x k‖ = 1 := hx k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1

private lemma complex_continuous_lem_18 {n : ℕ} (b : Fin n → ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => complexProdDef_11 x b) {x | complexNormDef_5 x} := by
  unfold complexProdDef_11
  exact continuousOn_finsetProd _ fun k _ => complex_continuous_lem_10 k (b k)

private lemma continuous_of_complex_lem_11 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (D : ℕ)
    (t : ℝ) :
    ContinuousOn (fun x => (complexSumDef_74 c e x).re + t * complexSumDef_22 D x) {x | complexNormDef_5 x} := by
  unfold complexSumDef_74 complexSumDef_22
  refine ContinuousOn.add (continuous_re.comp_continuousOn ?_) (continuousOn_const.mul ?_)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (complex_continuous_lem_18 _)
  · exact continuousOn_finsetSum _ fun k _ => continuous_re.comp_continuousOn
      ((complex_continuous_lem_10 k _).add (complex_continuous_lem_10 k _))

private def complexDef_372 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) : Fin n → ℂ :=
  fun k => x k * cexp (θ * ((δ k : ℂ) * I))

private lemma of_complex_lem_593 {n : ℕ} {x : Fin n → ℂ} (hx : complexNormDef_5 x) (δ : Fin n → ℤ)
    (θ : ℝ) : complexNormDef_5 (complexDef_372 x δ θ) := by
  intro k
  have h : (θ : ℂ) * ((δ k : ℂ) * I) = ((θ * δ k : ℝ) : ℂ) * I := by push_cast; ring
  change ‖x k * cexp (θ * ((δ k : ℂ) * I))‖ = 1
  rw [norm_mul, hx k, h, norm_exp_ofReal_mul_I, one_mul]

private lemma eq_of_complex_lem_991 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) : complexDef_372 x δ 0 = x := by
  funext k
  simp [complexDef_372]

private lemma complex_eq_lem_701 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) (k : Fin n)
    (p : ℤ) : complexDef_372 x δ θ k ^ p = x k ^ p * cexp (θ * (((p * δ k : ℤ) : ℂ) * I)) := by
  change (x k * cexp (θ * ((δ k : ℂ) * I))) ^ p = _
  rw [mul_zpow, ← exp_int_mul]
  congr 2
  push_cast
  ring

private lemma complex_sum_lem_42 {n : ℕ} (x : Fin n → ℂ) (δ b : Fin n → ℤ) (θ : ℝ) :
    complexProdDef_11 (complexDef_372 x δ θ) b =
      complexProdDef_11 x b * cexp (θ * (((∑ k, b k * δ k : ℤ) : ℂ) * I)) := by
  simp only [complexProdDef_11, complex_eq_lem_701, Finset.prod_mul_distrib, ← exp_sum]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma deriv_sum_mem_of_complex_lem {ι : Type*} (S : Finset ι) (a r : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => ∑ i ∈ S, a i * cexp (θ * (r i * I)))
      (∑ i ∈ S, a i * (r i * I)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (r i * I)) (1 * (r i * I)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _
  simpa using h1.cexp.const_mul (a i)

private lemma complex_sum_eq_lem_76 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    complexSumDef_74 c e (complexDef_372 x δ θ) = ∑ i, c i * complexProdDef_11 x (e i) *
      cexp (θ * (((∑ k, e i k * δ k : ℤ) : ℂ) * I)) := by
  simp only [complexSumDef_74, complex_sum_lem_42, mul_assoc]

private lemma complex_sum_lem_32 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    complexSumDef_22 D (complexDef_372 x δ θ) =
      (∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
        ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I))).re := by
  simp only [complexSumDef_22, complex_eq_lem_701, ← Finset.sum_add_distrib, re_sum]

private lemma complex_eq_of_norm_lem {z : ℂ} (hz : ‖z‖ = 1) (D : ℕ) :
    z ^ (-(D : ℤ)) = (starRingEnd ℂ) (z ^ (D : ℤ)) := by
  have h : normSq (z ^ (D : ℤ)) = 1 := by
    rw [normSq_eq_norm_sq, norm_zpow, hz, one_zpow, one_pow]
  rw [zpow_neg, inv_def, h, inv_one, ofReal_one, mul_one]

private lemma complex_eq_lem_428 (S w : ℂ) (D : ℕ) {t : ℝ} (ht : 0 < t) (hD : D ≠ 0)
    (h1 : (I * S).im = 0) (h2 : (I * S + t * (I * D * (w - (starRingEnd ℂ) w))).re = 0) :
    w - (starRingEnd ℂ) w = -(1 / (t * D)) * S := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  simp at h1 h2
  apply Complex.ext
  · simp [h1]
  · simp [h1]
    field_simp
    linarith

theorem aux_lem_19751 : complexSumDef_72 := by
  intro s m c e h_step_38824 D t ht
  have aux_sym_8036 : ({x | complexNormDef_5 x} : Set (Fin s → ℂ)).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  obtain ⟨x, h_step_14262, aux_sym_2099⟩ :=
    (complex_compact_lem s).exists_isMinOn aux_sym_8036 (continuous_of_complex_lem_11 c e D t)
  refine ⟨x, h_step_14262, fun y hy => aux_sym_2099 hy, fun j => ?_⟩
  set S := ∑ i, (e i j : ℂ) * c i * complexProdDef_11 x (e i) with hS
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  set δ : Fin s → ℤ := Pi.single j 1 with hδ
  have hsum : ∀ b : Fin s → ℤ, ∑ k, b k * δ k = b j := by
    intro b
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
  set F : ℝ → ℂ := fun θ => complexSumDef_74 c e (complexDef_372 x δ θ) with hF
  have h_step_55963 : HasDerivAt F (I * S) 0 := by
    have h := deriv_sum_mem_of_complex_lem Finset.univ (fun i => c i * complexProdDef_11 x (e i))
      (fun i => ((∑ k, e i k * δ k : ℤ) : ℂ))
    simp only [hsum] at h
    convert h using 1
    · funext θ
      simp only [hF, complex_sum_eq_lem_76, hsum]
    · rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  set P : ℝ → ℂ := fun θ =>
    ∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
      ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I)) with hP
  have h_step_28935 : HasDerivAt P (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ)))) 0 := by
    have h := (deriv_sum_mem_of_complex_lem Finset.univ (fun k => x k ^ (D : ℤ))
      (fun k => (((D : ℤ) * δ k : ℤ) : ℂ))).add
      (deriv_sum_mem_of_complex_lem Finset.univ (fun k => x k ^ (-(D : ℤ)))
      (fun k => ((-(D : ℤ) * δ k : ℤ) : ℂ)))
    convert h using 1
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk],
      Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
    ring
  have hG : HasDerivAt (fun θ => (F θ + t * P θ).re)
      ((I * S + t * (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ))))).re) 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h_step_55963.add (h_step_28935.const_mul (t : ℂ)))
  have hloc : IsLocalMin (fun θ => (F θ + t * P θ).re) 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have key : ∀ θ' : ℝ, (F θ' + t * P θ').re =
        (complexSumDef_74 c e (complexDef_372 x δ θ')).re + t * complexSumDef_22 D (complexDef_372 x δ θ') := by
      intro θ'
      simp only [hF, hP, complex_sum_lem_32, add_re, re_ofReal_mul]
    change (F 0 + t * P 0).re ≤ (F θ + t * P θ).re
    rw [key, key, eq_of_complex_lem_991]
    exact aux_sym_2099 (of_complex_lem_593 h_step_14262 δ θ)
  have h2 := hloc.hasDerivAt_eq_zero hG
  have h1 : (I * S).im = 0 := by
    have hc : HasDerivAt (fun θ => (F θ).im) (I * S).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h_step_55963
    have hz : (fun θ => (F θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact h_step_38824 _ (of_complex_lem_593 h_step_14262 δ θ)
    rw [hz] at hc
    exact hc.unique (hasDerivAt_const _ _)
  rw [complex_eq_of_norm_lem (h_step_14262 j)] at h2 ⊢
  exact complex_eq_lem_428 S _ D ht hD.ne' h1 h2

end aux_sym_5167.AuxNs191.AuxNs380
