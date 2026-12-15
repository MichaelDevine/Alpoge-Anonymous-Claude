module
public import Proofs.PolynomialRings.ModularFormCombinatoricsGraphNs836

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic Polynomial Filter Topology
open scoped MatrixGroups

private noncomputable def prodDef_136 (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24

private lemma core_arithmetic_eq_lem_5004 (N : ℕ) :
    (prodDef_136 ℤ N).map (Int.castRingHom ℂ) = prodDef_136 ℂ N := by
  simp [prodDef_136, Polynomial.map_prod]

private lemma core_arithmetic_dvd_lem_130 {R : Type*} [CommRing R] {m : ℕ} {a b : R[X]}
    (ha : X ^ m ∣ a - 1) (hb : X ^ m ∣ b - 1) : X ^ m ∣ a * b - 1 := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hb a) ha

private lemma coeff_eq_lem_374 {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) :
    (prodDef_136 R N).coeff n = (prodDef_136 R n).coeff n := by
  have hfac : ∀ i ∈ Finset.Ico n N, X ^ (n + 1) ∣ (1 - X ^ (i + 1) : R[X]) ^ 24 - 1 := by
    intro i hi
    have h1 : X ^ (n + 1) ∣ (1 - X ^ (i + 1) : R[X]) - 1 := by
      rw [sub_sub_cancel_left, dvd_neg]
      exact pow_dvd_pow X (by simp at hi; omega)
    have h_le_hyp_12202 := sub_dvd_pow_sub_pow (1 - X ^ (i + 1) : R[X]) 1 24
    rw [one_pow] at h_le_hyp_12202
    exact h1.trans h_le_hyp_12202
  have htail : X ^ (n + 1) ∣ (∏ i ∈ Finset.Ico n N, (1 - X ^ (i + 1) : R[X]) ^ 24) - 1 :=
    Finset.prod_induction _ (fun p ↦ X ^ (n + 1) ∣ p - 1)
      (fun _ _ ha hb ↦ core_arithmetic_dvd_lem_130 ha hb) (by simp) hfac
  have hsplit : prodDef_136 R N = prodDef_136 R n +
      prodDef_136 R n * ((∏ i ∈ Finset.Ico n N, (1 - X ^ (i + 1) : R[X]) ^ 24) - 1) := by
    simp only [prodDef_136, ← Finset.prod_range_mul_prod_Ico _ h]
    ring
  rw [hsplit, coeff_add, add_eq_left]
  obtain ⟨p, hp⟩ := dvd_mul_of_dvd_right htail (prodDef_136 R n)
  simp [hp, coeff_X_pow_mul']

private lemma deriv_eq_lem_208 (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x ↦ p.eval x) = fun x ↦ (derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply', Polynomial.deriv]

private lemma coeff_eq_lem_632 (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x ↦ p.eval x) 0 = k.factorial * p.coeff k := by
  rw [deriv_eq_lem_208]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

private lemma tendsto_prod_prop_lem_2 :
    TendstoLocallyUniformlyOn (fun N q ↦ (prodDef_136 ℂ N).eval q)
      (fun q ↦ q * ∏' i, (1 - q ^ (i + 1)) ^ 24) atTop (Metric.ball 0 1) := by
  have mvpoly_poly_tot_deg_le_lem_206 : TendstoLocallyUniformlyOn (fun N q ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)))
      (fun q ↦ ∏' i, (1 - q ^ (i + 1))) atTop (Metric.ball (0 : ℂ) 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
      |>.tendstoLocallyUniformlyOn_finsetRange
  have hcont := differentiableOn_tprod_one_sub_pow.continuousOn
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun N q ↦ (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ (∏' i, (1 - q ^ (i + 1))) ^ k) atTop (Metric.ball (0 : ℂ) 1) := by
    intro k
    induction k with
    | zero =>
      exact fun _ hu _ _ ↦ ⟨_, self_mem_nhdsWithin,
        .of_forall fun _ _ _ ↦ by simpa using refl_mem_uniformity hu⟩
    | succ k ih =>
      simp only [pow_succ]
      exact ih.fun_mul₀ mvpoly_poly_tot_deg_le_lem_206 (hcont.pow k) hcont
  have coreArithmeticDef_2274 : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) ↦ q) (fun q ↦ q) atTop
      (Metric.ball (0 : ℂ) 1) :=
    fun _ hu _ _ ↦ ⟨_, self_mem_nhdsWithin, .of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩
  refine ((coreArithmeticDef_2274.fun_mul₀ (deriv_coeff_nat_deg_le_lem_6 24) continuousOn_id (hcont.pow 24)).congr fun N q _ ↦ ?_).congr_right
    fun q hq ↦ ?_
  · simp [prodDef_136, eval_prod, Finset.prod_pow]
  · simp only
    rw [(multipliable_one_sub_pow (by simpa using hq)).tprod_pow]

theorem discr_coeff_eq_lem_2 (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 ModularForm.discriminant).coeff n = z := by
  refine ⟨(prodDef_136 ℤ n).coeff n, ?_⟩
  have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hderiv : ∀ k N, DifferentiableOn ℂ
      (iteratedDeriv k fun q ↦ (prodDef_136 ℂ N).eval q) (Metric.ball 0 1) := by
    intro k N
    rw [deriv_eq_lem_208]
    exact Polynomial.differentiableOn _
  have hlim : ∀ k, TendstoLocallyUniformlyOn
      (fun N ↦ iteratedDeriv k fun q ↦ (prodDef_136 ℂ N).eval q)
      (iteratedDeriv k fun q ↦ q * ∏' i, (1 - q ^ (i + 1)) ^ 24) atTop (Metric.ball 0 1) := by
    intro k
    induction k with
    | zero => simpa using tendsto_prod_prop_lem_2
    | succ k ih =>
      simpa only [iteratedDeriv_succ, Function.comp_def] using
        ih.deriv (.of_forall (hderiv k)) Metric.isOpen_ball
  have hconst : Tendsto (fun N ↦ iteratedDeriv n (fun q ↦ (prodDef_136 ℂ N).eval q) 0)
      atTop (𝓝 (n.factorial * (prodDef_136 ℂ n).coeff n)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩)
    dsimp only
    rw [coeff_eq_lem_632, coeff_eq_lem_374 hN]
  have heq : iteratedDeriv n (cuspFunction 1 ModularForm.discriminant) 0 =
      n.factorial * (prodDef_136 ℂ n).coeff n := by
    rw [(discriminant_cuspFunction_eqOn.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds hmem)).iteratedDeriv_eq n]
    exact tendsto_nhds_unique ((hlim n).tendsto_at hmem) hconst
  rw [qExpansion_coeff, heq, ← core_arithmetic_eq_lem_5004, coeff_map, eq_intCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end ModularForm
