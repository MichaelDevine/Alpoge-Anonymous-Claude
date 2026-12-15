import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceStruct70Part2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville NumberField WittSubspaceNs70

namespace WittSubspaceNs224

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_226 : 2 ≤ finrankExpDef_2 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ discrFinrankLogDef_4 F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hr
  unfold finrankExpDef_2
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem log_ne_zero_lem_22 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem witt_subspace_ne_zero_lem_192 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem log_abs_eq_lem_14 {x : 𝓞 F} (hx : x ≠ 0) :
    artinGaloisDef (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold artinGaloisDef
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (witt_subspace_ne_zero_lem_192 hx)

theorem witt_subspace_eq_lem_1854 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm
  rw [log_abs_eq_lem_14 (mul_ne_zero ha hb), log_abs_eq_lem_14 ha, log_abs_eq_lem_14 hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast witt_subspace_ne_zero_lem_192 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast witt_subspace_ne_zero_lem_192 hb)

theorem finrank_abs_le_lem_4 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem finrank_le_lem_330 (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm artinGaloisDef logHeightFinrankDef_2
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_abs_le_lem_4 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem witt_subspace_le_of_inf_place_lem_12 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_exp_le_lem_52 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHeightFinrankDef_2 x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_exp_eq_lem_2 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end WittSubspaceNs224

open WittSubspaceNs224 in
theorem witt_subspace_eq_lem_2600 (h₁ : ExpStruct26) (h₂ : LogNormStruct4) : LogNormStruct := by
  intro F _ _ u hu
  obtain ⟨v, core_arithmetic_eq_lem_15176, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v core_arithmetic_eq_lem_15176
  have hμ : 2 ≤ finrankExpDef_2 F := finrank_le_lem_226
  have hcu : 1 ≤ Real.exp (logNorm u) := Real.one_le_exp (log_ne_zero_lem_22 u)
  have h_exp_le_hyp_16 : 1 ≤ Real.exp (logNorm v) := Real.one_le_exp (log_ne_zero_lem_22 v)
  obtain ⟨h_step_hyp_39754, h_le_hyp_5316, h_log_hyp_72, h_step_hyp_26092⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_step_hyp_33772, -, h_step_hyp_33158⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExpDef_2 F := by linarith
  have h_log_le_hyp_782 : logNorm v ≤ Real.log (3 * finrankExpDef_2 F) := by
    have := h_step_hyp_26092
    rw [witt_subspace_eq_lem_1854 hu core_arithmetic_eq_lem_15176, log_exp_eq_lem_2 (by positivity)] at this
    linarith
  have h_exp_hyp_158 : Real.exp (logNorm v) ≤ 3 * finrankExpDef_2 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExpDef_2 F)]
    exact Real.exp_le_exp.mpr h_log_le_hyp_782
  have h_exp_hyp_140 : 3 * finrankExpDef_2 F * Real.exp (logNorm v) ≤ 9 * finrankExpDef_2 F ^ 2 := by nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (3 * finrankExpDef_2 F) ≤ Real.log (9 * finrankExpDef_2 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero core_arithmetic_eq_lem_15176 hV, h_step_hyp_39754, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_exp_eq_lem_2 hμ0] at h_log_hyp_72
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExpDef_2 F)
    linarith
  ·
    have h := log_exp_le_lem_52 (by nlinarith) h_le_hyp_5316
    rw [log_exp_eq_lem_2 (by positivity)] at h
    linarith [finrank_le_lem_330 u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have h_step_hyp_13384 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExpDef_2 F * m := by
      intro w
      have h_eq_hyp_8038 := (hU w).1
      have h_eq_hyp_8578 := (hM w).2
      have hwu : w (u : F) ≤ m := (inf_place_le_lem_24 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_eq_hyp_8038 h_eq_hyp_8578
      rw [map_mul] at h_eq_hyp_8038 h_eq_hyp_8578
      have h1 : finrankExpDef_2 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExpDef_2 F * w (V : F) ≤ finrankExpDef_2 F * (9 * finrankExpDef_2 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := log_exp_le_lem_52 (by nlinarith) (witt_subspace_le_of_inf_place_lem_12 h_step_hyp_13384)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact log_exp_le_lem_52 (by nlinarith) (h_step_hyp_33772.trans h_exp_hyp_140)
  · exact h_step_hyp_33158.trans (Real.log_le_log (by positivity) h_exp_hyp_140)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private lemma matrix_linear_eq_lem_11036 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : ConvexMeasureNs106 (fun _ : ι => n) → ConvexMeasureNs106 (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p ω' (a.mapDomain e) = c * deg_ne_lem p ω a := by
  unfold deg_ne_lem
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [val_iff_lem_160, he, hω, nsmul_eq_mul]
  ring

private lemma supp_exists_lem_10 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem polynomial_rings_eq_lem_1960 : IsPrimeLePred28 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 _ G hd
    have h : deg_ne_lem p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (matrix_linear_eq_lem_11036 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 _ G hd
    have h : γ ≤ deg_ne_lem p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (matrix_linear_eq_lem_11036 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs970

theorem coeff_eq_of_prime_lem_16 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    wittSubspaceDef_466 K n f ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) =
        (threeSiteGhzOrWittVar p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end WittSubspaceNs970

theorem witt_subspace_eq_lem_480 : IsPrimeEqPred34 := by
  intro p _ K _ ι ι' n f l
  rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow, WittSubspaceNs970.coeff_eq_of_prime_lem_16]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs900

theorem witt_mvpoly_poly_prop_lem_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (wittSubspaceDef_466 K n f).toRingHom (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) =
        threeSiteGhzOrWittVar p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · simp only [wittSubspaceDef_466, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem combinatorics_graph_eq_lem_32 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (wittSubspaceDef_466 K n f).toRingHom (WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, wittSubspaceDef_466]

end WittSubspaceNs900

theorem mvpoly_poly_abs_eq_lem_26 : IsWittMvpolyPolyEqPred6 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, WittSubspaceNs900.combinatorics_graph_eq_lem_32]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, WittSubspaceNs900.witt_mvpoly_poly_prop_lem_12]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs1050

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem witt_eq_lem_238 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : ArtinGaloisNs1088 p κ S) (G : CoreArithmeticNs16 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem witt_subspace_eq_of_witt_lem_38 (h₂ : IsPrimeEqPred114) (f : ι → ι') (e : κ → κ') (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n))
    (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (wittSubspaceDef_466 K n f).toRingHom (r i))
    (G : CoreArithmeticNs16 K fun _ : κ => n) :
    wittSubspaceDef_466 K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (wittSubspaceDef_466 K n e G) := by
  rw [h₂ p K (CoreArithmeticNs16 K fun _ : ι' => n) κ κ' n e r' G, witt_eq_lem_238]
  have core_arithmetic_eq_of_has_deriv_lem_2 : (fun i => r' (e i)) = fun i => WittVector.map (wittSubspaceDef_466 K n f).toRingHom (r i) := funext hr
  rw [core_arithmetic_eq_of_has_deriv_lem_2]

end WittSubspaceNs1050

open WittSubspaceNs1050 in
theorem witt_subspace_eq_lem_2678 (h₁ : IsPrimeLePred28) (h₂ : IsPrimeEqPred114) : WittSubspaceNs1050 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨h_step_hyp_26470, h_step_hyp_41426⟩ := hG
  refine ⟨wittSubspaceDef_466 K n e G, ⟨?_, ?_⟩, (witt_subspace_eq_of_witt_lem_38 h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, h_step_hyp_26470, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_step_hyp_41426, rfl⟩
    rw [one_mul] at h
    have hmono : IsSubmoduleAbsLePred p (fun _ : κ' => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold IsSubmoduleAbsLePred
      exact restrictSupport_mono K fun a (ha : deg_ne_lem p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceDegreesNs6

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_supp_lem_8 {v : ConvexMeasureNs106 dep} {k : ℕ} {a : CombinatoricsGraphNs4 dep} (ha : a ∈ ((X v ^ k : CoreArithmeticNs16 K dep)).support) :
    deg_ne_lem p 1 a = k * val_iff_lem_160 p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_subspace_mem_lem_394 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

def IsPrimeCoeffLtPred {n : ℕ} (hn : 0 < n) (l : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, 0), hn⟩

theorem witt_subspace_eq_lem_144 {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * val_iff_lem_160 p (IsPrimeCoeffLtPred hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [val_iff_lem_160, IsPrimeCoeffLtPred, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem witt_subspace_eq_of_supp_lem_4 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : CombinatoricsGraphNs4 fun _ : ι => n}
    (ha : a ∈ ((X (IsPrimeCoeffLtPred hn l) ^ (p ^ (n - 1) * t) : CoreArithmeticNs16 K fun _ : ι => n)).support) :
        deg_ne_lem p 1 a = t := by
  rw [witt_subspace_eq_of_supp_lem_8 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, witt_subspace_eq_lem_144, mul_one]

theorem witt_subspace_mem_lem_622 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (IsPrimeCoeffLtPred hn l) ^ p ^ (n - 1) : CoreArithmeticNs16 K fun _ : ι => n) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 1 := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [witt_subspace_eq_of_supp_lem_4 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem witt_subspace_eq_lem_2702 (hn : 0 < n) (l : ν) :
    IsPolynomialRingsExistsPred102 p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) = X (IsPrimeCoeffLtPred hn l) ^ p ^ (n - 1) := by
  simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, IsPrimeCoeffLtPred, hn]

theorem witt_coeff_eq_lem_100 (hn : 0 < n) (m : WittSubspaceNs46 p) (a b c : ν) :
    (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (IsPrimeCoeffLtPred hn a) - X (IsPrimeCoeffLtPred hn b) * X (IsPrimeCoeffLtPred hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, threeSiteGhzOrWittVar, IsPrimeCoeffLtPred, hn]

theorem witt_subspace_mem_lem_332 {γ : ℝ} (N : ℕ) {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) :
    (N : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n) * Q ∈ IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_mem_lem_98 (hn : 0 < n) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (abs_exists_of_submodule_lem_2 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ submoduleAbsDef_20 p
        (MatrixLinearNs370.AlgClosureLoc6 p) n k' r := by
  rw [← pow_mul, submoduleAbsDef_20]
  refine ⟨X (IsPrimeCoeffLtPred hn i) ^ (p ^ (n - 1) * t),
      ⟨supp_iff_lem_72.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩, ?_⟩
  · rw [witt_subspace_eq_of_supp_lem_4 hn i t ha]; exact_mod_cast ht
  · rw [witt_subspace_eq_of_supp_lem_4 hn i t ha]; exact_mod_cast abs_exists_of_submodule_lem_2
  · change ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r (X (IsPrimeCoeffLtPred hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end WittSubspaceDegreesNs6

open WittSubspaceDegreesNs6 in
theorem coeff_eq_lem_588 : WittSubspaceDegreesNs6 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [witt_subspace_eq_lem_2702 hn a, witt_subspace_eq_lem_2702 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (IsPrimeCoeffLtPred hn a) - X (IsPrimeCoeffLtPred hn b) * X
      (IsPrimeCoeffLtPred hn c) := by
    rw [hr, witt_coeff_eq_lem_100 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_coeff_sum_eq_hyp_2 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (IsPrimeCoeffLtPred hn a) ^ p ^ (n - 1) -
      X (IsPrimeCoeffLtPred hn b) ^ p ^ (n - 1) * X (IsPrimeCoeffLtPred hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (IsPrimeCoeffLtPred hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (IsPrimeCoeffLtPred hn b) ^ p ^ (n - 1) * X
          (IsPrimeCoeffLtPred hn c) ^ p ^ (n - 1)) := by
    rw [h_coeff_sum_eq_hyp_2, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have core_arithmetic_eq_lem_3266 : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := witt_subspace_mem_lem_622 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) hn b
  have hc := witt_subspace_mem_lem_622 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | matrix_linear_exists_lem_1318
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_332 _ (abs_mem_lem_232 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (coeff_mem_lem_98 hn r i matrix_linear_exists_lem_1318 (k' := k') (by omega))) ?_
    refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_332 _ (abs_mem_lem_232 (witt_subspace_mem_lem_190 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub core_arithmetic_eq_lem_3266] at this ⊢
    linarith
end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10

end
