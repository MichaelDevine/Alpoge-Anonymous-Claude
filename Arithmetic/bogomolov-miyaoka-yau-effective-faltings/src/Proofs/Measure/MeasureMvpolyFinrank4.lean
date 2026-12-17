import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private def auxDef_3049 {N r : ℕ} (ξ : Fin r → AuxStruct22 N) (v : AuxStruct22 N) : ℝ :=
  ∑ i, (Real.log (aux_sym_1914 (v - ξ i)) - Real.log (1 + aux_sym_1914 v))

private lemma aux_sym_7220 {N : ℕ} (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma aux_eq_lem_7886 {N : ℕ} (v : AuxStruct22 N) : aux_sym_1914 (-v) = aux_sym_1914 v := by
  unfold AuxNs5459.aux_sym_1914
  simp

private lemma aux_le_lem_837 {N : ℕ} (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  unfold AuxNs5459.aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_le_lem_191 {N : ℕ} (v : AuxStruct22 N) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have h : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = aux_sym_1914 v := Real.sq_sqrt (aux_sym_7220 v)

private lemma aux_le_lem_1342 {N : ℕ} (a b : AuxStruct22 N) : aux_sym_1914 (a - b) ≤ 2 * aux_sym_1914 a + 2 * aux_sym_1914 b := by
  unfold AuxNs5459.aux_sym_1914
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(a - b) i‖ ≤ ‖a i‖ + ‖b i‖ := by simpa using norm_sub_le (a i) (b i)
  nlinarith [norm_nonneg ((a - b) i), norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

private lemma aux_le_lem_1588 {N : ℕ} (v b : AuxStruct22 N) : aux_sym_1914 (v - b) ≤ 2 * (1 + aux_sym_1914 b) * (1 + aux_sym_1914 v) := by
  have := aux_le_lem_1342 v b
  nlinarith [aux_sym_7220 v, aux_sym_7220 b, mul_nonneg (aux_sym_7220 v) (aux_sym_7220 b)]

private lemma aux_le_lem_3060 {N : ℕ} (v b : AuxStruct22 N) : 1 + aux_sym_1914 v ≤ 2 * (1 + aux_sym_1914 b) * (1 + aux_sym_1914 (v - b)) := by
  have h := aux_le_lem_1342 (v - b) (-b)
  rw [sub_neg_eq_add, sub_add_cancel, aux_eq_lem_7886] at h
  nlinarith [aux_sym_7220 (v - b), aux_sym_7220 b, mul_nonneg (aux_sym_7220 (v - b)) (aux_sym_7220 b)]

private lemma exp_prod_eq_lem {N r : ℕ} (ξ : Fin r → AuxStruct22 N) (v : AuxStruct22 N) (aux_sym_6589 : ∀ i, 0 < aux_sym_1914 (v - ξ i)) :
    Real.exp (auxDef_3049 ξ v) = ∏ i, aux_sym_1914 (v - ξ i) / (1 + aux_sym_1914 v) := by
  have h1 : 0 < 1 + aux_sym_1914 v := by linarith [aux_sym_7220 v]
  unfold auxDef_3049
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log (aux_sym_6589 i), Real.exp_log h1]

private lemma log_sum_le_lem_61 {N r : ℕ} (ξ : Fin r → AuxStruct22 N) (v : AuxStruct22 N) (aux_sym_6589 : ∀ i, 0 < aux_sym_1914 (v - ξ i)) :
    auxDef_3049 ξ v ≤ ∑ j, Real.log (2 * (1 + aux_sym_1914 (ξ j))) ∧
      ∀ i, auxDef_3049 ξ v ≤ Real.log (aux_sym_1914 (v - ξ i)) + ∑ j, Real.log (2 * (1 + aux_sym_1914 (ξ j))) := by
  have h_step_52700 : 0 < 1 + aux_sym_1914 v := by linarith [aux_sym_7220 v]
  have h_step_12338 : ∀ j, Real.log (aux_sym_1914 (v - ξ j)) - Real.log (1 + aux_sym_1914 v) ≤ Real.log (2 * (1 + aux_sym_1914 (ξ j))) := by
    intro j
    have hK : 0 < 2 * (1 + aux_sym_1914 (ξ j)) := by linarith [aux_sym_7220 (ξ j)]
    rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' h_step_52700.ne']
    exact Real.log_le_log (aux_sym_6589 j) (aux_le_lem_1588 v (ξ j))
  have hK : ∀ j, 0 ≤ Real.log (2 * (1 + aux_sym_1914 (ξ j))) := fun j =>
    Real.log_nonneg (by linarith [aux_sym_7220 (ξ j)])
  have hle : ∀ j, Real.log (aux_sym_1914 (v - ξ j)) - Real.log (1 + aux_sym_1914 v) ≤ Real.log (aux_sym_1914 (v - ξ j)) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + aux_sym_1914 v by linarith [aux_sym_7220 v])
    linarith
  unfold auxDef_3049
  refine ⟨Finset.sum_le_sum fun j _ => h_step_12338 j, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, (Real.log (aux_sym_1914 (v - ξ j)) - Real.log (1 + aux_sym_1914 v)) ≤
      ∑ j, Real.log (2 * (1 + aux_sym_1914 (ξ j))) :=
    (Finset.sum_le_sum fun j _ => h_step_12338 j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hK j)
  linarith [hle i]

private lemma norm_exp_le_lem_22 {N r : ℕ} (ξ : Fin r → AuxStruct22 N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ v, (∀ i, 0 < aux_sym_1914 (v - ξ i)) →
      ((∀ j, ρ ≤ ‖v - ξ j‖) → c ≤ Real.exp (auxDef_3049 ξ v)) ∧
      ∀ i, ‖v - ξ i‖ < ρ → (∀ j, j ≠ i → ρ ≤ ‖v - ξ j‖) → c * ‖v - ξ i‖ ^ 2 ≤ Real.exp (auxDef_3049 ξ v) := by
  have hK : ∀ j, 0 < 2 * (1 + aux_sym_1914 (ξ j)) := fun j => by linarith [aux_sym_7220 (ξ j)]
  have h_step_18911 : 0 < ρ ^ 2 := pow_pos hρ 2
  have h_step_21019 : 0 < 1 + N * ρ ^ 2 := by positivity
  set b : Fin r → ℝ := fun j =>
    min (ρ ^ 2 / ((1 + ρ ^ 2) * (2 * (1 + aux_sym_1914 (ξ j))))) (1 / (2 * (1 + aux_sym_1914 (ξ j)) * (1 + N * ρ ^ 2))) with h_step_42297
  have hb : ∀ j, 0 < b j := fun j =>
    lt_min (div_pos h_step_18911 (mul_pos (by positivity) (hK j))) (div_pos one_pos (mul_pos (hK j) h_step_21019))
  refine ⟨∏ j, b j, Finset.prod_pos fun j _ => hb j, fun v aux_sym_6589 => ?_⟩
  rw [exp_prod_eq_lem ξ v aux_sym_6589]
  have hfac : ∀ j, aux_sym_1914 (v - ξ j) / (2 * (1 + aux_sym_1914 (ξ j)) * (1 + aux_sym_1914 (v - ξ j))) ≤ aux_sym_1914 (v - ξ j) / (1 + aux_sym_1914 v) :=
    fun j => div_le_div_of_nonneg_left (aux_sym_6589 j).le (by linarith [aux_sym_7220 v]) (aux_le_lem_3060 v (ξ j))
  have h_step_54295 : ∀ j, ρ ≤ ‖v - ξ j‖ → b j ≤ aux_sym_1914 (v - ξ j) / (1 + aux_sym_1914 v) := by
    intro j hj
    have ht : ρ ^ 2 ≤ aux_sym_1914 (v - ξ j) := (pow_le_pow_left₀ hρ.le hj 2).trans (norm_le_lem_191 _)
    refine (min_le_left _ _).trans (le_trans ?_ (hfac j))
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hK j)) (mul_pos (hK j) (by linarith))]
    nlinarith [hK j]
  have h_step_42453 : ∀ j, ‖v - ξ j‖ < ρ → b j * ‖v - ξ j‖ ^ 2 ≤ aux_sym_1914 (v - ξ j) / (1 + aux_sym_1914 v) := by
    intro j hj
    have aux_sym_799 : aux_sym_1914 (v - ξ j) ≤ N * ρ ^ 2 :=
      (aux_le_lem_837 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) (Nat.cast_nonneg _))
    have aux_sym_4050 : ‖v - ξ j‖ ^ 2 ≤ aux_sym_1914 (v - ξ j) := norm_le_lem_191 _
    refine le_trans ?_ (hfac j)
    calc b j * ‖v - ξ j‖ ^ 2 ≤ 1 / (2 * (1 + aux_sym_1914 (ξ j)) * (1 + N * ρ ^ 2)) * aux_sym_1914 (v - ξ j) :=
          mul_le_mul (min_le_right _ _) aux_sym_4050 (sq_nonneg _) (div_pos one_pos (mul_pos (hK j) h_step_21019)).le
      _ ≤ aux_sym_1914 (v - ξ j) / (2 * (1 + aux_sym_1914 (ξ j)) * (1 + aux_sym_1914 (v - ξ j))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (aux_sym_6589 j).le (mul_pos (hK j) (by linarith [aux_sym_6589 j]))
          (mul_le_mul_of_nonneg_left (by linarith) (hK j).le)
  have hq : ∀ j, 0 ≤ aux_sym_1914 (v - ξ j) / (1 + aux_sym_1914 v) := fun j => div_nonneg (aux_sym_6589 j).le (by linarith [aux_sym_7220 v])
  refine ⟨fun aux_sym_3246 => Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j _ => h_step_54295 j (aux_sym_3246 j), fun i hi h_step_14495 => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => aux_sym_1914 (v - ξ j) / (1 + aux_sym_1914 v)) (Finset.mem_univ i)]
  calc b i * (∏ j ∈ Finset.univ.erase i, b j) * ‖v - ξ i‖ ^ 2
        = (b i * ‖v - ξ i‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, b j := by ring
    _ ≤ aux_sym_1914 (v - ξ i) / (1 + aux_sym_1914 v) * ∏ j ∈ Finset.univ.erase i, aux_sym_1914 (v - ξ j) / (1 + aux_sym_1914 v) :=
        mul_le_mul (h_step_42453 i hi)
          (Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j hj => h_step_54295 j (h_step_14495 j (Finset.ne_of_mem_erase hj)))
          (Finset.prod_nonneg fun j _ => (hb j).le) (hq i)

private lemma aux_lem_19057 {X : Type} [TopologicalSpace X] {N : ℕ} (U : aux_sym_2191 X N) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma eventually_nhds_le_of_mvpoly_lem_2 (l : AuxNs263) {X : Type} [TopologicalSpace X] {N : ℕ} (U : aux_sym_2191 X N) (hU : U.mvpolyEvalDef_9)
    {φ : X → ℝ} (hφ : U.AuxNs627 φ) {ξ : AuxStruct22 N} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ c : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.aux_sym_124 ζ, φ x ≤ c := by
  obtain ⟨a, C, hC⟩ := ((l.aux_sym_11016 N X U hU).2.2.2.2.2.2.2.2 φ hφ).2
  set G : AuxStruct22 N → ℝ := fun ζ => a * ((U.Δ.totalDegree + 1) * Real.log (1 + aux_sym_1914 ζ) -
    Real.log ‖MvPolynomial.eval ζ U.Δ‖) + C
  have h_step_36865 : Continuous fun ζ : AuxStruct22 N => aux_sym_1914 ζ := by
    unfold AuxNs5459.aux_sym_1914; fun_prop
  have hpos : (1 : ℝ) + aux_sym_1914 ξ ≠ 0 := by
    have : 0 ≤ aux_sym_1914 ξ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hG : ContinuousAt G ξ := by
    refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ ?_)) continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_const.add h_step_36865.continuousAt).log hpos)
    · exact ((MvPolynomial.continuous_eval U.Δ).continuousAt.norm).log (norm_ne_zero_iff.mpr hξ)
  refine ⟨G ξ + 1, ?_⟩
  filter_upwards [hG.eventually (gt_mem_nhds (lt_add_one (G ξ)))] with ζ hζ x hx
  obtain ⟨h_step_30220, hxp⟩ := hx
  have hxp : U.p x = ζ := hxp
  have h := hC x h_step_30220
  simp only [aux_sym_2191.α, hxp] at h
  linarith

private lemma aux_lem_1217 (l : AuxNs263) {X : Type} [TopologicalSpace X] {n r : ℕ} (U : aux_sym_2191 X (n + 1))
    (hU : U.auxDef_10289) (ξ : Fin r → AuxStruct22 (n + 1)) :
    ∃ V : aux_sym_2191 X (n + 1), U.auxDef_8378 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, ∀ i, 0 < aux_sym_1914 (U.p x - ξ i) := by
  classical
  set Q : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (ξ i 0)) with hQ
  have h_step_2147 : ∀ v : AuxStruct22 (n + 1), MvPolynomial.eval v Q = ∏ i, (v 0 - ξ i 0) := fun v => by
    simp [hQ]
  have aux_sym_3024 : U.AuxNs3221 fun x => ∏ i, (U.p x 0 - ξ i 0) := by
    have := (l.aux_sym_11016 (n + 1) X U hU.1).1 Q
    simpa only [h_step_2147] using this
  have h_step_17208 : Q ≠ 0 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => ξ i 0)
    intro h
    have h' := h_step_2147 (fun _ => c)
    rw [h, map_zero] at h'
    refine (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_) h'.symm
    rintro rfl
    exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, MvPolynomial.eval v (U.Δ * Q) ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact mul_ne_zero hU.1.1 h_step_17208 (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul] at aux_sym_6589
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have h_step_16355 := l.aux_sym_8886 (n + 1) X U hU.1
  have aux_sym_8921 : 0 < U.aux_sym_377 := by
    rw [← h_step_16355.2.1 (U.p x₀) (hU.1.2.1 x₀ hx₀)]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have aux_sym_8036 : (U.aux_sym_124 v).Nonempty := by
    rw [← Set.ncard_pos (hU.1.2.2.2 v), h_step_16355.2.1 v (left_ne_zero_of_mul aux_sym_6589)]
    exact aux_sym_8921
  obtain ⟨x, h_step_30220, hxp⟩ := aux_sym_8036
  have hxp : U.p x = v := hxp
  obtain ⟨V, hUV, hp, hg⟩ := (l.fld_1417 (n + 1) X U _ hU aux_sym_3024
    ⟨x, h_step_30220, by rw [hxp, ← h_step_2147]; exact right_ne_zero_of_mul aux_sym_6589⟩).1
  refine ⟨V, hUV, hp, fun y hy i => ?_⟩
  have hi : U.p y 0 - ξ i 0 ≠ 0 := Finset.prod_ne_zero_iff.mp (hg y hy) i (Finset.mem_univ i)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (by simpa using hi)) 2⟩

private lemma aux_lem_9931 (l : AuxNs263) {X : Type} [TopologicalSpace X] {N r : ℕ} (V : aux_sym_2191 X N)
    (hV : V.mvpolyEvalDef_9) (ξ : Fin r → AuxStruct22 N) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < aux_sym_1914 (V.p x - ξ i)) :
    V.AuxNs179 (auxDef_3049 ξ ∘ V.p) := by
  classical
  obtain ⟨aux_sym_8159, -, -, -, -, h_step_1219, h_step_25350, h_step_51124, -⟩ := l.aux_sym_11016 N X V hV
  have hsum : ∀ (s : Finset (Fin r)) (B : Fin r → X → ℝ), (∀ i, V.AuxNs670 (B i)) → V.AuxNs670 (∑ i ∈ s, B i) := by
    intro s B hB
    induction s using Finset.induction_on with
    | empty => simpa using h_step_1219
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact h_step_51124 _ _ (hB a) ih
  refine ⟨∑ i, fun x => Real.log (aux_sym_1914 (V.p x - ξ i)), ∑ _i : Fin r, V.α,
    hsum _ _ fun i => ?_, hsum _ _ fun _ => h_step_25350, ?_⟩
  · refine ⟨N, fun j x => V.p x j - ξ i j, fun j => ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := aux_sym_8159 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    exact h
  · funext x
    simp [auxDef_3049, aux_sym_2191.α, Finset.sum_apply, Finset.sum_sub_distrib]

private lemma aux_lem_544 (l : AuxNs263) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : aux_sym_2191 X (n + 1))
    (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V 1) (ξ : Fin r → AuxStruct22 (n + 1))
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < aux_sym_1914 (U.p x - ξ i))
    (Λ : X → ℝ) (μ : ℕ) (hΛ : U.AuxNs627 Λ) (f : X → ℂ) (hf : f ∈ V.aux_decl_379 (Λ + (μ : ℝ) • (auxDef_3049 ξ ∘ U.p))) :
    ∃ g ∈ U.aux_decl_379 Λ, EqOn g f V.Ω ∧ ∀ i, U.auxDef_2247 g (ξ i) μ := by
  obtain ⟨h_step_29315, aux_sym_706, C, hC⟩ := hf
  set c0 : ℝ := ∑ j, Real.log (2 * (1 + aux_sym_1914 (ξ j))) with hc0
  obtain ⟨h, hh, h_step_23220, -⟩ := hUV.2.2.1
  have hVU : V.Ω ⊆ U.Ω := fun x hx => by rw [h_step_23220] at hx; exact hx.1
  set C' : ℝ := max C 0 with hC'
  have h_step_54855 : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x ∈ V.Ω, ‖f x‖ ^ 2 ≤ C' * Real.exp (Λ x + μ * auxDef_3049 ξ (U.p x)) := by
    intro x hx
    have hx' := hC x hx
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hx'
    exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_step_38512 : ∀ x ∈ V.Ω, auxDef_3049 ξ (U.p x) ≤ c0 ∧
      ∀ i, auxDef_3049 ξ (U.p x) ≤ Real.log (aux_sym_1914 (U.p x - ξ i)) + c0 :=
    fun x hx => log_sum_le_lem_61 ξ (U.p x) (hpos x hx)
  have h_step_6581 : f ∈ (V.pull id).aux_decl_379 Λ := by
    refine ⟨h_step_29315, aux_sym_706, C' * Real.exp (μ * c0), fun x hx => (hbound x hx).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (h_step_38512 x hx).1 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h_step_54855
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, -, -, -, hφ⟩ := hcov X id 1 (aux_lem_19057 U)
  have h_step_36391 : ContinuousOn Λ U.Ω := ((l.aux_sym_11016 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 Λ hΛ).1
  obtain ⟨-, aux_sym_9549, -, -⟩ := hφ Λ h_step_36391
  obtain ⟨g, hg, hgf⟩ := aux_sym_9549 f h_step_6581
  have hg' : g ∈ U.aux_decl_379 Λ := hg
  obtain ⟨hpc, -, -, -, -, hcont, h_step_39047, -⟩ := l.aux_sym_8886 (n + 1) X U hU.1
  have aux_sym_8786 : ContinuousOn g U.Ω := hcont g hg'.1
  obtain ⟨x₀, hx₀⟩ := hUV.2.1
  rw [h_step_23220] at hx₀
  have aux_sym_446 : U.Ω ⊆ closure V.Ω := by
    rw [h_step_23220]; exact (h_step_39047 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
  refine ⟨g, hg', hgf, fun i => ?_⟩
  obtain ⟨h_step_29667, h_step_27084⟩ := eventually_nhds_le_of_mvpoly_lem_2 l U hU.1 hΛ (hξ i)
  obtain ⟨s, hs, h_step_15662⟩ := h_step_27084.exists_mem
  obtain ⟨t, aux_sym_1270, ht, h_step_30006⟩ := _root_.mem_nhds_iff.1 hs
  set D : ℝ := C' * (Real.exp h_step_29667 * (Real.exp (μ * c0) * ((n + 1 : ℕ) : ℝ) ^ μ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have h_step_53378 : ∀ x ∈ V.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hx aux_sym_2202
    have h_step_4090 : Λ x ≤ h_step_29667 := h_step_15662 (U.p x) (aux_sym_1270 aux_sym_2202) x ⟨hVU hx, rfl⟩
    have hnpos := hpos x hx i
    have h_step_20778 := (h_step_38512 x hx).2 i
    have hsq : ‖g x‖ ^ 2 ≤ D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
      rw [hgf hx]
      refine (hbound x hx).trans ?_
      have h2 := mul_le_mul_of_nonneg_left h_step_20778 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
      have e1 : Real.exp (Λ x + μ * auxDef_3049 ξ (U.p x)) ≤
          Real.exp h_step_29667 * (Real.exp (μ * c0) * aux_sym_1914 (U.p x - ξ i) ^ μ) := by
        calc Real.exp (Λ x + μ * auxDef_3049 ξ (U.p x))
            ≤ Real.exp (h_step_29667 + (μ * c0 + μ * Real.log (aux_sym_1914 (U.p x - ξ i)))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp h_step_29667 * (Real.exp (μ * c0) * aux_sym_1914 (U.p x - ξ i) ^ μ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hnpos]
      have e2 : aux_sym_1914 (U.p x - ξ i) ^ μ ≤ ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
        calc aux_sym_1914 (U.p x - ξ i) ^ μ ≤ (((n + 1 : ℕ) : ℝ) * ‖U.p x - ξ i‖ ^ 2) ^ μ :=
              pow_le_pow_left₀ hnpos.le (aux_le_lem_837 _) μ
          _ = ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by ring
      calc C' * Real.exp (Λ x + μ * auxDef_3049 ξ (U.p x))
          ≤ C' * (Real.exp h_step_29667 * (Real.exp (μ * c0) * aux_sym_1914 (U.p x - ξ i) ^ μ)) :=
            mul_le_mul_of_nonneg_left e1 h_step_54855
        _ ≤ C' * (Real.exp h_step_29667 * (Real.exp (μ * c0) * (((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2))) := by
            gcongr
        _ = D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by rw [hD]; ring
    calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D * (‖U.p x - ξ i‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h_step_53880 : ∀ x ∈ U.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hxU aux_sym_2202
    have aux_sym_8036 : (𝓝[V.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (aux_sym_446 hxU)
    have hle : 𝓝[V.Ω] x ≤ 𝓝[U.Ω] x := nhdsWithin_mono x hVU
    have hgt : Tendsto (fun y => ‖g y‖) (𝓝[V.Ω] x) (𝓝 ‖g x‖) :=
      ((aux_sym_8786 x hxU).norm).tendsto.mono_left hle
    have h_step_32494 : Tendsto (fun y => Real.sqrt D * ‖U.p y - ξ i‖ ^ μ) (𝓝[V.Ω] x)
        (𝓝 (Real.sqrt D * ‖U.p x - ξ i‖ ^ μ)) :=
      ((((hpc x hxU).sub continuousWithinAt_const).norm.pow μ).tendsto.mono_left hle).const_mul _
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ t := (hpc x hxU).eventually (ht.eventually_mem aux_sym_2202)
    have aux_sym_398 : ∀ᶠ y in 𝓝[V.Ω] x, ‖g y‖ ≤ Real.sqrt D * ‖U.p y - ξ i‖ ^ μ := by
      filter_upwards [hle h1, self_mem_nhdsWithin] with y hy hyV
      exact h_step_53378 y hyV hy
    exact le_of_tendsto_of_tendsto hgt h_step_32494 aux_sym_398
  refine ⟨Real.sqrt D, Filter.mem_of_superset (ht.mem_nhds h_step_30006) fun ζ hζ x hx => ?_⟩
  obtain ⟨hxU, hxp⟩ := hx
  have h_step_43898 : U.p x = ζ := hxp
  have := h_step_53880 x hxU (by rw [h_step_43898]; exact hζ)
  rwa [h_step_43898] at this

private def auxDef_5405 {Y : Type} (s : Set Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := s.indicator f
  map_add' f g := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private lemma eventually_nhds_lt_lem_3 {N : ℕ} {ξ : AuxStruct22 N} {P : AuxStruct22 N → Prop} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ, ‖ζ - ξ‖ < ρ → P ζ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ ζ hζ
  exact hP (by rw [dist_eq_norm]; linarith [hρ.2])

private lemma eventually_nhds_le_lem_3 {N r : ℕ} {ξ : Fin r → AuxStruct22 N} (hξ : Function.Injective ξ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ ‖ξ i - ξ j‖ := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  · have hpos : 0 < ‖ξ i - ξ j‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne hij))
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
    linarith [hρ.2]

private lemma of_complex_lem_852 (l : AuxNs263) {X : Type} [TopologicalSpace X] {N r : ℕ} (U V : aux_sym_2191 X N)
    (hU : U.auxDef_10289) {J : X → ℂ} (hUV : U.auxDef_8378 V J) (ξ : Fin r → AuxStruct22 N)
    (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < aux_sym_1914 (U.p x - ξ i)) : V.AuxNs627 (auxDef_3049 ξ ∘ U.p) := by
  obtain ⟨aux_sym_8159, -, -, -, -, -, hα, -, -⟩ := l.aux_sym_11016 N X U hU.1
  obtain ⟨-, h_step_43005, -, -⟩ := l.change N X U V J hU hUV
  have aux_sym_3024 : ∀ f, U.AuxNs3221 f → V.AuxNs3221 f := hUV.2.2.2.1
  have hB : ∀ i, V.AuxNs670 fun x => Real.log (aux_sym_1914 (U.p x - ξ i)) := by
    intro i
    refine ⟨N, fun j x => U.p x j - ξ i j, fun j => aux_sym_3024 _ ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := aux_sym_8159 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    have heq : (fun x => MvPolynomial.eval (U.p x) (MvPolynomial.X j - MvPolynomial.C (ξ i j))) =
        fun x => U.p x j - ξ i j := by
      funext x
      simp
    rwa [heq] at h
  have hsum : auxDef_3049 ξ ∘ U.p = ∑ i, ((fun x => Real.log (aux_sym_1914 (U.p x - ξ i))) - U.α) := by
    funext x
    simp [auxDef_3049, aux_sym_2191.α]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.subset_span (hB i))
    (Submodule.subset_span (h_step_43005 _ hα))

private lemma indicator_mem_of_mvpoly_complex_lem (l : AuxNs263) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : aux_sym_2191 X (n + 1))
    (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V 1) (ξ : Fin r → AuxStruct22 (n + 1)) (h_step_46981 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < aux_sym_1914 (U.p x - ξ i))
    {X' : Type} [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.AuxNs151 π d)
    (hL : U.AuxNs627 L) (f : X' → ℂ) (hf : f ∈ (U.pull π).aux_decl_379 (L ∘ π))
    (h_step_17180 : ∀ i, (U.pull π).auxDef_2247 f (ξ i) μ) :
    (π ⁻¹' V.Ω).indicator f ∈ (V.pull π).aux_decl_379 ((L + (μ : ℝ) • (auxDef_3049 ξ ∘ U.p)) ∘ π) := by
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, h_step_50921, -⟩ := hcov X' π d hπ
  obtain ⟨h_step_19262, -, -, -, -, h_step_25806, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_54887, -⟩ := hUV.2.2.1
    rw [h_step_54887]
    exact fun x hx => hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro O σ hσ
    refine (h_step_50921 f hf.1 O σ hσ).congr fun ζ hζ => ?_
    exact Set.indicator_of_mem (show σ ζ ∈ π ⁻¹' V.Ω from (hσ.2.2 ζ hζ).1) f
  · intro x hx
    exact Set.indicator_of_notMem hx _
  have hneg : (U.pull π).AuxNs627 (-(L ∘ π)) := Submodule.neg_mem _ (h_step_25806 L hL)
  obtain ⟨C₁, hC₁⟩ := hf.2.2
  have h_step_42453 : ∀ i, ∃ c C : ℝ, ∀ᶠ ζ in 𝓝 (ξ i), ∀ x ∈ (U.pull π).aux_sym_124 ζ,
      -L (π x) ≤ c ∧ ‖f x‖ ≤ C * ‖ζ - ξ i‖ ^ μ := by
    intro i
    obtain ⟨c, hc⟩ := eventually_nhds_le_of_mvpoly_lem_2 l (U.pull π) h_step_19262 hneg (hξ i)
    obtain ⟨C, hC⟩ := h_step_17180 i
    exact ⟨c, C, (hc.and hC).mono fun ζ h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  choose c C h_step_43568 using h_step_42453
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((eventually_nhds_le_lem_3 h_step_46981).and
    (Filter.eventually_all.2 fun i => eventually_nhds_lt_lem_3 (h_step_43568 i))).and self_mem_nhdsWithin).exists
  obtain ⟨aux_sym_4323, h_step_19795, hW⟩ := norm_exp_le_lem_22 ξ (show (0 : ℝ) < ρ from hρ)
  have h_step_43424 : 0 < aux_sym_4323 ^ μ := pow_pos h_step_19795 μ
  have h_step_12338 : ∀ i, 0 ≤ C i ^ 2 / aux_sym_4323 ^ μ * Real.exp (c i) := fun i => by positivity
  have h_step_37854 : 0 ≤ max C₁ 0 / aux_sym_4323 ^ μ := by positivity
  refine ⟨max C₁ 0 / aux_sym_4323 ^ μ + ∑ i, C i ^ 2 / aux_sym_4323 ^ μ * Real.exp (c i), fun x hx => ?_⟩
  have hx' : π x ∈ V.Ω := hx
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' V.Ω from hx')]
  have aux_sym_6589 := hpos (π x) hx'
  have hxU : π x ∈ U.Ω := hVU hx'
  have aux_sym_4200 : Real.exp (((L + (μ : ℝ) • (auxDef_3049 ξ ∘ U.p)) ∘ π) x) =
      Real.exp (L (π x)) * Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ := by
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [aux_sym_4200]
  have hE : 0 ≤ Real.exp (L (π x)) * Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ := by positivity
  by_cases h_step_54295 : ∀ j, ρ ≤ ‖U.p (π x) - ξ j‖
  · have h1 := (hW (U.p (π x)) aux_sym_6589).1 h_step_54295
    have h2 : aux_sym_4323 ^ μ ≤ Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ := pow_le_pow_left₀ h_step_19795.le h1 μ
    have h3 : ‖f x‖ ^ 2 ≤ C₁ * Real.exp (L (π x)) := hC₁ x hxU
    calc ‖f x‖ ^ 2 ≤ max C₁ 0 * Real.exp (L (π x)) :=
          h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C₁ 0 / aux_sym_4323 ^ μ * (aux_sym_4323 ^ μ * Real.exp (L (π x))) := by field_simp
      _ ≤ max C₁ 0 / aux_sym_4323 ^ μ * (Real.exp (L (π x)) * Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ) := by
          rw [mul_comm (aux_sym_4323 ^ μ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h_step_37854
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h_step_12338 i)) hE
  · push Not at h_step_54295
    obtain ⟨i, hi⟩ := h_step_54295
    have h_step_14495 : ∀ j, j ≠ i → ρ ≤ ‖U.p (π x) - ξ j‖ := by
      intro j hj
      have hs := hsep i j (Ne.symm hj)
      have h_step_35581 : ‖ξ i - ξ j‖ ≤ ‖U.p (π x) - ξ j‖ + ‖U.p (π x) - ξ i‖ := by
        calc ‖ξ i - ξ j‖ = ‖(U.p (π x) - ξ j) - (U.p (π x) - ξ i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h1 := (hW (U.p (π x)) aux_sym_6589).2 i hi h_step_14495
    obtain ⟨h_step_26368, hfi⟩ := hball i (U.p (π x)) hi x ⟨hxU, rfl⟩
    have ht : (‖U.p (π x) - ξ i‖ ^ 2) ^ μ ≤ Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ / aux_sym_4323 ^ μ := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ μ
      rw [le_div_iff₀ h_step_19795, mul_comm]
      exact h1
    have aux_sym_3753 : 1 ≤ Real.exp (c i) * Real.exp (L (π x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖f x‖ ^ 2 ≤ (C i * ‖U.p (π x) - ξ i‖ ^ μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfi 2
      _ = C i ^ 2 * (‖U.p (π x) - ξ i‖ ^ 2) ^ μ := by ring
      _ ≤ C i ^ 2 * (Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ / aux_sym_4323 ^ μ) := by gcongr
      _ = C i ^ 2 / aux_sym_4323 ^ μ * 1 * Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ := by ring
      _ ≤ C i ^ 2 / aux_sym_4323 ^ μ * (Real.exp (c i) * Real.exp (L (π x))) *
          Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ := by gcongr
      _ = C i ^ 2 / aux_sym_4323 ^ μ * Real.exp (c i) *
          (Real.exp (L (π x)) * Real.exp (auxDef_3049 ξ (U.p (π x))) ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => h_step_12338 j)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left h_step_37854)) hE

private lemma le_of_mvpoly_eval_lem_4 (l : AuxNs263) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : aux_sym_2191 X (n + 1))
    (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V 1) (ξ : Fin r → AuxStruct22 (n + 1)) (h_step_46981 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < aux_sym_1914 (U.p x - ξ i))
    (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.AuxNs151 π d)
    (hL : U.AuxNs627 L) :
    dim ((U.pull π).aux_decl_379 (L ∘ π)) ≤ dim ((V.pull π).aux_decl_379 ((L + (μ : ℝ) • (auxDef_3049 ξ ∘ U.p)) ∘ π)) +
      r * (d * U.aux_sym_377 * (μ + n).choose (n + 1)) := by
  classical
  obtain ⟨h_step_32125, -, h_step_6745, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨h_step_35884, -, -, -, hφ⟩ := hcov X' π d hπ
  obtain ⟨h_step_19262, h_step_18812, -, -, -, h_step_25806, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  obtain ⟨h_step_36004, -, -, -, -, h_step_31854, -⟩ := l.cover (n + 1) X X' V π d h_step_32125.1 h_step_35884
  have h_step_36079 : ContinuousOn L U.Ω := ((l.aux_sym_11016 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 L hL).1
  have h_step_22783 : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) := h_step_36079.comp hπ.1.continuousOn fun x hx => hx
  obtain ⟨-, aux_sym_9549, -, hdim⟩ := hφ (L ∘ π) h_step_22783
  let A := Submodule.span ℂ ((U.pull π).aux_decl_379 (L ∘ π))
  have h_step_25880 : (A : Set (X' → ℂ)) = (U.pull π).aux_decl_379 (L ∘ π) := (l.mass (n + 1) X' (U.pull π) h_step_19262).2.2.1 (L ∘ π)
  have : FiniteDimensional ℂ A := ((l.fld_1041 (n + 1) X' (U.pull π) h_step_19262).2 (L ∘ π) (h_step_25806 L hL)).2.1
  have h_step_11608 : ∀ f, f ∈ A ↔ f ∈ (U.pull π).aux_decl_379 (L ∘ π) := fun f => by rw [← h_step_25880]; rfl
  let R : A →ₗ[ℂ] (X' → ℂ) := auxDef_5405 (π ⁻¹' V.Ω) ∘ₗ A.subtype
  have hrange : Submodule.span ℂ ((V.pull π).aux_decl_379 (L ∘ π)) ≤ LinearMap.range R := by
    rw [Submodule.span_le]
    intro f' hf'
    obtain ⟨g, hg, hgf⟩ := aux_sym_9549 f' hf'
    refine ⟨⟨g, (h_step_11608 g).2 hg⟩, ?_⟩
    funext x
    show (π ⁻¹' V.Ω).indicator g x = f' x
    by_cases hx : x ∈ π ⁻¹' V.Ω
    · rw [Set.indicator_of_mem hx]
      exact hgf hx
    · rw [Set.indicator_of_notMem hx]
      exact (hf'.2.1 x hx).symm
  have hinj : Function.Injective R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have h2 := Submodule.finrank_mono hrange
    have hd : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).aux_decl_379 (L ∘ π))) = Module.finrank ℂ A := hdim
    have h3 : Module.finrank ℂ (LinearMap.ker R) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h3
  have h_step_52819 : ∀ f ∈ A, (U.pull π).aux_sym_8435 f := fun f hf => ((h_step_11608 f).1 hf).1
  have h_step_31635 := fun i => l.aux_sym_5969 (n + 1) μ X' (U.pull π) A (ξ i) h_step_19262 (hξ i) h_step_52819
  choose aux_sym_6083 hlj using h_step_31635
  let Φ := LinearMap.pi aux_sym_6083
  let W := Submodule.span ℂ ((V.pull π).aux_decl_379 ((L + (μ : ℝ) • (auxDef_3049 ξ ∘ U.p)) ∘ π))
  have hχ := of_complex_lem_852 l U V hU hUV ξ hpos
  have : FiniteDimensional ℂ W := ((l.fld_1041 (n + 1) X' (V.pull π) h_step_36004).2 _
    (h_step_31854 _ (Submodule.add_mem _ (h_step_6745 L hL) (Submodule.smul_mem _ _ hχ)))).2.1
  let T := R ∘ₗ (LinearMap.ker Φ).subtype
  have hT : Function.Injective T := hinj.comp Subtype.val_injective
  have h_step_33947 : LinearMap.range T ≤ W := by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (indicator_mem_of_mvpoly_complex_lem l U V hU hUV ξ h_step_46981 hξ hpos π d μ L hπ hL _
      ((h_step_11608 _).1 k.1.2) fun i => hlj i k.1 ?_)
    have := congrFun (LinearMap.mem_ker.1 k.2) i
    simpa [Φ] using this
  have hK : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ W := by
    rw [← LinearMap.finrank_range_of_inj hT]
    exact Submodule.finrank_mono h_step_33947
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank ℂ (LinearMap.range Φ) ≤
      r * ((U.pull π).aux_sym_377 * (μ + (n + 1) - 1).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  have hN : (U.pull π).aux_sym_377 * (μ + (n + 1) - 1).choose (n + 1) = d * U.aux_sym_377 * (μ + n).choose (n + 1) := by
    rw [h_step_18812, show μ + (n + 1) - 1 = μ + n by omega]
  have hR' : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * U.aux_sym_377 * (μ + n).choose (n + 1)) :=
    hR.trans_eq (by rw [hN])
  show Module.finrank ℂ A ≤ Module.finrank ℂ W + _
  omega

theorem aux_lem_8977 : auxDef_4062 := by
  intro l n r X _ U ξ hU h_step_46981 hξ
  obtain ⟨V, hUV, hp, hpos⟩ := aux_lem_1217 l U hU ξ
  have hV : V.mvpolyEvalDef_9 := hUV.1
  refine ⟨V, auxDef_3049 ξ ∘ U.p, hUV, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact aux_lem_9931 l V hV ξ (by simpa [hp] using hpos)
  · intro Λ μ hΛ f hf
    exact aux_lem_544 l U V hU hUV ξ hξ hpos Λ μ hΛ f hf
  · intro X' _ π d μ L hπ hL
    exact le_of_mvpoly_eval_lem_4 l U V hU hUV ξ h_step_46981 hξ hpos X' π d μ L hπ hL

end aux_sym_5167.aux_sym_7962.aux_sym_116
