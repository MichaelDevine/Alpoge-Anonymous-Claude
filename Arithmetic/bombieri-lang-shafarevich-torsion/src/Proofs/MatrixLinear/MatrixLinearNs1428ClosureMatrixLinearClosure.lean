import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

section Closure

variable {E : Type}

private def MatrixLinearClosureNs (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem MatrixLinearClosureNs.core_arithmetic_prop_lem_12 {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem MatrixLinearClosureNs.core_arithmetic_prop_lem_8 {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem MatrixLinearClosureNs.sum_prod_mem_of_mvpoly_poly_lem {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem MatrixLinearClosureNs.det {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.core_arithmetic_prop_lem_8 Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.sum_prod_mem_of_mvpoly_poly_lem Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem MatrixLinearClosureNs.matrix_linear_eq_of_matrix_lem_2 {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem MatrixLinearClosureNs.core_arithmetic_prop_lem_30 {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (core_arithmetic_eq_lem_15176 : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.core_arithmetic_prop_lem_8 Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (core_arithmetic_eq_lem_15176 j)

private theorem matrix_sum_eq_lem_70 {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem MatrixLinearClosureNs.polynomialRingsDef_18 {Q : (E → ℂ) → Prop} (hQ : MatrixLinearClosureNs Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have h_eq_hyp_9734 : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => matrix_sum_eq_lem_70 P (A w) l
  rw [h_eq_hyp_9734]
  exact hQ.core_arithmetic_prop_lem_8 Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.core_arithmetic_prop_lem_8 Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem matrix_linear_eq_lem_2448 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : MatrixLinearClosureNs fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem analytic_eq_lem_34 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : MatrixLinearClosureNs fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem matrix_linear_eq_lem_12652 (n0 : MatrixLinearNs996) {d : Type} (D : Set (d → ℂ)) :
    MatrixLinearClosureNs fun f : (d → ℂ) → ℂ => IsMatrixLinearEqPred582 D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show ComplexAnalyticNs22 D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem lin_indep_card_le_lem {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ core_arithmetic_eq_lem_20322 ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v core_arithmetic_eq_lem_20322 k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨core_arithmetic_eq_lem_20322, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem submodule_mem_of_lin_indep_card_lem {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have h_mem_hyp_2722 : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at h_mem_hyp_2722
  have hle := hmax (insert i K) h_mem_hyp_2722
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem matrix_linear_eq_lem_11880 : IsMatrixLinearEqPred920 := by
  intro _ n0 n1 d n _ _ ω a Δ D h_step_hyp_44144 h_step_hyp_55794 h_step_hyp_53386
  classical
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, K, h_step_hyp_18132, h_step_hyp_35844⟩ :=
    lin_indep_card_le_lem (fun u j => ω j (a u)) Δ h_step_hyp_44144.ne
  have h_mem_hyp_4132 : a core_arithmetic_eq_lem_20322 ∈ D := h_step_hyp_44144.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a core_arithmetic_eq_lem_20322))
  have det_exists_lem_30 : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 h_step_hyp_18132 c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective det_exists_lem_30
  have h_step_hyp_49400 : ∀ k : K, P (ω k (a core_arithmetic_eq_lem_20322)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a core_arithmetic_eq_lem_20322) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a core_arithmetic_eq_lem_20322) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, h_step_hyp_49400, Pi.single_apply, Matrix.one_apply]
  have h_sum_hyp_22 : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w diff_det_eq_of_matrix_lem_6
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h_ne_zero_hyp_806 : M w *ᵥ c = 0 := by rw [← h_sum_hyp_22, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 h_ne_zero_hyp_806)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, MatrixLinearClosureNs Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ h_step_hyp_1538
    have h_step_hyp_11912 : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.polynomialRingsDef_18 P (ω k) (h_step_hyp_1538 k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.core_arithmetic_prop_lem_30 _ _ (hQ.matrix_linear_eq_of_matrix_lem_2 M h_step_hyp_11912) (fun l => hQ.polynomialRingsDef_18 P (ω i) (h_step_hyp_1538 i) l) k
    refine ⟨hQ.det M h_step_hyp_11912, hadj, fun i p q => ?_⟩
    have h_eq_hyp_9734 : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [h_eq_hyp_9734]
    exact hQ.core_arithmetic_prop_lem_12 (hQ.2.2 _ _ (hQ.det M h_step_hyp_11912) (h_step_hyp_1538 i p q))
      (hQ.core_arithmetic_prop_lem_8 Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (h_step_hyp_1538 k p q))
  have h_le_hyp_8720 := closed _ (matrix_linear_eq_lem_2448 (a core_arithmetic_eq_lem_20322)) fun j p q => h_step_hyp_55794 j p q (a core_arithmetic_eq_lem_20322) h_mem_hyp_4132
  have h_mem_hyp_1824 := closed _ (analytic_eq_lem_34 D) fun j p q => h_step_hyp_55794 j p q
  have h_eq_hyp_1482 := closed _ (matrix_linear_eq_lem_12652 n0 D) fun j p q => h_step_hyp_53386 j p q
  have h_matrix_det_eq_zero_hyp : (M (a core_arithmetic_eq_lem_20322)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have h_eventually_hyp_2 : ∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), (M w).det ≠ 0 := h_le_hyp_8720.1.continuousAt.eventually_ne h_matrix_det_eq_zero_hyp
  have h_eventually_hyp_146 : ∀ i p q, ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, u ∈ Δ := h_step_hyp_44144.isOpen.mem_nhds hu2
    have h_eventually_hyp_16 : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, (M (a u)).det ≠ 0 :=
      (h_step_hyp_44144.matrix_linear_eq_lem_6810 core_arithmetic_eq_lem_20322 hu2).continuousAt.tendsto.eventually h_eventually_hyp_2
    filter_upwards [hΔ, h_eventually_hyp_16] with u hu diff_det_eq_of_matrix_lem_6
    refine ⟨h_step_hyp_44144.maps hu, ?_⟩
    have h_mem_hyp_2074 := submodule_mem_of_lin_indep_card_lem (fun j => ω j (a u)) K (hindep _ diff_det_eq_of_matrix_lem_6)
      (fun K' hK' => h_step_hyp_35844 u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_mem_hyp_2074
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, h_sum_hyp_22]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have witt_subspace_eq_zero_lem_174 : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a core_arithmetic_eq_lem_20322 h_step_hyp_44144.val_fld_3956 h_step_hyp_44144.conv.isPreconnected (h_mem_hyp_1824.2.2 i p q)
      (h_eq_hyp_1482.2.2 i p q) (h_step_hyp_44144.ind core_arithmetic_eq_lem_20322 hu2) (h_eventually_hyp_146 i p q)
  refine ⟨core_arithmetic_eq_lem_20322, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (h_le_hyp_8720.1.inv h_matrix_det_eq_zero_hyp).mul (h_le_hyp_8720.2.1 i k), ?_⟩
  filter_upwards [h_eventually_hyp_2, h_step_hyp_44144.val_fld_3956.mem_nhds h_mem_hyp_4132] with w diff_det_eq_of_matrix_lem_6 h_mem_hyp_2902
  refine ⟨hindep w diff_det_eq_of_matrix_lem_6, fun i => ?_⟩
  ext p q
  have h := witt_subspace_eq_zero_lem_174 i p q w h_mem_hyp_2902
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ diff_det_eq_of_matrix_lem_6]
  linear_combination -h

end MatrixLinearNs2372.MatrixLinearNs1428
