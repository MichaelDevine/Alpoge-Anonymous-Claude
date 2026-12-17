import Proofs.Matrix.MatrixLinearMapComplex7
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def auxDef_8830 (D : Module.End ℝ (aux_decl_822 g ℝ)) : Module.End ℝ (aux_decl_822 g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem aux_eq_lem_2947 (D : Module.End ℝ (aux_decl_822 g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    auxDef_8830 D * auxDef_8830 D = auxDef_8830 D ∧ D * auxDef_8830 D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : auxDef_8830 D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [auxDef_8830, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [auxDef_8830]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem aux_eq_lem_15684 (D : Module.End ℝ (aux_decl_822 g ℝ)) (y : aux_decl_822 g ℝ) :
    auxDef_8830 D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [auxDef_8830, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem continuous_lem_45 {y : AuxNs196 g ℝ → aux_decl_822 g ℝ} (h : Continuous y) : Continuous fun a => aux_sym_4596 a a (y a) := by
  have h1 : Continuous fun a : AuxNs196 g ℝ => aux_decl_677 a := (aux_sym_5248 ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem continuous_lem_29 (y : aux_decl_822 g ℝ) : Continuous fun a : AuxNs196 g ℝ => auxDef_8830 (aux_sym_4596 a a) y := by
  simp only [aux_eq_lem_15684]
  have h2 := continuous_lem_45 (continuous_lem_45 (continuous_const (y := y)))
  exact ((continuous_lem_45 (continuous_lem_45 h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem eq_zero_of_submodule_sum_lem_2 {n : ℕ} (x : Fin n → aux_decl_822 g ℝ) (π : Module.End ℝ (aux_decl_822 g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), aux_sym_5701 μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, aux_sym_5701 ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def aux_decl_679 : aux_decl_822 g ℝ →ₗ[ℝ] (aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem le_of_lin_indep_sum_lem {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → aux_decl_822 g ℤ) (hx : ∀ i, aux_sym_5701 B (x i)) (hli : LinearIndependent ℝ fun i => aux_sym_7674 (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : aux_sym_5701 μ (∑ i, t i • aux_sym_7674 (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' aux_decl_679 (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, aux_sym_7674, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem of_card_lem_101 (γ : aux_sym_5458 g) (a : AuxNs196 g ℝ) (v : aux_decl_822 g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (aux_sym_6975 g × aux_sym_6975 g))
    (hB : 2 ≤ B) (ha : aux_sym_5701 B a) (aux_sym_8407 : aux_sym_5701 E (auxDef_6169 γ)) (aux_sym_6691 : aux_sym_5701 E (auxDef_6169 γ⁻¹))
    (h1 : aux_sym_5701 η ((aux_sym_4596 (auxDef_13176 ℝ γ⁻¹ a) (auxDef_13176 ℝ γ⁻¹ a) ^ 2) (aux_sym_7674 v))) :
    aux_sym_5701 ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (auxDef_8830 (aux_sym_4596 a a) (aux_sym_7674 (auxDef_6169 γ * v * auxDef_6169 γ⁻¹))) := by
  have h2 : aux_sym_7674 (auxDef_6169 γ) * (aux_sym_4596 (auxDef_13176 ℝ γ⁻¹ a) (auxDef_13176 ℝ γ⁻¹ a) ^ 2) (aux_sym_7674 v) * aux_sym_7674 (auxDef_6169 γ⁻¹) =
      (aux_sym_4596 a a ^ 2) (aux_sym_7674 (auxDef_6169 γ * v * auxDef_6169 γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← aux_lem_6357, ← aux_lem_6357, aux_eq_lem_9726, ← aux_eq_lem_1406,
      ← aux_eq_lem_1406]
  have c1 : aux_sym_5701 E (aux_sym_7674 (auxDef_6169 γ)) := iff_of_matrix_lem_4.2 aux_sym_8407
  have c2 : aux_sym_5701 E (aux_sym_7674 (auxDef_6169 γ⁻¹)) := iff_of_matrix_lem_4.2 aux_sym_6691
  have h3 := aux_lem_9406 (aux_lem_9406 c1 h1) c2
  have aux_sym_9003 := card_lem_163 ha
  rw [← hm] at h3 aux_sym_9003
  rw [h2] at h3
  have aux_sym_6212 := (((aux_sym_9003.mul aux_sym_9003).add (aux_lem_6275.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [auxDef_8830, ← smul_mul_assoc, Module.End.mul_apply]
  exact aux_sym_6212 _ _ h3

theorem eq_zero_of_continuous_lem {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → aux_decl_822 g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, aux_sym_5701 ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

open Pointwise in
theorem aux_lem_10499 : auxDef_2963 := by
  intro l1 aux_sym_1247 gram _ aux_sym_4680 aux_sym_7454 g
  obtain ⟨c₁, hs⟩ := aux_sym_4680 g
  obtain ⟨c₂, hg⟩ := gram ((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (aux_sym_6975 g × aux_sym_6975 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := aux_le_lem_373 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ?_⟩
  intro G _ ρ 𝒯 A B η v F hA hB h_step_54327 aux_sym_6589 τ hτ aux_sym_5952 h0 hη hw
  obtain ⟨aux_sym_7917, n, w, hn, h_step_40688, hli, aux_sym_2720⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB aux_sym_6589 fun a ha => by
    have h := h_step_54327 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → aux_decl_822 g ℤ := fun γ => auxDef_6169 (ρ false γ) * v * auxDef_6169 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, aux_eq_lem_8759, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, auxDef_6169 (ρ false γ) * z * auxDef_6169 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, aux_eq_lem_740, mul_assoc]⟩
  have hW : submoduleDef_133 (Set.range y) = Submodule.span ℝ (Set.range fun i => aux_sym_7674 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := aux_sym_2720 γ (hA' γ)
      rwa [submoduleDef_133, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (aux_sym_4596 (aux_sym_822 (τ false)) (aux_sym_822 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (submoduleDef_133 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((aux_sym_7454 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (submoduleDef_133 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [aux_eq_lem_12910, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have aux_sym_4104 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_step_12115 := le_of_lin_indep_sum_lem ((hg _ aux_sym_4104).1 n) (fun i => y (w i)) (fun i => aux_lem_804 (aux_sym_7917 _ _ (h_step_40688 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_step_12115
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => aux_eq_lem_2947 _ (aux_eq_zero_lem_1877 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, aux_sym_5701 ε (auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 (y (w i))))) →
      ∀ i, auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 (y (w i))) = 0 := by
    intro τ' hτ'
    refine eq_zero_of_submodule_sum_lem_2 _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_step_12115 ?_
    · rw [← hW, aux_eq_lem_15684]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have h_step_31128 := hz τ hτ fun i p q => by
    obtain ⟨L, aux_sym_9303, hL2, aux_sym_7299⟩ := h_step_40688 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact aux_sym_9303.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← aux_sym_7299, List.prod_inv_reverse]⟩
    rw [map_inv, (aux_eq_lem_16387 aux_sym_1247 _ (F.mem τ hτ false)).2] at h1
    have h_step_25833 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7917 _ _ (h_step_40688 i)
    refine le_trans (of_card_lem_101 _ _ v hm hB aux_sym_5952 (aux_lem_804 aux_sym_8407 hBe) (aux_lem_804 aux_sym_6691 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) h_step_25833).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → aux_sym_3628 g => aux_sym_822 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have aux_sym_3246 := eq_zero_of_continuous_lem F.conn (fun τ' i => auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 (y (w i))))
    (fun i => (continuous_lem_29 (aux_sym_7674 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ h_step_31128
  intro τ' hτ'
  have h2 : auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 v) = 0 := by
    have h3 : aux_sym_7674 v ∈ submoduleDef_133 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (aux_sym_3246 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]

end aux_sym_9078.aux_sym_6091.aux_sym_6404
