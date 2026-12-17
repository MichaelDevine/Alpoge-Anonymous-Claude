import Proofs.Matrix.MatrixSubmoduleLinIndepEq8
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleComplex15
import Proofs.Matrix.MatrixDetLinIndep8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open scoped BoundedContinuousFunction
theorem aux_lem_24809 : aux_sym_10665.auxDef_10560 → aux_sym_10278.AuxNs6295 → AuxNs6079 → AuxNs2645 → AuxNs893 → AuxNs4179 := by
  intro h_step_41740 h_step_9985 h_step_43515 h_step_16022 h_step_53858 η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_10311, aux_sym_6289, -, hA⟩ := h_step_43515 η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_9065, h_step_32496, -, hL⟩ := h_step_16022 D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_3979, hM⟩ := h_step_9985 D₀ h_step_26491.aux_sym_10990.1 n
  obtain ⟨c, h_step_54585, aux_sym_10160, hc⟩ := aux_sym_4729.aux_sym_10314.aux_lem_7949 <| show ∃ c : ℕ, aux_sym_10311 ≤ c ∧ aux_sym_9065 ≤ c ∧ 3 * (aux_sym_10311 + (aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) +
      2 * (5 ^ aux_sym_10311 * 3 ^ ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) * ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311 + 1).factorial) + 1 ≤ c from
    ⟨3 * (aux_sym_10311 + (aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) + 2 * (5 ^ aux_sym_10311 * 3 ^ ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311) *
      ((aux_sym_9065 + (aux_sym_3979 + n + 1)) * aux_sym_10311 + 1).factorial) + 1 + aux_sym_10311 + aux_sym_9065, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813 k k₀ N z f hk hk₀ hB h_step_53547 hf
  have hΓ : Γ ≤ D.aux_sym_5807 3 := h_step_4813.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_step_41740 D
  have h_step_8739 : ∀ y ∈ D.X, 0 < aux_decl_156 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have aux_sym_4074 : 2 ≤ X + Y + 2 := by omega
  have h_step_53852 : c < 2 ^ c := Nat.lt_two_pow_self
  have h_step_18364 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left aux_sym_4074 c
  have h_step_26239 : aux_sym_10311 ≤ k₀ := by omega
  have h_step_22207 : (X + 2) ^ aux_sym_9065 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) aux_sym_9065) (Nat.pow_le_pow_right (by omega) aux_sym_10160)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_step_52375, h_step_24061, h_step_7645⟩ := hL D ι X t h_step_25827 hn hBC h_step_9502 B k₀ h_step_22207
  have h_step_39483 : aux_sym_4509 D Γ 1 k₀ u₀ := of_subgroup_complex_lem_16 h_step_52375.1 hΓ
  have hde : aux_decl_190 D ≤ n := by
    unfold aux_decl_190 aux_sym_3558
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ aux_sym_3979 * Y * (k₀ + k + 1) ^ aux_decl_190 D := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hd₀
  have h_step_45763 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (aux_sym_3979 + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ aux_sym_3979 ≤ (X + Y + k + k₀ + 2) ^ aux_sym_3979 := Nat.pow_le_pow_left (by omega) aux_sym_3979
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ aux_decl_190 D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ aux_sym_3979 * Y * (k₀ + k + 1) ^ aux_decl_190 D ≤ (X + Y + k + k₀ + 2) ^ aux_sym_3979 * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (aux_sym_3979 + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ aux_sym_9065 := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hP
  have h_step_17411 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have h_step_40286 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hκ
  have h_step_9480 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_step_38926 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ aux_sym_9065 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 h_step_40286)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ aux_sym_10311 ≤ B := by
    have := le_of_log_lem_6 (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y aux_sym_10311 aux_sym_9065 (aux_sym_3979 + n + 1) c (by omega) (by omega) (by omega)
      h_step_45763 (by omega) hc hB h_step_38926
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, aux_sym_4509 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_step_25827 hn hBC h_step_4813 h1 h2
  have h_step_35489 : ∀ a, aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ c) k (complexSumDef_12 f a) := fun a => sum_of_subgroup_complex_lem_2 (fun j => (hf j).1) a
  have h_step_22123 : ∀ a, aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ aux_sym_10311) k (complexSumDef_12 f a) :=
    fun a => of_subgroup_lem_22 (h_step_35489 a) (Nat.pow_le_pow_right hB1 h_step_54585)
  have h_step_36575 : ∀ j i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold auxDef_5024 AuxNs366 at this; exact this
  have h_step_49649 : ∀ a i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => norm_sum_le_of_complex_lem_3 a (fun j => f j i l) y (fun j => h_step_36575 j i l hl y hy)
  have h_step_39431 : ∀ a i l y, aux_sym_10258 D B (t i) l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → aux_sym_4509 D Γ l k (complexSumDef_12 f a i l) := by
    intro a i l y hl hy
    have h := h_step_35489 a
    unfold aux_sym_5356 AuxNs366 at h
    unfold aux_sym_4509
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [aux_eq_lem_4402 hcomm] at e
  have aux_sym_8976 : ∀ a i l y, aux_sym_10258 D B (t i) l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → ∀ M : ℝ,
      (∀ y' ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * complexSumDef_12 f a i l) y' ≤ M) →
        aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have aux_sym_8036 : (aux_sym_2804 D k (complexSumDef_12 f a i l) '' aux_sym_4831 D (aux_sym_1372 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (aux_sym_2804 D k (complexSumDef_12 f a i l) '' aux_sym_4831 D (aux_sym_1372 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_step_49649 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_step_7645 Γ Y k (complexSumDef_12 f a i l) _ i l h_step_4813 hl (h_step_39431 a i l y hl hy)).2 hk
      (isLUB_csSup aux_sym_8036 hbdd)
    calc aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ sSup (aux_sym_2804 D k (complexSumDef_12 f a i l) '' aux_sym_4831 D (aux_sym_1372 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : auxDef_1238 D t B), ‖complexDef_219 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_eq_lem_91]
    show aux_sym_2804 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [eq_of_complex_lem_137]
    have a1 := h_step_24061 _ (aux_mem_lem_1994 p.2.2)
    have a2 := h_step_36575 j _ _ p.2.1 _ p.2.2
    have a3 := le_of_complex_lem_104 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have aux_sym_6438 := le_of_complex_lem_104 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (auxDef_1238 D t B →ᵇ ℂ),
      g = fun j => complexNormDef_33 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have h_step_2441 : ∀ (a : Fin (N + 1) → ℂ) (p : auxDef_1238 D t B),
      (∑ j, a j • g j) p = complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, eq_of_norm_lem_18, complexDef_219, complexSumDef_12, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (auxDef_1238 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, aux_sym_4509 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complexDef_219 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', of_subgroup_complex_lem_5 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold complexDef_219; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, complex_of_subgroup_lem_2, fun p => by simp [complexDef_219]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, of_subgroup_complex_lem_23 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold complexDef_219; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_step_14838 : ∀ φ, φ ∈ V ↔ ∃ w, aux_sym_4509 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complexDef_219 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have h_step_51279 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, aux_sym_4509 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : auxDef_1238 D t B →ᵇ ℂ) p = complexDef_219 (k₀ + k) (fun _ _ => w) p := fun φ => (h_step_14838 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : auxDef_1238 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(aux_decl_156 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold complexDef_219; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (aux_mem_lem_1994 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => h_step_53547.2 _ (hW φ).1
    choose b hb using hb
    have h_step_3260 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_step_3260.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (auxDef_1238 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_step_1048 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h_step_40784 : ∀ i l y, aux_sym_10258 D B (t i) l → y ∈ aux_sym_4831 D (aux_sym_1372 l) → aux_sym_2804 D k (complexSumDef_12 f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply aux_sym_8976 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (auxDef_2055 i l y' hl hy')
      rw [h_step_2441, norm_eq_lem_91] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_step_5638 : ∀ i l, complexSumDef_12 f a i l = (m : ℂ) • complexSumDef_12 f a' i l := by
      intro i l; funext y
      have h_step_11822 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [complexSumDef_12, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_step_34844 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_step_25799 : auxDef_5024 D t B k (complexSumDef_12 f a') 1 := by
      unfold auxDef_5024 AuxNs366; intro i l hl y hy
      have h1 := h_step_40784 i l y hl hy
      rw [h_step_5638, norm_eq_of_complex_lem_10, h_step_34844] at h1
      nlinarith [le_of_complex_lem_104 D k (complexSumDef_12 f a' i l) y]
    obtain ⟨v', hv', h_step_49380⟩ := hA D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813 k k₀ κ (complexSumDef_12 f a') u₀ h_step_26239 hBA (h_step_22123 a')
      h_step_25799 h_step_39483 h_step_24061
    unfold auxDef_5024 AuxNs366 at h_step_49380
    have h_step_19575 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : auxDef_1238 D t B, ‖complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p -
        complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_step_5638 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p - complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a' i l - v') p := by
        unfold complexDef_219
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(aux_decl_156 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_step_34844, norm_eq_lem_91]
      exact mul_le_mul_of_nonneg_left (h_step_49380 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : auxDef_1238 D t B, ‖complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [h_step_2441] at h2
      have h3 := norm_sub_norm_le (complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p)
        (complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (complexDef_219 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (complexDef_219 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨complexNormDef_33 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_step_14838 _).mpr ⟨(m : ℂ) • v', of_subgroup_complex_lem_23 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - complexNormDef_33 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, eq_of_norm_lem_18, h_step_2441]
      exact hdiff p
    have h_step_3918 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have aux_sym_5488 : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_step_39658 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log aux_sym_5488, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - complexNormDef_33 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_step_3918 hnorm (norm_nonneg _) aux_sym_5488.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_step_39658 aux_sym_5488.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ aux_sym_5488.ne', one_mul]
  have h_step_7080 := h_step_53858 (auxDef_1238 D t B →ᵇ ℂ) U V (min N d₀) h_step_51279 h_step_1048
  have h_step_32633 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_step_21558 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_step_21558.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans h_step_7080
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h_step_32633
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold AuxNs366
  intro i l hl y hy
  have aux_sym_6647 : ∀ y' ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * complexSumDef_12 f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (auxDef_2055 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [h_step_2441] at h1
    have h2 := norm_eq_lem_91 (k₀ + k) (fun i l => u₀ * complexSumDef_12 f a i l) (auxDef_2055 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := aux_sym_8976 a i l y hl hy 0 aux_sym_6647
  rw [mul_zero] at h1
  have h2 : aux_sym_2804 D k (complexSumDef_12 f a i l) y = 0 := le_antisymm h1 (le_of_complex_lem_104 _ _ _ _)
  unfold aux_sym_2804 at h2
  have hsq : 0 < √(aux_decl_156 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (h_step_8739 y (aux_mem_lem_1994 hy)) k)
  have h3 : ‖complexSumDef_12 f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [complexSumDef_12, Finset.sum_apply] using h3
end aux_sym_6671.aux_sym_6529
