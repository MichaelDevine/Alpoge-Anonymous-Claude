import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology Equiv

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

variable {d : ℕ}

private def coreArithmeticDef_2304 (y : Space2 d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def inj_exists_of_matrix_lem (y : Space2 d) : Perm (Fin d) := (Tuple.sort (coreArithmeticDef_2304 y))⁻¹

private theorem core_arithmetic_iff_lem_524 (y y' : Space2 d) (i j : Fin d) :
    coreArithmeticDef_2304 y i < coreArithmeticDef_2304 y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem inj_prop_lem_58 {y : Space2 d} (hy : Function.Injective y) :
    Function.Injective (coreArithmeticDef_2304 y) := by
  intro i j h
  apply hy
  simp only [coreArithmeticDef_2304, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem core_arithmetic_iff_of_inj_lem_8 {y : Space2 d} (hy : Function.Injective y) (i j : Fin d) :
    inj_exists_of_matrix_lem y i < inj_exists_of_matrix_lem y j ↔ coreArithmeticDef_2304 y i < coreArithmeticDef_2304 y j := by
  have hm : StrictMono (coreArithmeticDef_2304 y ∘ Tuple.sort (coreArithmeticDef_2304 y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((inj_prop_lem_58 hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := inj_exists_of_matrix_lem y i) (b := inj_exists_of_matrix_lem y j)
  simp only [Function.comp_apply, inj_exists_of_matrix_lem, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def MatrixLinearNs300 (y y' : Space2 d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem cont_eventually_lem_10 (y : Space2 d) : ∀ᶠ y' in 𝓝 y, MatrixLinearNs300 y y' := by
  unfold MatrixLinearNs300
  simp only [eventually_all]
  intro i j
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ k, Continuous fun y' : Space2 d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have core_arithmetic_eq_of_has_deriv_lem : ∀ k, Continuous fun y' : Space2 d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(core_arithmetic_eq_of_has_deriv_lem_2 i).continuousAt.eventually_lt (core_arithmetic_eq_of_has_deriv_lem_2 j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(core_arithmetic_eq_of_has_deriv_lem i).continuousAt.eventually_lt (core_arithmetic_eq_of_has_deriv_lem j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem core_arithmetic_eq_lem_10788 (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem core_arithmetic_lt_lem_884 {S : Finset (Fin d)} {y : Space2 d} {φ : ℝ} (h : CoreArithmeticNs82 S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [core_arithmetic_eq_lem_10788] at this

private theorem core_arithmetic_le_lem_6212 (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have h_mem_hyp_3698 : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [h_mem_hyp_3698, he.neg_one_zpow, one_mul]
    exact ht
  · rw [h_mem_hyp_3698, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem core_arithmetic_lt_lem_140 {S : Finset (Fin d)} {y : Space2 d} {k : ℤ} (h : CoreArithmeticNs82 S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := core_arithmetic_lt_lem_884 h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem core_arithmetic_eq_lem_198 (B : CoreArithmeticStruct6 d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem core_arithmetic_prop_of_inj_lem_24 {x x' x'' : Space2 d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : MatrixLinearNs300 x x')
    (h₂ : MatrixLinearNs300 x' x'') : IsCoreArithmeticLtPred52 (inj_exists_of_matrix_lem x' * (inj_exists_of_matrix_lem x)⁻¹) (inj_exists_of_matrix_lem x'' * (inj_exists_of_matrix_lem x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (inj_exists_of_matrix_lem x).surjective p
  obtain ⟨j, rfl⟩ := (inj_exists_of_matrix_lem x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [core_arithmetic_iff_of_inj_lem_8 hx, core_arithmetic_iff_lem_524] at hpq
  rw [core_arithmetic_iff_of_inj_lem_8 hx', core_arithmetic_iff_lem_524] at hqp
  rw [core_arithmetic_iff_of_inj_lem_8 hx'', core_arithmetic_iff_lem_524]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have core_arithmetic_eq_of_has_deriv_lem := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def injDef_96 (B : CoreArithmeticStruct6 d) (y y' : {y : Space2 d // Function.Injective y}) : B.G :=
  B.lift (inj_exists_of_matrix_lem y'.1 * (inj_exists_of_matrix_lem y.1)⁻¹)

private theorem core_arithmetic_eq_lem_10426 (B : CoreArithmeticStruct6 d) : IsCoreArithmeticNeZeroPred26 (injDef_96 B) := by
  refine ⟨fun x => by simp [injDef_96, core_arithmetic_eq_lem_198], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (cont_eventually_lem_10 x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (cont_eventually_lem_10 x'.1)] with x'' h₂
  simp only [injDef_96]
  rw [← B.lift_mul _ _ (core_arithmetic_prop_of_inj_lem_24 x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def coreArithmeticDef_1386 (B : CoreArithmeticStruct6 d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem core_arithmetic_eq_lem_25130 (B : CoreArithmeticStruct6 d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.val_exists_lem_30]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem core_arithmetic_eq_lem_19756 (B : CoreArithmeticStruct6 d) (P : Finset (Fin d)) (k : ℤ) :
    coreArithmeticDef_1386 B P (k + 2) = B.z (coreArithmeticDef_1386 B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [coreArithmeticDef_1386, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem core_arithmetic_ne_lem_44 {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : Space2 d) :
    (S.map (inj_exists_of_matrix_lem y).toEmbedding).Nonempty ∧ S.map (inj_exists_of_matrix_lem y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (inj_exists_of_matrix_lem y i)
  simpa [Finset.mem_map_equiv] using this

private theorem core_arithmetic_eq_lem_3260 (y y' : Space2 d) (S : Finset (Fin d)) :
    (S.map (inj_exists_of_matrix_lem y).toEmbedding).map (inj_exists_of_matrix_lem y' * (inj_exists_of_matrix_lem y)⁻¹).toEmbedding = S.map (inj_exists_of_matrix_lem y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem core_arithmetic_eq_of_inj_lem_92 (B : CoreArithmeticStruct6 d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : Space2 d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : MatrixLinearNs300 y y') {φ : ℝ} (hsep : CoreArithmeticNs82 S y φ) :
    coreArithmeticDef_1386 B (S.map (inj_exists_of_matrix_lem y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (inj_exists_of_matrix_lem y' * (inj_exists_of_matrix_lem y)⁻¹) • coreArithmeticDef_1386 B (S.map (inj_exists_of_matrix_lem y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := core_arithmetic_ne_lem_44 hS hS' y
  have polynomial_rings_eq_lem_148 := B.prop_fld_2290 _ hP hP'
  simp only [coreArithmeticDef_1386, core_arithmetic_eq_lem_25130]
  congr 1
  split_ifs with he
  · rw [(polynomial_rings_eq_lem_148.1 _ ?_), core_arithmetic_eq_lem_3260]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (inj_exists_of_matrix_lem y).surjective p
    obtain ⟨j, rfl⟩ := (inj_exists_of_matrix_lem y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [core_arithmetic_iff_of_inj_lem_8 hy, core_arithmetic_iff_lem_524] at hqp
    rw [core_arithmetic_iff_of_inj_lem_8 hy', core_arithmetic_iff_lem_524]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := core_arithmetic_lt_lem_884 hsep hp hq
      have hs := (core_arithmetic_le_lem_6212 φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(polynomial_rings_eq_lem_148.2.1 _ ?_), core_arithmetic_eq_lem_3260]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (inj_exists_of_matrix_lem y).surjective p
    obtain ⟨j, rfl⟩ := (inj_exists_of_matrix_lem y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [core_arithmetic_iff_of_inj_lem_8 hy, core_arithmetic_iff_lem_524] at hpq
    rw [core_arithmetic_iff_of_inj_lem_8 hy', core_arithmetic_iff_lem_524]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := core_arithmetic_lt_lem_884 hsep hp hq
      have hs := (core_arithmetic_le_lem_6212 φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem core_arithmetic_eq_of_inj_lem_74 (B : CoreArithmeticStruct6 d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : Space2 d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    coreArithmeticDef_1386 B (S.map (inj_exists_of_matrix_lem y).toEmbedding) (k - 1) = coreArithmeticDef_1386 B (S.map (inj_exists_of_matrix_lem y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := core_arithmetic_ne_lem_44 hS hS' y
  have polynomial_rings_eq_lem_148 := B.prop_fld_2290 _ hP hP'
  simp only [coreArithmeticDef_1386]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, polynomial_rings_eq_lem_148.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (inj_exists_of_matrix_lem y).surjective p
    obtain ⟨j, rfl⟩ := (inj_exists_of_matrix_lem y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [core_arithmetic_iff_of_inj_lem_8 hy, core_arithmetic_iff_lem_524]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, polynomial_rings_eq_lem_148.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (inj_exists_of_matrix_lem y).surjective p
    obtain ⟨j, rfl⟩ := (inj_exists_of_matrix_lem y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [core_arithmetic_iff_of_inj_lem_8 hy, core_arithmetic_iff_lem_524]
    exact Or.inl ((h i hp j hq).2 he)

private theorem core_arithmetic_eventually_lem_114 (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
    (⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) := by
  set k := ⌊φ / Real.pi⌋
  have hc : Tendsto (fun φ' : ℝ => φ' / Real.pi) (𝓝 φ) (𝓝 (φ / Real.pi)) :=
    (continuous_id.div_const _).tendsto φ
  have hlo := Int.floor_le (φ / Real.pi)
  have hhi := Int.lt_floor_add_one (φ / Real.pi)
  have h₁ : ∀ᶠ φ' in 𝓝 φ, (k : ℝ) - 1 < φ' / Real.pi := hc.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ φ' in 𝓝 φ, φ' / Real.pi < k + 1 := hc.eventually (gt_mem_nhds hhi)
  by_cases hk : (k : ℝ) < φ / Real.pi
  · filter_upwards [h₂, hc.eventually (lt_mem_nhds hk)] with φ' a b
    left
    rw [Int.floor_eq_iff]
    exact ⟨b.le, a⟩
  · have hr : φ / Real.pi = k := le_antisymm (not_lt.mp hk) hlo
    filter_upwards [h₁, h₂] with φ' a b
    by_cases hk' : (k : ℝ) ≤ φ' / Real.pi
    · left
      rw [Int.floor_eq_iff]
      exact ⟨hk', b⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · rw [div_eq_iff Real.pi_ne_zero] at hr
        exact hr

private theorem core_arithmetic_eq_lem_22516 (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem core_arithmetic_eq_lem_14160 : IsInjEventuallyPred := by
  intro d B
  refine ⟨injDef_96 B, core_arithmetic_eq_lem_10426 B, fun S hS hS' =>
    ⟨fun x => coreArithmeticDef_1386 B (S.map (inj_exists_of_matrix_lem x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have h_step_hyp_47996 : ∀ᶠ x' : {y : Space2 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        MatrixLinearNs300 y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (cont_eventually_lem_10 y)
    have hangle : ∀ᶠ x' : {y : Space2 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : Space2 d // Function.Injective y} × ℝ))
        (core_arithmetic_eventually_lem_114 φ)
    filter_upwards [h_step_hyp_47996, hangle] with x' h₁ h₂
    simp only [injDef_96]
    rw [← core_arithmetic_eq_of_inj_lem_92 B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine core_arithmetic_eq_of_inj_lem_74 B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := core_arithmetic_lt_lem_140 (hφ ▸ hx : CoreArithmeticNs82 S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [core_arithmetic_eq_lem_22516]
    exact core_arithmetic_eq_lem_19756 B _ _

end Arithmetic2.MilnorWood.Order
