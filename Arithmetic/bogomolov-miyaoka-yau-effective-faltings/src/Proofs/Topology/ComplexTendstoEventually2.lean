import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology Equiv

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

variable {d : ℕ}

private def auxDef_11129 (y : AuxStruct22 d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def aux_decl_128 (y : AuxStruct22 d) : Perm (Fin d) := (Tuple.sort (auxDef_11129 y))⁻¹

private theorem aux_iff_lem_1003 (y y' : AuxStruct22 d) (i j : Fin d) :
    auxDef_11129 y i < auxDef_11129 y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem aux_injective_lem_103 {y : AuxStruct22 d} (hy : Function.Injective y) :
    Function.Injective (auxDef_11129 y) := by
  intro i j h
  apply hy
  simp only [auxDef_11129, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem aux_iff_lem_1292 {y : AuxStruct22 d} (hy : Function.Injective y) (i j : Fin d) :
    aux_decl_128 y i < aux_decl_128 y j ↔ auxDef_11129 y i < auxDef_11129 y j := by
  have hm : StrictMono (auxDef_11129 y ∘ Tuple.sort (auxDef_11129 y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((aux_injective_lem_103 hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := aux_decl_128 y i) (b := aux_decl_128 y j)
  simp only [Function.comp_apply, aux_decl_128, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def AuxNs894 (y y' : AuxStruct22 d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem eventually_nhds_lem_4 (y : AuxStruct22 d) : ∀ᶠ y' in 𝓝 y, AuxNs894 y y' := by
  unfold AuxNs894
  simp only [eventually_all]
  intro i j
  have aux_sym_8919 : ∀ k, Continuous fun y' : AuxStruct22 d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have aux_sym_6739 : ∀ k, Continuous fun y' : AuxStruct22 d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(aux_sym_8919 i).continuousAt.eventually_lt (aux_sym_8919 j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(aux_sym_6739 i).continuousAt.eventually_lt (aux_sym_6739 j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem complex_exp_eq_lem_19 (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem lt_of_finset_lem_26 {S : Finset (Fin d)} {y : AuxStruct22 d} {φ : ℝ} (h : AuxNs163 S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [complex_exp_eq_lem_19] at this

private theorem aux_le_lem_9771 (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have h_step_47494 : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [h_step_47494, he.neg_one_zpow, one_mul]
    exact ht
  · rw [h_step_47494, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem lt_of_finset_lem_5 {S : Finset (Fin d)} {y : AuxStruct22 d} {k : ℤ} (h : AuxNs163 S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := lt_of_finset_lem_26 h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem aux_lem_411 (B : SubgroupFinsetStruct d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem aux_lem_15178 {x x' x'' : AuxStruct22 d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : AuxNs894 x x')
    (h₂ : AuxNs894 x' x'') : auxDef_8143 (aux_decl_128 x' * (aux_decl_128 x)⁻¹) (aux_decl_128 x'' * (aux_decl_128 x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (aux_decl_128 x).surjective p
  obtain ⟨j, rfl⟩ := (aux_decl_128 x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [aux_iff_lem_1292 hx, aux_iff_lem_1003] at hpq
  rw [aux_iff_lem_1292 hx', aux_iff_lem_1003] at hqp
  rw [aux_iff_lem_1292 hx'', aux_iff_lem_1003]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have aux_sym_6739 := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def auxDef_9961 (B : SubgroupFinsetStruct d) (y y' : {y : AuxStruct22 d // Function.Injective y}) : B.G :=
  B.lift (aux_decl_128 y'.1 * (aux_decl_128 y.1)⁻¹)

private theorem aux_lem_13491 (B : SubgroupFinsetStruct d) : auxDef_7880 (auxDef_9961 B) := by
  refine ⟨fun x => by simp [auxDef_9961, aux_lem_411], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (eventually_nhds_lem_4 x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (eventually_nhds_lem_4 x'.1)] with x'' h₂
  simp only [auxDef_9961]
  rw [← B.lift_mul _ _ (aux_lem_15178 x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def finsetDef_214 (B : SubgroupFinsetStruct d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem aux_eq_lem_16218 (B : SubgroupFinsetStruct d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.aux_sym_2165]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem eq_of_finset_lem_330 (B : SubgroupFinsetStruct d) (P : Finset (Fin d)) (k : ℤ) :
    finsetDef_214 B P (k + 2) = B.z (finsetDef_214 B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [finsetDef_214, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem finset_ne_lem_2 {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : AuxStruct22 d) :
    (S.map (aux_decl_128 y).toEmbedding).Nonempty ∧ S.map (aux_decl_128 y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (aux_decl_128 y i)
  simpa [Finset.mem_map_equiv] using this

private theorem eq_of_finset_lem_61 (y y' : AuxStruct22 d) (S : Finset (Fin d)) :
    (S.map (aux_decl_128 y).toEmbedding).map (aux_decl_128 y' * (aux_decl_128 y)⁻¹).toEmbedding = S.map (aux_decl_128 y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem of_finset_lem_290 (B : SubgroupFinsetStruct d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : AuxStruct22 d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : AuxNs894 y y') {φ : ℝ} (hsep : AuxNs163 S y φ) :
    finsetDef_214 B (S.map (aux_decl_128 y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (aux_decl_128 y' * (aux_decl_128 y)⁻¹) • finsetDef_214 B (S.map (aux_decl_128 y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := finset_ne_lem_2 hS hS' y
  have aux_sym_446 := B.aux_sym_10507 _ hP hP'
  simp only [finsetDef_214, aux_eq_lem_16218]
  congr 1
  split_ifs with he
  · rw [(aux_sym_446.1 _ ?_), eq_of_finset_lem_61]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (aux_decl_128 y).surjective p
    obtain ⟨j, rfl⟩ := (aux_decl_128 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [aux_iff_lem_1292 hy, aux_iff_lem_1003] at hqp
    rw [aux_iff_lem_1292 hy', aux_iff_lem_1003]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := lt_of_finset_lem_26 hsep hp hq
      have hs := (aux_le_lem_9771 φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(aux_sym_446.2.1 _ ?_), eq_of_finset_lem_61]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (aux_decl_128 y).surjective p
    obtain ⟨j, rfl⟩ := (aux_decl_128 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [aux_iff_lem_1292 hy, aux_iff_lem_1003] at hpq
    rw [aux_iff_lem_1292 hy', aux_iff_lem_1003]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := lt_of_finset_lem_26 hsep hp hq
      have hs := (aux_le_lem_9771 φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem eq_of_finset_lem_249 (B : SubgroupFinsetStruct d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : AuxStruct22 d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    finsetDef_214 B (S.map (aux_decl_128 y).toEmbedding) (k - 1) = finsetDef_214 B (S.map (aux_decl_128 y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := finset_ne_lem_2 hS hS' y
  have aux_sym_446 := B.aux_sym_10507 _ hP hP'
  simp only [finsetDef_214]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, aux_sym_446.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (aux_decl_128 y).surjective p
    obtain ⟨j, rfl⟩ := (aux_decl_128 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [aux_iff_lem_1292 hy, aux_iff_lem_1003]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, aux_sym_446.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (aux_decl_128 y).surjective p
    obtain ⟨j, rfl⟩ := (aux_decl_128 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [aux_iff_lem_1292 hy, aux_iff_lem_1003]
    exact Or.inl ((h i hp j hq).2 he)

private theorem eventually_nhds_eq_lem_15 (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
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

private theorem aux_eq_lem_14525 (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem aux_lem_18335 : eventuallyNhdsFinsetDef := by
  intro d B
  refine ⟨auxDef_9961 B, aux_lem_13491 B, fun S hS hS' =>
    ⟨fun x => finsetDef_214 B (S.map (aux_decl_128 x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have h_step_42453 : ∀ᶠ x' : {y : AuxStruct22 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        AuxNs894 y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (eventually_nhds_lem_4 y)
    have hangle : ∀ᶠ x' : {y : AuxStruct22 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : AuxStruct22 d // Function.Injective y} × ℝ))
        (eventually_nhds_eq_lem_15 φ)
    filter_upwards [h_step_42453, hangle] with x' h₁ h₂
    simp only [auxDef_9961]
    rw [← of_finset_lem_290 B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine eq_of_finset_lem_249 B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := lt_of_finset_lem_5 (hφ ▸ hx : AuxNs163 S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [aux_eq_lem_14525]
    exact eq_of_finset_lem_330 B _ _

end aux_sym_5167.aux_sym_7962.Order
