import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112Part2

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma matrix_linear_eq_zero_lem_1148 {s : Set E} {v x : E} (hx : x ∈ span ℝ s)
    (h : ∀ y ∈ s, ⟪y, v⟫_ℝ = 0) : ⟪x, v⟫_ℝ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]

private lemma matrix_linear_mem_lem_1984 {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) :
    f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n]
  nth_rw 1 [gramSchmidt_def'' ℝ f n]
  rw [add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hk)))

private lemma matrix_linear_eq_lem_11808 {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (f : ι → E) (n : ι) (v : E) (h₁ : f n - v ∈ span ℝ (f '' Set.Iio n))
    (h₂ : ∀ x ∈ f '' Set.Iio n, ⟪x, v⟫_ℝ = 0) : gramSchmidt ℝ f n = v := by
  have hg : ∀ x ∈ f '' Set.Iio n, ⟪x, gramSchmidt ℝ f n⟫_ℝ = 0 := by
    rintro _ ⟨k, hk, rfl⟩
    rw [real_inner_comm]
    exact gramSchmidt_inv_triangular ℝ f hk
  have hd : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    convert sub_mem h₁ (matrix_linear_mem_lem_1984 f n) using 1
    abel
  have h0 : ⟪gramSchmidt ℝ f n - v, gramSchmidt ℝ f n - v⟫_ℝ = 0 := by
    rw [inner_sub_right, matrix_linear_eq_zero_lem_1148 hd hg, matrix_linear_eq_zero_lem_1148 hd h₂,
      sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

theorem norm_eq_lem_130 {d : ℕ} (b : Fin (d + 1) → E) (i : Fin d) :
    gramSchmidt ℝ b i.succ = gramSchmidt ℝ
        (fun j : Fin d => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0) i := by
  set c : Fin d → E := fun j => b j.succ - (⟪b 0, b j.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0 with hc
  have hc0 : ∀ j, ⟪b 0, c j⟫_ℝ = 0 := by
    intro j
    by_cases h : b 0 = 0
    · simp [hc, h]
    · have hn : ‖b 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
      simp only [hc, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ hn, sub_self]
  have hb : ∀ k : Fin d, b k.succ = c k + (⟪b 0, b k.succ⟫_ℝ / ‖b 0‖ ^ 2) • b 0 := by
    intro k
    simp [hc]
  have h0 : b 0 ∈ span ℝ (b '' Set.Iio i.succ) := subset_span ⟨0, Fin.succ_pos i, rfl⟩
  have hg0 : ⟪b 0, gramSchmidt ℝ c i⟫_ℝ = 0 := by
    rw [real_inner_comm]
    refine matrix_linear_eq_zero_lem_1148 (gramSchmidt_mem_span ℝ c le_rfl) ?_
    rintro _ ⟨j, -, rfl⟩
    rw [real_inner_comm]
    exact hc0 j
  apply matrix_linear_eq_lem_11808
  · have hK : span ℝ (c '' Set.Iio i) ≤ span ℝ (b '' Set.Iio i.succ) := by
      rw [span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact sub_mem (subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩) (smul_mem _ _ h0)
    have h2 : b i.succ - c i ∈ span ℝ (b '' Set.Iio i.succ) := by
      rw [hb i, add_sub_cancel_left]
      exact smul_mem _ _ h0
    convert add_mem h2 (hK (matrix_linear_mem_lem_1984 c i)) using 1
    abel
  · rintro _ ⟨k, hk, rfl⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · exact hg0
    · rw [hb k, inner_add_left, real_inner_smul_left, hg0, mul_zero, add_zero, real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ c (Fin.succ_lt_succ_iff.1 hk)

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_exists_of_lin_indep_lem_2 {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (hd : 0 < d) :
    ∃ v ∈ span ℤ (Set.range b), v ≠ 0 ∧ ∀ x ∈ span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  classical
  set f := Fintype.linearCombination ℝ b with h_step_hyp_3754
  have hinj : Function.Injective f := hb.fintypeLinearCombination_injective
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz f).mp hinj
  have hmem : ∀ x, x ∈ span ℤ (Set.range b) ↔ ∃ c : Fin d → ℤ, f (fun i => (c i : ℝ)) = x := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp [h_step_hyp_3754, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  set R := ‖b ⟨0, hd⟩‖
  set N : ℕ := ⌈(K : ℝ) * R⌉₊
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with prod_prop_lem
  set T : Set E := {x | x ∈ span ℤ (Set.range b) ∧ x ≠ 0 ∧ ‖x‖ ≤ R}
  have hT : T.Finite := by
    refine ((box : Set (Fin d → ℤ)).toFinite.image (fun c => f (fun i => (c i : ℝ)))).subset ?_
    rintro x ⟨hx, -, hxR⟩
    obtain ⟨c, rfl⟩ := (hmem x).1 hx
    refine ⟨c, ?_, rfl⟩
    rw [Finset.mem_coe, prod_prop_lem, Fintype.mem_piFinset]
    intro i
    have h1 : ‖(fun i => (c i : ℝ))‖ ≤ K * ‖f (fun i => (c i : ℝ))‖ :=
      ZeroHomClass.bound_of_antilipschitz f hK _
    have h2 : |(c i : ℝ)| ≤ N := by
      calc |(c i : ℝ)| = ‖(fun i => (c i : ℝ)) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fun i => (c i : ℝ)‖ := norm_le_pi_norm (fun i => (c i : ℝ)) i
        _ ≤ K * R := h1.trans (by gcongr)
        _ ≤ N := Nat.le_ceil _
    have h3 : |c i| ≤ (N : ℤ) := by exact_mod_cast h2
    exact Finset.mem_Icc.mpr (abs_le.mp h3)
  have coeff_ne_zero_of_val_lem : T.Nonempty := ⟨b ⟨0, hd⟩, subset_span ⟨_, rfl⟩, hb.ne_zero _, le_rfl⟩
  obtain ⟨v, ⟨core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, h_mem_hyp_3984⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image T (fun x => ‖x‖) hT coeff_ne_zero_of_val_lem
  refine ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, fun x hx hx0 => ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · exact artin_galois_exists_of_submodule_matrix_lem x ⟨hx, hx0, hxR⟩
  · exact h_mem_hyp_3984.trans (le_of_not_ge hxR)

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lin_indep_eq_lem_58 {d : ℕ} (b : Fin (d + 1) → E) (hb : LinearIndependent ℝ b) (v : E)
    (core_arithmetic_eq_lem_15176 : v ∈ span ℤ (Set.range b)) (hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ,
             t = m) :
    ∃ b' : Fin (d + 1) → E, LinearIndependent ℝ b' ∧ span ℤ (Set.range b') = span ℤ (Set.range b) ∧
        b' 0 = v := by
  classical
  have h_step_hyp_47588 : LinearIndependent ℤ b := hb.restrict_scalars' ℤ
  have abs_sum_le_lem_246 : v ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hprim (1 / 2) (by simp)
    have h2 : (2 : ℝ) * m = 1 := by rw [← hm]; norm_num
    have h2' : (2 : ℤ) * m = 1 := by exact_mod_cast h2
    omega
  let w : span ℤ (Set.range b) := ⟨v, core_arithmetic_eq_lem_15176⟩
  obtain ⟨n, bM, bN, f, a, snf⟩ := (span ℤ {w}).smithNormalForm (Basis.span h_step_hyp_47588)
  have hn : n = 1 := by
    have hli : LinearIndependent ℤ (fun _ : Fin 1 => w) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      rw [Fin.sum_univ_one] at hg
      have hg' := congrArg Subtype.val hg
      rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, ZeroMemClass.coe_zero] at hg'
      exact_mod_cast (smul_eq_zero.mp hg').resolve_right abs_sum_le_lem_246
    have h1 := finrank_span_eq_card hli
    rw [Set.range_const, Fintype.card_fin] at h1
    rw [← h1, finrank_eq_card_basis bN, Fintype.card_fin]
  subst hn
  set c := bN.repr ⟨w, mem_span_singleton_self w⟩ 0
  set j := f 0
  set u := c * a 0
  have hwu : w = u • bM j := by
    have hs := bN.sum_repr ⟨w, mem_span_singleton_self w⟩
    rw [Fin.sum_univ_one] at hs
    have hs' := congrArg Subtype.val hs
    rw [Submodule.coe_smul, snf, smul_smul] at hs'
    exact hs'.symm
  have hvu : v = (u : ℝ) • (bM j : E) := by
    have := congrArg Subtype.val hwu
    rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] at this
    exact this
  have hu0 : (u : ℝ) ≠ 0 := by
    rintro h
    exact abs_sum_le_lem_246 (by rw [hvu, h, zero_smul])
  have hunit : IsUnit u := by
    obtain ⟨m, hm⟩ := hprim (u : ℝ)⁻¹ (by
        rw [hvu, smul_smul, inv_mul_cancel₀ hu0, one_smul]; exact (bM j).2)
    have h1 : (u : ℝ) * m = 1 := by rw [← hm, mul_inv_cancel₀ hu0]
    have h_eq_hyp_8490 : u * m = 1 := by exact_mod_cast h1
    exact ⟨⟨u, m, h_eq_hyp_8490, by rw [mul_comm]; exact h_eq_hyp_8490⟩, rfl⟩
  let b'' := (bM.reindex (Equiv.swap 0 j)).isUnitSMul (w := fun i => if i = 0 then u else 1)
    (fun i => by by_cases h : i = 0 <;> simp [h, hunit])
  have h_mem_hyp_2074 : span ℤ (Set.range fun i => (b'' i : E)) = span ℤ (Set.range b) := by
    rw [Set.range_comp' Subtype.val b'',
      show Subtype.val '' Set.range b'' = (span ℤ (Set.range b)).subtype '' Set.range b'' from rfl,
      Submodule.span_image, b''.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun i => (b'' i : E), ?_, ?_, ?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, h_mem_hyp_2074,
      span_span_of_tower, finrank_span_eq_card hb]
  · exact h_mem_hyp_2074
  · simp only [b'', Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_swap,
        Equiv.swap_apply_left,
      ↓reduceIte]
    rw [hvu, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def matrixLinearDef_1288 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub,
                        RingHom.id_apply]

private theorem norm_ne_zero_lem_50 (v x : E) : matrixLinearDef_1288 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem norm_ne_zero_lem_40 {v : E} (core_arithmetic_eq_lem_15176 : v ≠ 0) (x : E) : ⟪v, matrixLinearDef_1288 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [norm_ne_zero_lem_50, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ this, sub_self]

private theorem norm_ne_zero_lem_86 {v : E} (core_arithmetic_eq_lem_15176 : v ≠ 0) : matrixLinearDef_1288 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [norm_ne_zero_lem_50, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem norm_ne_zero_lem_90 (v x : E) : x - matrixLinearDef_1288 v x ∈ ℝ ∙ v := by
  rw [norm_ne_zero_lem_50, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem norm_eq_zero_lem_6 {v : E} (core_arithmetic_eq_lem_15176 : v ≠ 0) (x : E) : ‖matrixLinearDef_1288 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪matrixLinearDef_1288 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (matrixLinearDef_1288 v x), norm_ne_zero_lem_40 core_arithmetic_eq_lem_15176, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [norm_ne_zero_lem_50, sub_add_cancel, ← norm_ne_zero_lem_50] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

theorem abs_eq_lem_1074 : LinIndepSubmoduleStruct2 := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, h_step_hyp_16782, abs_sum_le_lem_246, h_step_hyp_36904⟩ := norm_exists_of_lin_indep_lem_2 b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ h_step_hyp_16782)
      by_contra coeff_ne_zero_of_val_lem
      have h1 := h_step_hyp_36904 _ hw (smul_ne_zero (sub_ne_zero.2 coeff_ne_zero_of_val_lem) abs_sum_le_lem_246)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 abs_sum_le_lem_246
      nlinarith
    obtain ⟨b', hb', h_mem_hyp_2074, h_ne_zero_hyp_1856⟩ := lin_indep_eq_lem_58 b hb v h_step_hyp_16782 hprim
    rw [← h_mem_hyp_2074] at h_step_hyp_16782 h_step_hyp_36904 hprim
    have h_lin_indep_hyp_82 : LinearIndependent ℝ fun j : Fin d => matrixLinearDef_1288 v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, h_ne_zero_hyp_1856, norm_ne_zero_lem_50, smul_sub,
          Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', h_step_hyp_62898, h_step_hyp_41060, h_step_hyp_60000⟩ := ih _ h_lin_indep_hyp_82
    have h_mem_hyp_882 : ∀ x ∈ span ℤ (Set.range b'), matrixLinearDef_1288 v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [h_step_hyp_41060]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [h_ne_zero_hyp_1856, norm_ne_zero_lem_86 abs_sum_le_lem_246]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => matrixLinearDef_1288 v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), matrixLinearDef_1288 v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l h_step_hyp_45838 h_step_hyp_50672 using fun j => hlift (c' j) (h_step_hyp_41060 ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have h_step_hyp_20000 : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact h_step_hyp_16782
        | succ j => rw [hBs]; exact h_step_hyp_45838 j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (h_mem_hyp_882 x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (h_step_hyp_45838 j))
        have hy0 : matrixLinearDef_1288 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, h_step_hyp_50672, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← norm_ne_zero_lem_50]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have h_lin_indep_hyp_110 : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_step_hyp_27034 := congrArg (matrixLinearDef_1288 v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at h_step_hyp_27034
      simp only [map_smul, hB0, hBs, norm_ne_zero_lem_86 abs_sum_le_lem_246, h_step_hyp_50672, smul_zero, zero_add] at h_step_hyp_27034
      have hs := Fintype.linearIndependent_iff.1 h_step_hyp_62898 _ h_step_hyp_27034
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right abs_sum_le_lem_246
      | succ j => exact hs j
    have h_step_hyp_47296 : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have h_step_hyp_1006 : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [norm_eq_lem_130]
      congr 1
      funext k
      rw [hB0, hBs, ← norm_ne_zero_lem_50, h_step_hyp_50672]
    refine ⟨B, h_lin_indep_hyp_110, h_step_hyp_20000.trans h_mem_hyp_2074, fun i x hx hxS y hy => ?_⟩
    rw [h_step_hyp_20000] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [h_step_hyp_47296, hy, sub_zero]
      exact h_step_hyp_36904 x hx hxS
    | succ j =>
      rw [h_step_hyp_1006]
      have h_mem_hyp_2832 : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have h_mem_hyp_1764 : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), matrixLinearDef_1288 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := matrixLinearDef_1288 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, norm_ne_zero_lem_86 abs_sum_le_lem_246]; exact zero_mem _
        | succ k => rw [hBs, h_step_hyp_50672]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, matrixLinearDef_1288 v z ∈ span ℝ (c' '' Set.Iio j) →
          z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (matrixLinearDef_1288 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, h_step_hyp_50672]⟩
        obtain ⟨s, hs, log_height_finrank_log_le_lem_8⟩ := hT hz
        have hz' : z = s - (s - matrixLinearDef_1288 v s) + (z - matrixLinearDef_1288 v z) := by rw [log_height_finrank_log_le_lem_8]; abel
        rw [hz']
        exact add_mem (sub_mem hs (h_mem_hyp_2832 (norm_ne_zero_lem_90 v s))) (h_mem_hyp_2832 (norm_ne_zero_lem_90 v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖matrixLinearDef_1288 v x - matrixLinearDef_1288 v y‖ :=
            h_step_hyp_60000 j _ (h_mem_hyp_882 x hx) (fun h => hxS (hpre x h)) _ (h_mem_hyp_1764 y hy)
        _ = ‖matrixLinearDef_1288 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := norm_eq_zero_lem_6 abs_sum_le_lem_246 _

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open MeasureTheory
open Submodule

theorem matrix_det_exists_of_lin_indep_lem (d : ℕ) (hd : 0 < d) (v : Fin d → Fin d → ℝ)
    (core_arithmetic_eq_lem_15176 : LinearIndependent ℝ v) :
    ∃ x ∈ span ℤ (Set.range v), x ≠ 0 ∧ ∀ i, |x i| ^ d ≤ |(Matrix.of v).det| := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  set b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank core_arithmetic_eq_lem_15176 (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank core_arithmetic_eq_lem_15176 _
  set D : ℝ := |(Matrix.of v).det| with hD
  set c : ℝ := D ^ (1 / (d : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have hcd : c ^ d = D := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  have : Countable (span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (Set.range b)))
  have convex_measure_eq_lem_2128 := ZSpan.isAddFundamentalDomain' b (volume : MeasureTheory.Measure (Fin d → ℝ))
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) ≤
      volume (Metric.closedBall (0 : Fin d → ℝ) c) := by
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_closedBall _ hc0, Module.finrank_fin_fun,
      Fintype.card_fin, hb, ← hD, mul_pow, hcd, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
  obtain ⟨x, hx0, hxs⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    convex_measure_eq_lem_2128 (fun y hy => by simpa using hy) (convex_closedBall _ _) (isCompact_closedBall _ _) hvol
  refine ⟨x, ?_, ?_, fun i => ?_⟩
  · rw [← hb]
    exact x.2
  · exact fun h => hx0 (Subtype.ext h)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hc0] at hxs
    rw [← hcd]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hxs i) d

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_eq_lem_464 {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidt ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne', mul_zero]

private lemma norm_eq_lem_18 {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidtNormed ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ := by
  rw [gramSchmidtNormed, real_inner_smul_left, norm_eq_lem_464]
  rcases eq_or_ne ‖gramSchmidt ℝ b i‖ 0 with h | h
  · simp [h]
  · simp only [RCLike.ofReal_real_eq_id, id]
    field_simp

theorem matrix_det_norm_eq_lem {d : ℕ} (b : Fin d → E) :
    |(Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).det| = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).IsLowerTriangular := by
    intro j i hji
    have hlt : j < i := hji
    simp only [Matrix.of_apply, gramSchmidtNormed, real_inner_smul_left,
      gramSchmidt_inv_triangular ℝ b hlt, mul_zero]
  rw [Matrix.det_of_isLowerTriangular _ polynomial_rings_le_of_mvpoly_poly_lem_152]
  simp only [Matrix.of_apply, norm_eq_lem_18]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)

end Arithmetic2.AllDegreesForm
