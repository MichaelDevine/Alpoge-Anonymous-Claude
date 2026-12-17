import Proofs.NumberField.NumberFieldTraceFinrankEq3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs3314
open NumberField Module aux_sym_5167.aux_sym_10058

variable {F : Type} [Field F] [NumberField F]

theorem number_field_sum_eq_zero_of_ring_hom_lem {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * auxDef_10582 (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (auxDef_10582 s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (auxDef_10582 s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have aux_sym_6589 : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have aux_sym_5952 : ((auxDef_10582 s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (auxDef_10582 s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (auxDef_10582 s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have h_step_9908 : auxDef_10582 (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((auxDef_10582 s ∅ J : 𝓞 F) : F) := by
      simp [aux_sym_8099, map_prod]
    simp only [RingHom.coe_coe] at h_step_9908 ⊢
    rw [h_step_9908, aux_sym_5952, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have aux_sym_10642 := Matrix.eq_zero_of_vecMul_eq_zero hE aux_sym_6589
  have h_step_41242 : v i = 0 := congrFun aux_sym_10642 i
  have : ((∑ J, ((ω.repr (auxDef_10582 s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← h_step_41242]; push_cast; rfl
  exact_mod_cast this

theorem number_field_linear_map_eq_lem (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem linear_map_eq_lem_27 (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := number_field_linear_map_eq_lem (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have h_step_4577 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, h_step_4577]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

theorem of_trace_finrank_lem {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (aux_sym_7598 : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((aux_sym_42 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (h_step_9275 C AuxNs643 Λ : ℝ) (h_step_1064 : 0 < h_step_9275) (hC : 0 ≤ C)
    (h_step_30116 : ∀ J, house ((auxDef_10582 s ∅ J : 𝓞 F) : F) ≤ AuxNs643)
    (h_step_20283 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ h_step_9275 →
      (∀ J, |(ξ J : ℝ) - Y ((auxDef_10582 s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, traceDef_2 (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (h_step_41736 : h_step_9275 * (1 + C * AuxNs643) < 1) (hKC : matrixSumDef_5)
    (h_step_25591 : ((2 : ℝ) ^ r) ^ 2 / h_step_9275 ≤ Real.exp Λ) (h_step_5508 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    NumberFieldRingHomComplexStruct s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have h_step_24246 : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (aux_sym_42 s c) i = ∑ J, c J * ω.repr (auxDef_10582 s ∅ J) i := by
    intro c i
    simp only [aux_sym_42, aux_sym_8099, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have aux_sym_6647 : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (auxDef_10582 s ∅ J) i = 0) →
      aux_sym_42 s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [h_step_24246, h i, Finsupp.coe_zero, Pi.zero_apply]
  have h_step_52521 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((aux_sym_42 s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (auxDef_10582 s ∅ J : 𝓞 F)) := by
    intro h c
    rw [sum_eq_of_finset_lem_137, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, trace_eq_lem_15]
  let aux_sym_2971 : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (auxDef_10582 s ∅ (aux_sym_2971.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → aux_sym_42 s (k ∘ aux_sym_2971) = 0 := by
    intro k hk
    refine aux_sym_6647 _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp aux_sym_2971]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M h_step_9275 h_step_1064 (by
    intro ξ y h_step_44324 k hk
    obtain ⟨Y, hY⟩ := number_field_linear_map_eq_lem (fun i => y (eι i))
    have h_step_1869 : ∀ J, Y ((auxDef_10582 s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (aux_sym_2971 J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, h_step_2935, h_step_37103⟩ := h_step_20283 Y (ξ ∘ aux_sym_2971) h_step_9275 h_step_1064.le le_rfl (fun J => by
      rw [h_step_1869]; exact h_step_44324 (aux_sym_2971 J))
    choose m hm using fun J => h_step_2935 (auxDef_10582 s ∅ J)
    have heq : ∀ J, ξ (aux_sym_2971 J) = m J := by
      intro J
      have h1 := h_step_37103 ((auxDef_10582 s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (aux_sym_2971 J) : ℝ) - Y ((auxDef_10582 s ∅ J : 𝓞 F) : F)| ≤ h_step_9275 := by
        rw [h_step_1869]; exact h_step_44324 (aux_sym_2971 J)
      have h3 : ((Algebra.trace ℚ F (h * ((auxDef_10582 s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : h_step_9275 * C * house ((auxDef_10582 s ∅ J : 𝓞 F) : F) ≤ h_step_9275 * C * AuxNs643 :=
        mul_le_mul_of_nonneg_left (h_step_30116 J) (by positivity)
      have h5 : |((ξ (aux_sym_2971 J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (aux_sym_2971 J) : ℝ) - m J|
            = |((ξ (aux_sym_2971 J) : ℝ) - Y ((auxDef_10582 s ∅ J : 𝓞 F) : F)) +
                (Y ((auxDef_10582 s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have aux_sym_10106 : |ξ (aux_sym_2971 J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 aux_sym_10106)
    have aux_sym_6589 := hmul k hk
    have ht := h_step_52521 h (k ∘ aux_sym_2971)
    rw [aux_sym_6589] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ aux_sym_2971) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h_step_21241 : ∑ J, m J * (k ∘ aux_sym_2971) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp aux_sym_2971, ← h_step_21241]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have h_step_42453 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * auxDef_10582 (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, aux_sym_42 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, aux_sym_6142, aux_sym_5302⟩ := hK (x ∘ aux_sym_2971.symm) (fun i => by
      have h1 := number_field_sum_eq_zero_of_ring_hom_lem s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp aux_sym_2971]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ aux_sym_2971, hmul k aux_sym_6142, fun J => ?_⟩
    have h1 := aux_sym_5302 (aux_sym_2971 J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ h_step_25591)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, aux_sym_42 s (c + c') = aux_sym_42 s c + aux_sym_42 s c' := by
    intro c c'
    simp [aux_sym_42, add_mul, Finset.sum_add_distrib]
  have h_step_1037 : ∀ x : 𝓞 F, ∃ c, aux_sym_42 s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => aux_sym_42 s c
        map_zero' := by simp [aux_sym_42]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, h_step_31497, h_step_6022⟩ := linear_map_eq_lem_27 V.range x₀ hx₀
    have hmono : ∀ J, auxDef_10582 s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, aux_sym_42, Pi.single_apply]⟩
    choose ξ hξ using fun J => h_step_31497 _ (hmono J)
    obtain ⟨h, h_step_2935, h_step_37103⟩ := h_step_20283 Y ξ 0 le_rfl h_step_1064.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := h_step_2935 x₀
    refine h_step_6022 ⟨m, ?_⟩
    have h1 := h_step_37103 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, h_step_42453⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have h_step_4334 : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have h_step_39703 : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases aux_sym_5952 : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := aux_sym_5952
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro aux_sym_2506 _ aux_sym_8036; simp [Finset.map_inj, aux_sym_8036]
        · simp
      rw [this]; exact hc i J'
    · push_neg at aux_sym_5952
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [aux_sym_5952 J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := h_step_1037 x
  have h_step_9908 : ∀ (φ : F →+* ℂ) J, auxDef_10582 (fun i => φ (s i)) ∅ J = φ ((auxDef_10582 s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [aux_sym_8099, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * auxDef_10582 (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [h_step_9908]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((auxDef_10582 s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, sum_eq_of_finset_lem_137, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((auxDef_10582 s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((aux_sym_42 sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, h_step_4334 i (fun J => φ ((auxDef_10582 s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [sum_eq_of_finset_lem_137, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [eq_of_finset_lem_37 s sc e aux_sym_7598]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((auxDef_10582 s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((aux_sym_42 sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [trace_sum_eq_of_finrank_lem hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, h_step_18112, hc₁⟩ := h_step_42453 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, h_step_18112, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have aux_sym_6026 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (trace_le_lem_7 _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right aux_sym_6026 (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (h_step_39703 i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right h_step_5508 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem eq_of_finset_lem_93 {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((auxDef_10582 s ∅ (A ∪ B) : 𝓞 F) : F) = ((auxDef_10582 s ∅ A : 𝓞 F) : F) * ((auxDef_10582 s ∅ B : 𝓞 F) : F) := by
  simp [aux_sym_8099, Finset.prod_union hAB]

theorem sum_le_of_finset_lem_45 {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((aux_sym_42 t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((auxDef_10582 t ∅ J : 𝓞 F) : F) := by
  rw [sum_eq_of_finset_lem_137]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem trace_finrank_le_of_finset_lem {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (h_step_28482 : ∀ j, s (e₁ j) = sc j)
    (aux_sym_6746 : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (h_step_28975 : ∀ j, s (e₃ j) = aux_sym_6746 j)
    (aux_sym_1530 : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (h_step_7006 : ∀ j, s (e₄ j) = aux_sym_1530 j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((aux_sym_42 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (h_step_29025 : ∀ i, house ((aux_sym_42 sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : traceDef_2 (fun i => aux_sym_42 sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (auxDef_10582 s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (h_step_37184 : auxDef_6774 (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (aux_sym_5171 aux_sym_6091 aux_sym_7419 : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - aux_sym_42 aux_sym_6746 cf ∧ ∀ J, |(cf J : ℝ)| ≤ aux_sym_5171)
    (hHT : ∀ J, house ((auxDef_10582 aux_sym_6746 ∅ J : 𝓞 F) : F) ≤ aux_sym_6091)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, aux_sym_42 aux_sym_1530 (ci i) * aux_sym_42 sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ aux_sym_7419 ∧
      ∀ i J, |(ci i J : ℝ)| ≤ aux_sym_7419 * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * aux_sym_5171 * η + finrank ℚ F * 2 ^ a₄ *
        (aux_sym_7419 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * aux_sym_5171 * aux_sym_6091))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * aux_sym_7419 := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have h_step_37778 : 0 ≤ aux_sym_7419 := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ aux_sym_5171 := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have h_step_21255 : 0 ≤ aux_sym_6091 := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • aux_sym_42 sc (c i)
  have h_step_48605 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i,
      ((⌊q i⌋ : ℤ) : ℚ) • ((aux_sym_42 sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have h_step_50451 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((aux_sym_42 sc (c i) : 𝓞 F) : F) := by
    rw [h_step_48605]
    conv_lhs => enter [1]; rw [trace_sum_eq_of_finrank_lem hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have h_step_46164 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [h_step_50451]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((aux_sym_42 sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (aux_le_lem_9359 _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((aux_sym_42 sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (h_step_29025 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have h_step_35945 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((aux_sym_42 sc (c i) : 𝓞 F) : F) := by
      rw [h_step_48605]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, trace_eq_lem_15, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, h_step_22862, hci⟩ := hinf z
  obtain ⟨δ, hδ, h_step_44936⟩ := h_step_37184
  have h_step_41484 : house ((aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F) ≤ 2 ^ a₃ * aux_sym_5171 * aux_sym_6091 := by
    refine (sum_le_of_finset_lem_45 aux_sym_6746 cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((auxDef_10582 aux_sym_6746 ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), aux_sym_5171 * aux_sym_6091 :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * aux_sym_5171 * aux_sym_6091 := by simp [Finset.card_univ]; ring
  have h_step_48051 : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * aux_sym_5171 * aux_sym_6091 := by
    rw [← hz]
    have e1 : ((x' - aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F) =
        (x' : F) + ((-1 : ℤ) : F) * ((aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add h_step_46164 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using h_step_41484
  set h_step_50252 := aux_sym_7419 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * aux_sym_5171 * aux_sym_6091)) with h_step_11601
  have h_step_40871 : ∀ i J, |(ci i J : ℝ)| ≤ h_step_50252 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) h_step_37778)
  have h_step_14184 : 0 ≤ h_step_50252 := (abs_nonneg _).trans (h_step_40871 ⟨0, Module.finrank_pos⟩ ∅)
  have h_step_2136 : x' = aux_sym_42 aux_sym_6746 cf + (∑ i, aux_sym_42 aux_sym_1530 (ci i) * aux_sym_42 sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have aux_sym_9572 : ((aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((auxDef_10582 s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [sum_eq_of_finset_lem_137]
    simp_rw [eq_of_finset_lem_37 s aux_sym_6746 e₃ h_step_28975]
  have aux_sym_10464 : ((∑ i, aux_sym_42 aux_sym_1530 (ci i) * aux_sym_42 sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) *
            ((auxDef_10582 s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_of_finset_lem_137, sum_eq_of_finset_lem_137, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [eq_of_finset_lem_93 s hd, eq_of_finset_lem_37 s aux_sym_1530 e₄ h_step_7006, eq_of_finset_lem_37 s sc e₁ h_step_28482]
    ring
  obtain ⟨aux_sym_9946, aux_sym_1236⟩ := hδ z₁
  simp only [id] at aux_sym_1236
  have aux_sym_10280 := trace_sum_le_of_finset_lem s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := trace_sum_le_of_finset_lem s h ξ η hξ (fun k :
      Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← aux_sym_9572] at aux_sym_10280
  rw [← aux_sym_10464] at E2
  have aux_sym_2639 : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤
      finrank ℚ F * ε * aux_sym_7419 := by
    refine (trace_le_lem_7 _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul h_step_44936 h_step_22862 (house_nonneg _) ((house_nonneg _).trans h_step_44936)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * aux_sym_5171 := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), aux_sym_5171 := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * aux_sym_5171 := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * h_step_50252 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), h_step_50252 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (h_step_40871 _ _) (hc _ _) (abs_nonneg _) h_step_14184
      _ = _ := by simp [Finset.card_univ]; ring
  have h_step_2570 : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, aux_sym_42 aux_sym_1530 (ci i) * aux_sym_42 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [h_step_2136]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + aux_sym_9946, ?_⟩
  rw [h_step_35945, h_step_2570, aux_sym_1236]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, aux_sym_42 aux_sym_1530 (ci i) * aux_sym_42 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((aux_sym_9946 : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + aux_sym_9946 : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((aux_sym_42 aux_sym_6746 cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, aux_sym_42 aux_sym_1530 (ci i) * aux_sym_42 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs3314
