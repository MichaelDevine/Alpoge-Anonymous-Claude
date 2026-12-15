import Proofs.MatrixLinear.TorusFourierNs16ProdMem286Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.TorusFourierNs16
open NumberField Module Arithmetic2.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

theorem sum_eq_zero_lem_250 {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * absProdMatrixDef (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (absProdMatrixDef s ∅ J) i : ℝ) * x J = 0 := by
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
    fun k => ∑ J, ((ω.repr (absProdMatrixDef s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have core_arithmetic_eq_lem_15176 : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have matrix_eq_zero_lem_168 : ((absProdMatrixDef s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (absProdMatrixDef s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (absProdMatrixDef s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have h_step_hyp_11270 : absProdMatrixDef (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
      simp [prod_mem_lem_286, map_prod]
    simp only [RingHom.coe_coe] at h_step_hyp_11270 ⊢
    rw [h_step_hyp_11270, matrix_eq_zero_lem_168, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have abs_sum_le_lem_246 := Matrix.eq_zero_of_vecMul_eq_zero hE core_arithmetic_eq_lem_15176
  have h_eq_hyp_7176 : v i = 0 := congrFun abs_sum_le_lem_246 i
  have : ((∑ J, ((ω.repr (absProdMatrixDef s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← h_eq_hyp_7176]; push_cast; rfl
  exact_mod_cast this

theorem sum_eq_lem_714 (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem torus_fourier_eq_lem_12 (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := sum_eq_lem_714 (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have h_step_hyp_5208 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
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
    rw [key, h_step_hyp_5208]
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

theorem torus_fourier_prop_of_finrank_abs_lem_2 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (artin_galois_eq_lem_7136 : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value_2 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (h_step_hyp_10558 C MatrixLinearNs206 Λ : ℝ) (h_step_hyp_1248 : 0 < h_step_hyp_10558) (hC : 0 ≤ C)
    (h_exp_hyp_84 : ∀ J, house ((absProdMatrixDef s ∅ J : 𝓞 F) : F) ≤ MatrixLinearNs206)
    (h_norm_lt_hyp_26 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ h_step_hyp_10558 →
      (∀ J, |(ξ J : ℝ) - Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (h_step_hyp_47216 : h_step_hyp_10558 * (1 + C * MatrixLinearNs206) < 1) (hKC : IsMatrixAbsSumExistsPred)
    (h_le_hyp_7142 : ((2 : ℝ) ^ r) ^ 2 / h_step_hyp_10558 ≤ Real.exp Λ) (h_step_hyp_6306 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    ExpAbsStruct14 s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have h_step_hyp_27416 : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (value_2 s c) i = ∑ J, c J * ω.repr (absProdMatrixDef s ∅ J) i := by
    intro c i
    simp only [value_2, prod_mem_lem_286, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have witt_subspace_eq_zero_lem_174 : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (absProdMatrixDef s ∅ J) i = 0) →
      value_2 s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [h_step_hyp_27416, h i, Finsupp.coe_zero, Pi.zero_apply]
  have h_step_hyp_59360 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((value_2 s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (absProdMatrixDef s ∅ J : 𝓞 F)) := by
    intro h c
    rw [sum_eq_lem_2084, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, matrix_linear_eq_lem_2510]
  let coreArithmeticDef_782 : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (absProdMatrixDef s ∅ (coreArithmeticDef_782.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → value_2 s (k ∘ coreArithmeticDef_782) = 0 := by
    intro k hk
    refine witt_subspace_eq_zero_lem_174 _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp coreArithmeticDef_782]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M h_step_hyp_10558 h_step_hyp_1248 (by
    intro ξ y h_step_hyp_50086 k hk
    obtain ⟨Y, hY⟩ := sum_eq_lem_714 (fun i => y (eι i))
    have h_step_hyp_2166 : ∀ J, Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (coreArithmeticDef_782 J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, h_le_hyp_804, h_le_hyp_10410⟩ := h_norm_lt_hyp_26 Y (ξ ∘ coreArithmeticDef_782) h_step_hyp_10558 h_step_hyp_1248.le le_rfl (fun J => by
      rw [h_step_hyp_2166]; exact h_step_hyp_50086 (coreArithmeticDef_782 J))
    choose m hm using fun J => h_le_hyp_804 (absProdMatrixDef s ∅ J)
    have heq : ∀ J, ξ (coreArithmeticDef_782 J) = m J := by
      intro J
      have h1 := h_le_hyp_10410 ((absProdMatrixDef s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (coreArithmeticDef_782 J) : ℝ) - Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F)| ≤ h_step_hyp_10558 := by
        rw [h_step_hyp_2166]; exact h_step_hyp_50086 (coreArithmeticDef_782 J)
      have h3 : ((Algebra.trace ℚ F (h * ((absProdMatrixDef s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : h_step_hyp_10558 * C * house ((absProdMatrixDef s ∅ J : 𝓞 F) : F) ≤ h_step_hyp_10558 * C * MatrixLinearNs206 :=
        mul_le_mul_of_nonneg_left (h_exp_hyp_84 J) (by positivity)
      have h5 : |((ξ (coreArithmeticDef_782 J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (coreArithmeticDef_782 J) : ℝ) - m J|
            = |((ξ (coreArithmeticDef_782 J) : ℝ) - Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F)) +
                (Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have core_arithmetic_eq_lem_23628 : |ξ (coreArithmeticDef_782 J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 core_arithmetic_eq_lem_23628)
    have core_arithmetic_eq_lem_15176 := hmul k hk
    have ht := h_step_hyp_59360 h (k ∘ coreArithmeticDef_782)
    rw [core_arithmetic_eq_lem_15176] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ coreArithmeticDef_782) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h_dvd_hyp_98 : ∑ J, m J * (k ∘ coreArithmeticDef_782) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp coreArithmeticDef_782, ← h_dvd_hyp_98]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have h_step_hyp_47996 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * absProdMatrixDef (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, value_2 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, core_arithmetic_exists_lem_758, abs_exists_lem_270⟩ := hK (x ∘ coreArithmeticDef_782.symm) (fun i => by
      have h1 := sum_eq_zero_lem_250 s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp coreArithmeticDef_782]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ coreArithmeticDef_782, hmul k core_arithmetic_exists_lem_758, fun J => ?_⟩
    have h1 := abs_exists_lem_270 (coreArithmeticDef_782 J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ h_le_hyp_7142)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, value_2 s (c + c') = value_2 s c + value_2 s c' := by
    intro c c'
    simp [value_2, add_mul, Finset.sum_add_distrib]
  have h_eq_hyp_158 : ∀ x : 𝓞 F, ∃ c, value_2 s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => value_2 s c
        map_zero' := by simp [value_2]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, h_step_hyp_35706, h_step_hyp_6890⟩ := torus_fourier_eq_lem_12 V.range x₀ hx₀
    have hmono : ∀ J, absProdMatrixDef s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, value_2, Pi.single_apply]⟩
    choose ξ hξ using fun J => h_step_hyp_35706 _ (hmono J)
    obtain ⟨h, h_le_hyp_804, h_le_hyp_10410⟩ := h_norm_lt_hyp_26 Y ξ 0 le_rfl h_step_hyp_1248.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := h_le_hyp_804 x₀
    refine h_step_hyp_6890 ⟨m, ?_⟩
    have h1 := h_le_hyp_10410 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, h_step_hyp_47996⟩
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
  have h_sum_hyp_22 : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have h_abs_le_hyp_186 : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases matrix_eq_zero_lem_168 : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := matrix_eq_zero_lem_168
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro val_fld_1388 _ coeff_ne_zero_of_val_lem; simp [Finset.map_inj, coeff_ne_zero_of_val_lem]
        · simp
      rw [this]; exact hc i J'
    · push_neg at matrix_eq_zero_lem_168
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [matrix_eq_zero_lem_168 J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := h_eq_hyp_158 x
  have h_step_hyp_11270 : ∀ (φ : F →+* ℂ) J, absProdMatrixDef (fun i => φ (s i)) ∅ J = φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [prod_mem_lem_286, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * absProdMatrixDef (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [h_step_hyp_11270]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, sum_eq_lem_2084, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((value_2 sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, h_sum_hyp_22 i (fun J => φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [sum_eq_lem_2084, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [matrix_linear_eq_lem_1072 s sc e artin_galois_eq_lem_7136]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((value_2 sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [sum_eq_of_finrank_lem_6 hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, h_ne_zero_hyp_634, hc₁⟩ := h_step_hyp_47996 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, h_ne_zero_hyp_634, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have matrix_linear_eq_lem_7622 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (norm_prop_of_abs_sum_lem _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_7622 (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (h_abs_le_hyp_186 i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right h_step_hyp_6306 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem torus_fourier_eq_of_disjoint_lem {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((absProdMatrixDef s ∅ (A ∪ B) : 𝓞 F) : F) = ((absProdMatrixDef s ∅ A : 𝓞 F) : F) * ((absProdMatrixDef s ∅ B : 𝓞 F) : F) := by
  simp [prod_mem_lem_286, Finset.prod_union hAB]

theorem abs_sum_le_lem_84 {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((value_2 t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((absProdMatrixDef t ∅ J : 𝓞 F) : F) := by
  rw [sum_eq_lem_2084]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem torus_fourier_prop_of_finrank_abs_lem {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (h_step_hyp_32310 : ∀ j, s (e₁ j) = sc j)
    (matrix_linear_eq_zero_of_norm_lem_2 : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (h_step_hyp_32874 : ∀ j, s (e₃ j) = matrix_linear_eq_zero_of_norm_lem_2 j)
    (convexMeasureDef_126 : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (h_step_hyp_7976 : ∀ j, s (e₄ j) = convexMeasureDef_126 j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value_2 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (h_tendsto_hyp_68 : ∀ i, house ((value_2 sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : IsWittSubspaceExistsPred106 (fun i => value_2 sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (absProdMatrixDef s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (h_mem_hyp_2864 : IsFinrankExistsPred82 (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (ArtinGaloisNs1484 ComplexAnalyticNs108 MatrixLinearNs1892 : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - value_2 matrix_linear_eq_zero_of_norm_lem_2 cf ∧ ∀ J, |(cf J : ℝ)| ≤ ArtinGaloisNs1484)
    (hHT : ∀ J, house ((absProdMatrixDef matrix_linear_eq_zero_of_norm_lem_2 ∅ J : 𝓞 F) : F) ≤ ComplexAnalyticNs108)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, value_2 convexMeasureDef_126 (ci i) * value_2 sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ MatrixLinearNs1892 ∧
      ∀ i J, |(ci i J : ℝ)| ≤ MatrixLinearNs1892 * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * ArtinGaloisNs1484 * η + finrank ℚ F * 2 ^ a₄ *
        (MatrixLinearNs1892 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * ArtinGaloisNs1484 * ComplexAnalyticNs108))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * MatrixLinearNs1892 := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have h_step_hyp_42790 : 0 ≤ MatrixLinearNs1892 := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ ArtinGaloisNs1484 := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have h_le_hyp_5918 : 0 ≤ ComplexAnalyticNs108 := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • value_2 sc (c i)
  have h_sum_eq_hyp_44 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i,
      ((⌊q i⌋ : ℤ) : ℚ) • ((value_2 sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have h_sum_eq_hyp_46 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((value_2 sc (c i) : 𝓞 F) : F) := by
    rw [h_sum_eq_hyp_44]
    conv_lhs => enter [1]; rw [sum_eq_of_finrank_lem_6 hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have h_log_height_hyp_70 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [h_sum_eq_hyp_46]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((value_2 sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (finrank_abs_ne_lem _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((value_2 sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (h_tendsto_hyp_68 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have h_eq_hyp_6246 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((value_2 sc (c i) : 𝓞 F) : F) := by
      rw [h_sum_eq_hyp_44]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, matrix_linear_eq_lem_2510, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, h_step_hyp_25866, hci⟩ := hinf z
  obtain ⟨δ, hδ, h_le_hyp_12518⟩ := h_mem_hyp_2864
  have h_step_hyp_46954 : house ((value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F) ≤ 2 ^ a₃ * ArtinGaloisNs1484 * ComplexAnalyticNs108 := by
    refine (abs_sum_le_lem_84 matrix_linear_eq_zero_of_norm_lem_2 cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((absProdMatrixDef matrix_linear_eq_zero_of_norm_lem_2 ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), ArtinGaloisNs1484 * ComplexAnalyticNs108 :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * ArtinGaloisNs1484 * ComplexAnalyticNs108 := by simp [Finset.card_univ]; ring
  have h_eventually_hyp_194 : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * ArtinGaloisNs1484 * ComplexAnalyticNs108 := by
    rw [← hz]
    have e1 : ((x' - value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F) =
        (x' : F) + ((-1 : ℤ) : F) * ((value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add h_log_height_hyp_70 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using h_step_hyp_46954
  set h_finrank_eq_hyp_32 := MatrixLinearNs1892 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * ArtinGaloisNs1484 * ComplexAnalyticNs108)) with h_step_hyp_13152
  have h_abs_hyp_122 : ∀ i J, |(ci i J : ℝ)| ≤ h_finrank_eq_hyp_32 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_42790)
  have h_le_hyp_3884 : 0 ≤ h_finrank_eq_hyp_32 := (abs_nonneg _).trans (h_abs_hyp_122 ⟨0, Module.finrank_pos⟩ ∅)
  have h_step_hyp_2490 : x' = value_2 matrix_linear_eq_zero_of_norm_lem_2 cf + (∑ i, value_2 convexMeasureDef_126 (ci i) * value_2 sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have val_fld_5822 : ((value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((absProdMatrixDef s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [sum_eq_lem_2084]
    simp_rw [matrix_linear_eq_lem_1072 s matrix_linear_eq_zero_of_norm_lem_2 e₃ h_step_hyp_32874]
  have val_fld_6406 : ((∑ i, value_2 convexMeasureDef_126 (ci i) * value_2 sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) *
            ((absProdMatrixDef s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_lem_2084, sum_eq_lem_2084, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [torus_fourier_eq_of_disjoint_lem s hd, matrix_linear_eq_lem_1072 s convexMeasureDef_126 e₄ h_step_hyp_7976, matrix_linear_eq_lem_1072 s sc e₁ h_step_hyp_32310]
    ring
  obtain ⟨abelian_heights_eq_lem_2914, prop_fld_212⟩ := hδ z₁
  simp only [id] at prop_fld_212
  have CoreArithmeticNs3744 := abs_sum_le_lem_114 s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := abs_sum_le_lem_114 s h ξ η hξ (fun k :
      Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← val_fld_5822] at CoreArithmeticNs3744
  rw [← val_fld_6406] at E2
  have PolynomialRingsNs606 : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤
      finrank ℚ F * ε * MatrixLinearNs1892 := by
    refine (norm_prop_of_abs_sum_lem _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul h_le_hyp_12518 h_step_hyp_25866 (house_nonneg _) ((house_nonneg _).trans h_le_hyp_12518)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * ArtinGaloisNs1484 := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), ArtinGaloisNs1484 := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * ArtinGaloisNs1484 := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * h_finrank_eq_hyp_32 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), h_finrank_eq_hyp_32 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (h_abs_hyp_122 _ _) (hc _ _) (abs_nonneg _) h_le_hyp_3884
      _ = _ := by simp [Finset.card_univ]; ring
  have h_step_hyp_2966 : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value_2 convexMeasureDef_126 (ci i) * value_2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [h_step_hyp_2490]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + abelian_heights_eq_lem_2914, ?_⟩
  rw [h_eq_hyp_6246, h_step_hyp_2966, prop_fld_212]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value_2 convexMeasureDef_126 (ci i) * value_2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((abelian_heights_eq_lem_2914 : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + abelian_heights_eq_lem_2914 : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((value_2 matrix_linear_eq_zero_of_norm_lem_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, value_2 convexMeasureDef_126 (ci i) * value_2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end Arithmetic2.AllDegreesForm.TorusFourierNs16
