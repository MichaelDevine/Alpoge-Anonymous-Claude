import Proofs.Matrix.MatrixDetComplexEq12
import Proofs.Convex.ConvexMatrixLinearMapEq2

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem eq_of_complex_lem_1097 (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    complexDef_338 M (ξ + t • v) = complexDef_338 M ξ + t • complexDef_338 M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change aux_decl_145 M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [eq_of_complex_lem_1064]
    ext i j
    simp only [complexDef_338, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [complexDef_338, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem of_complex_lem_392 (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (complexDef_338 M ξ).1.IsSymm := by
  exact (of_complex_lem_542 _).add (isSymm_diagonal _)

private noncomputable def linearMapComplexDef_37 (g M : ℕ) : (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] matrixComplexDef_67 g where
  toFun := complexDef_338 M
  map_add' ξ v := by simpa using eq_of_complex_lem_1097 ξ v 1
  map_smul' t v := by
    have h0 : complexDef_338 M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [complexDef_338, aux_decl_145]
    simpa [h0] using eq_of_complex_lem_1097 (M := M) 0 v t

private theorem aux_iff_lem_1703 :
    aux_sym_4990 (complexDef_338 M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < matrixComplexDef_105 (complexDef_338 M ξ).1 x := by
  refine ⟨fun h x hx => by simpa [matrixComplexDef_105] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨of_complex_lem_392 ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [matrixComplexDef_105] using h x hx
  exact isHermitian_iff_isSymm.2 ((of_complex_lem_392 ξ).map _)

private theorem sum_eq_of_complex_lem_55 (t : ℂ) (x : Fin g → ℝ) :
    matrixComplexDef_105 (complexDef_338 M fun j => ξ j + t).1 x = matrixComplexDef_105 (complexDef_338 M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (complexDef_338 M fun j => ξ j + t).1.map Complex.im = (complexDef_338 M ξ).1.map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [complexDef_338, aux_decl_145, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [matrixComplexDef_105, matrixComplexDef_105, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem sum_eq_of_complex_lem_50 (t : ℂ) (x : Fin g → ℝ) :
    sumDef_36 (complexDef_338 M fun j => ξ j + t) x = sumDef_36 (complexDef_338 M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [sumDef_36, sumDef_36, sum_eq_of_complex_lem_55]
  simp only [complexDef_338, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem aux_eq_zero_lem_117 (hM : M ≠ 0) (h : complexDef_338 M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 := fun i => by simpa [complexDef_338, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : aux_decl_145 M (ξ ∘ .inl) = 0 := by simpa [complexDef_338, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (aux_eq_zero_lem_1204 hM h1) j
  · exact h2 i

theorem aux_eq_lem_8370 (hM : M ≠ 0) {P : matrixComplexDef_67 g} (h : P.1.IsSymm) : ∃ ξ, complexDef_338 M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := eq_of_matrix_complex_lem_190 hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [complexDef_338, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη, sub_add_cancel]

theorem complex_lem_139 : IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => matrixComplexDef_105 (complexDef_338 M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => (complexDef_338 M z.1).1 :=
      ((linearMapComplexDef_37 g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < matrixComplexDef_105 (complexDef_338 M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (aux_iff_lem_1703.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine aux_iff_lem_1703.2 fun x hx => ?_
  have aux_sym_6612 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [matrixComplexDef_105, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left aux_sym_6612).1 ((mul_pos_iff_of_pos_left aux_sym_6612).1 h3)

theorem complex_lem_44 : IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | aux_sym_4990 (complexDef_338 M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => aux_iff_lem_1703.2 fun x hx => ?_
  have e : (complexDef_338 M (a • ξ + b • η)).1.map Complex.im =
      a • (complexDef_338 M ξ).1.map Complex.im + b • (complexDef_338 M η).1.map Complex.im := by
    have e1 : complexDef_338 M (a • ξ + b • η) = (a : ℂ) • complexDef_338 M ξ + (b : ℂ) • complexDef_338 M η := by
      have := (linearMapComplexDef_37 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [matrixComplexDef_105, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (aux_iff_lem_1703.1 hξ x hx) (aux_iff_lem_1703.1 hη x hx) ha hb hab

theorem compact_mem_lem (hM : M ≠ 0) {K : Set (matrixComplexDef_67 g)} (hK : IsCompact K) :
    IsCompact {ξ | complexDef_338 M ξ ∈ K} := by
  exact ((linearMapComplexDef_37 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => aux_eq_zero_lem_117 hM h)).isCompact_preimage hK

theorem of_complex_lem_820 (h : aux_sym_4990 (complexDef_338 M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    aux_sym_4990 (complexDef_338 M fun j => ξ j + t).1 := by
  refine aux_iff_lem_1703.2 fun x hx => ?_
  rw [sum_eq_of_complex_lem_55]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (aux_iff_lem_1703.1 h x hx) (by positivity)

theorem AuxNs4463.aux_sym_178 {R : ℕ} (hR : R ≠ 0) (h : AuxNs4463 M R (complexDef_338 M ξ)) : aux_sym_4990 (complexDef_338 M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine aux_iff_lem_1703.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.fld_801 x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem AuxNs4463.aux_decl_394 {R : ℕ} (hR : R ≠ 0) {P : matrixComplexDef_67 g} (h : AuxNs4463 M R P) : AuxNs4463 M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.fld_801 x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem AuxNs4463.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B) (h : AuxNs4463 M R (complexDef_338 M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : AuxNs4463 M (2 * R) (complexDef_338 M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h_step_6520 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have aux_sym_10106 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ matrixComplexDef_105 (complexDef_338 M ξ).1 x := h.fld_801 x
    change _ ≤ matrixComplexDef_105 _ x
    rw [sum_eq_of_complex_lem_55]
    rw [one_div_mul_eq_div, h_step_6520] at h7
    rw [add_zero] at aux_sym_10106
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have h_step_21241 : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have aux_sym_10106 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h_step_256 : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, h_step_6520] at h7
    rw [add_div] at aux_sym_10106
    rw [e, sum_eq_of_complex_lem_50]
    push_cast
    linarith

end AuxNs4304
