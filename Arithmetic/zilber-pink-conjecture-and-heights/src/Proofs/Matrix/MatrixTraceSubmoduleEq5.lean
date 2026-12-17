import Proofs.Matrix.MatrixTraceSubmoduleEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_lem_245 {Q : AuxNs196 g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have aux_sym_5336 := mul_nonsing_inv c u
  have aux_sym_5555 := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * aux_sym_5336 - c⁻¹ * h2 * c⁻¹ - aux_sym_5555 * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * aux_sym_5555
  · linear_combination (norm := noncomm_ring) (-e) * aux_sym_5555 * (e * c⁻¹) - h1 * c⁻¹ - b * aux_sym_5336
  · linear_combination (norm := noncomm_ring) d * aux_sym_5336 - h2 * c⁻¹

theorem aux_le_lem_7593 {Q : AuxNs196 g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem eq_zero_of_trace_lem_3 {Q Y : AuxNs196 g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem trace_le_lem_4 (h1 : AuxNs382) (𝔫 : Lie g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    ∃ τ₁ ∈ aux_sym_179 𝔫 τ, ∀ τ' ∈ aux_sym_179 𝔫 τ, (aux_sym_9137 τ₁).trace ≤ (aux_sym_9137 τ').trace := by
  let K : Set (AuxNs196 g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - aux_sym_822 τ ∈ aux_sym_4713 𝔫 ∧ Q.trace ≤ (aux_sym_9137 τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(aux_sym_9137 τ).trace) (b := (aux_sym_9137 τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((aux_sym_4713 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - aux_sym_822 τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((aux_le_lem_7593 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ aux_sym_179 𝔫 τ, (aux_sym_9137 τ').trace ≤ (aux_sym_9137 τ).trace → aux_sym_9137 τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [aux_eq_lem_10300, ((h1 g).1 τ' h.1).1], by rw [aux_eq_lem_10300]; exact h.2, h'⟩
  obtain ⟨Q, hQ, aux_sym_2099⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := aux_lem_245 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show aux_sym_9137 τ₁ = Q by simp [aux_sym_9137, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => aux_sym_2099 (hm τ' h' h)) hQ.2.2.2.trans

theorem aux_sym_1002 (h1 : AuxNs382) (aux_sym_10106 : aux_sym_10416) (h7 : aux_sym_5162) (h_step_21241 : AuxNs1054) {𝔫 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔫 τ)
    (hm : ∀ τ' ∈ aux_sym_179 𝔫 τ, (aux_sym_9137 τ).trace ≤ (aux_sym_9137 τ').trace) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔫)
    (ha : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0) : 0 ≤ (J (Fin g) ℝ * (aux_sym_822 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, aux_sym_6438⟩ := aux_sym_10106 g τ h.1
  obtain ⟨-, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := aux_sym_8407 Y ha (aux_lem_26271 h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ aux_sym_8326 τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp aux_sym_6438 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have aux_sym_10146 := ge_of_tendsto (((by fun_prop : Continuous fun A : AuxNs196 g ℝ =>
    (J (Fin g) ℝ * (aux_sym_822 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr aux_sym_6612
    have d1 := hm _ ((h_step_21241 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((aux_sym_5404 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (aux_sym_6691 _ hr).1
    rw [show auxDef_3694 τ ((r : ℂ) • s) = r • Y by
      rw [← s2, auxDef_3694, auxDef_3694, aux_sym_6817, aux_sym_6817, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [aux_sym_9137, Function.comp_apply] at d1 ⊢
    generalize aux_sym_822 (auxDef_12087 τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = aux_sym_822 τ - r • (aux_sym_822 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) aux_sym_6612)
  rw [mul_add, trace_add] at aux_sym_10146
  linarith

theorem aux_decl_162 (h1 : AuxNs382) (h3 : aux_sym_6390) (h5 : aux_sym_3740) (aux_sym_10106 : aux_sym_10416) (h7 : aux_sym_5162) (h_step_21241 : AuxNs1054) (h_step_256 : aux_sym_10759) : AuxNs475 :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, aux_sym_1112⟩ := trace_le_lem_4 h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (h_step_256 g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at aux_sym_1112
  obtain ⟨aux_sym_7167, -, aux_sym_725, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have aux_sym_5336 : ∀ Z ∈ aux_sym_4713 𝔫, (toR (aux_sym_345 t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z aux_sym_5944 => by
    have := trace_eq_zero_lem_17 (Z := toR _) (fun A hA => by rw [← aux_eq_lem_4133, trace_eq_lem_32, H A hA, Rat.cast_zero]) aux_sym_5944
    rw [aux_eq_lem_7875, aux_eq_lem_5416, aux_sym_9508, aux_eq_lem_7760, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have aux_sym_5420 : ∀ B, aux_sym_822 τ₁ * (aux_sym_822 τ₁ * B - B * aux_sym_822 τ₁) + (aux_sym_822 τ₁ * B - B * aux_sym_822 τ₁) * aux_sym_822 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) aux_sym_7167 * B - B * aux_sym_7167
  have aux_sym_5555 : ∀ Y ∈ aux_sym_4713 𝔫, aux_sym_822 τ₁ * Y + Y * aux_sym_822 τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : aux_sym_822 τ₁ * (aux_sym_822 τ₁ * Y - Y * aux_sym_822 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) aux_sym_7167 * (Y + Y) - aux_sym_822 τ₁ * ha
    have c1 := aux_sym_1002 h1 aux_sym_10106 h7 h_step_21241 n1 aux_sym_1112 (aux_mem_lem_1057 n1 hY) (aux_sym_5420 Y)
    have c2 := aux_sym_1002 h1 aux_sym_10106 h7 h_step_21241 n1 aux_sym_1112 (neg_mem (aux_mem_lem_1057 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, aux_sym_5420, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have aux_sym_3657 := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (aux_mem_lem_1057 n1 (aux_lem_33201 ht)))
    fun Z aux_sym_5944 => by rw [trace_eq_lem_36, aux_sym_5336 _ (aux_mem_lem_1057 n1 aux_sym_5944), aux_sym_5555 _ (aux_mem_lem_1057 n1 aux_sym_5944) (aux_sym_5420 Z), mul_zero]
  replace hc := congrArg toR hc
  rw [aux_eq_lem_4133, aux_eq_lem_4133] at hc
  have hY := aux_mem_lem_1057 n1 (aux_lem_33201 hA)
  have ha := aux_sym_5420 (toR A)
  have aux_sym_9236 : toR (aux_sym_345 t) * (aux_sym_822 τ₁ * toR A - toR A * aux_sym_822 τ₁) -
      (aux_sym_822 τ₁ * toR A - toR A * aux_sym_822 τ₁) * toR (aux_sym_345 t) = 0 := by
    linear_combination (norm := noncomm_ring) aux_sym_3657 * toR A - toR A * aux_sym_3657 - aux_sym_822 τ₁ * hc + hc * aux_sym_822 τ₁
  rw [← sub_eq_zero]
  generalize aux_sym_822 τ₁ * toR A - toR A * aux_sym_822 τ₁ = Y at hY ha aux_sym_9236
  have aux_sym_4183 := aux_sym_5336 _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (aux_mem_lem_1057 n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := aux_lem_26271 n1.2.1 hY
  rw [← trace_eq_lem_36, aux_sym_9236, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (aux_sym_822 τ₁ * Y - Y * aux_sym_822 τ₁) -
      (aux_sym_822 τ₁ * Y - Y * aux_sym_822 τ₁) * Y) = 4 • (Yᵀ * aux_sym_9137 τ₁ * Y) by
    rw [aux_sym_9137]
    linear_combination (norm := noncomm_ring) 4 • (s * (aux_sym_822 τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at aux_sym_4183
  exact eq_zero_of_trace_lem_3 aux_sym_725 (by simpa [hX.ne'] using aux_sym_4183)

theorem aux_lem_19356 (h1 : AuxNs382) (h_step_14148 : aux_sym_6390) (h4 : aux_sym_1764) (h_step_50140 : aux_sym_10759) (h_step_8459 : AuxNs5361) : auxDef_8974 :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (h4 g).2.2.2.1 {aux_sym_345 t}
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨aux_sym_725, -, aux_sym_5151, -⟩ := (h1 g).1 τ₂ hw.1
  have k := aux_lem_21089 (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((aux_sym_7014 A).1 hA.2 _ rfl)) ((aux_eq_lem_7561 h4 𝔫 𝔷).ge
    ⟨hw.2, (aux_sym_619 _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((aux_sym_4350.add aux_sym_5151).isUnit.mul_left_cancel ?_)
  rw [aux_sym_9137, aux_sym_9137]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (aux_sym_7167 - aux_sym_725 - k)

theorem aux_sym_9739 (h1 : AuxNs382) (h4 : aux_sym_1764) (h_step_42554 : AuxNs5713) : AuxNs81 := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (h4 g).2.2.2.1 {aux_sym_345 t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (aux_sym_822 τ₁) (aux_sym_822 τ) ▸ add_mem (aux_sym_7129 hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((h_step_42554 g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have aux_sym_5336 := (hm.trans e.ge).trans (k 𝔷 ((aux_sym_619 _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have aux_sym_5555 := aux_lem_21089 (fun A hA => p.2 A hA ((aux_sym_7014 A).1 (aux_sym_5336 hA) _ rfl)) hY.1
  have aux_sym_3657 : aux_sym_822 τ₁ * Y + Y * aux_sym_822 τ₁ = 0 := hY.2
  have aux_sym_7167 := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) aux_sym_7167 * (Y + Y) - aux_sym_822 τ₁ * (aux_sym_5555 + aux_sym_3657)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end aux_sym_9078.aux_sym_7320.T
