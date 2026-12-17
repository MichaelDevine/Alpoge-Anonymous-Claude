import Proofs.MvPolynomial.MvpolyPolyMatrix
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem le_of_matrix_lem_201 {n : Type} [Fintype n] [DecidableEq n] (aux_sym_3415 aux_sym_6754 : Matrix n n ℝ) (h0 : aux_sym_3415.PosDef) (h1 : aux_sym_6754.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ aux_sym_3415 *ᵥ y ≤ κ * (y ⬝ᵥ aux_sym_6754 *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ aux_sym_6754⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ aux_sym_3415⁻¹ *ᵥ p) := by
  have e1 : aux_sym_6754 *ᵥ (aux_sym_6754⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : aux_sym_3415 *ᵥ (aux_sym_3415⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize aux_sym_6754⁻¹ *ᵥ p = y at e1 ⊢
  generalize aux_sym_3415⁻¹ *ᵥ p = z at e0 ⊢
  have hs : aux_sym_3415ᵀ = aux_sym_3415 := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ aux_sym_3415 *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have aux_sym_7858 := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have aux_sym_755 := h y
  rw [e1, dotProduct_comm y p] at aux_sym_755
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at aux_sym_7858
  have aux_sym_6595 : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left aux_sym_6595 hκ

theorem aux_lem_2437 (τ : aux_sym_3628 g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : aux_decl_70 τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold aux_decl_70 aux_sym_9137 aux_sym_822
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem aux_lem_19493 (v : complexDef_360 g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem aux_eq_lem_12741 (v : complexDef_360 g) (S : aux_sym_3628 g) (hS : S.IsSymm) : sym (v - aux_sym_1184 S) = sym v - S := by
  ext i j
  simp only [sym, aux_sym_1184, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem aux_eq_lem_4333 (aux_sym_725 : aux_sym_5475.aux_sym_8014) (γ : aux_sym_5458 g) (v : complexDef_360 g) (aux_sym_6589 : v ∈ aux_sym_7103 g) (x : aux_sym_6975 g → ℝ) :
    aux_decl_70 (sym (auxDef_2809 γ v)) (aux_sym_2041 ℝ γ *ᵥ x) = aux_decl_70 (sym v) x := by
  have e : aux_sym_822 (sym (auxDef_2809 γ v)) = auxDef_13176 ℝ γ (aux_sym_822 (sym v)) := ((aux_sym_725 g).2.2 γ).2 v aux_sym_6589
  have hm : ∀ a b : AuxNs196 g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ = 1 := by
    unfold aux_sym_2041
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have aux_sym_5952 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (aux_sym_2041 ℝ γ)ᵀ * J (Fin g) ℝ * aux_sym_2041 ℝ γ = J (Fin g) ℝ := by
    unfold aux_sym_2041
    rw [← aux_sym_5952, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold aux_decl_70 aux_sym_9137
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold auxDef_13176
  calc _ = -((aux_sym_2041 ℝ γ)ᵀ * J (Fin g) ℝ * aux_sym_2041 ℝ γ * aux_sym_822 (sym v) * (aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem norm_le_of_complex_dist_lem_9 (aux_sym_4153 : complexDerivDistDef_14) (a : aux_sym_10005 g) (ha : a.aux_decl_7) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    aux_decl_70 (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * aux_decl_70 (sym (a.β a.c)) (Sum.elim p 0) ∧
    aux_decl_70 (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * aux_decl_70 (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have aux_sym_6739 : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := aux_sym_4153 (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [aux_sym_6739]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [aux_sym_6739] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [aux_lem_2437 _ (aux_lem_19493 _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨le_of_matrix_lem_201 _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    le_of_matrix_lem_201 _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem matrix_eq_lem_185 (p q : Fin g → ℝ) (aux_sym_2439 : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => aux_sym_2439 (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem aux_sym_2090 : auxDef_4776 := by
  intro _ aux_sym_4350 aux_sym_725 aux_sym_4153 g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases aux_sym_2439 : q = 0
  · subst aux_sym_2439
    exact norm_le_of_complex_dist_lem_9 aux_sym_4153 a ha t ht p
  obtain ⟨S, hS, h_step_36126⟩ := matrix_eq_lem_185 p q aux_sym_2439
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have aux_sym_6739 : ∀ τ : aux_sym_3628 g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have aux_sym_8919 : ∀ τ : aux_sym_3628 g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ aux_sym_7103 g, v - aux_sym_1184 (S.map ofReal) ∈ aux_sym_7103 g := fun v aux_sym_6589 =>
    ⟨aux_lem_19493 _, by rw [aux_eq_lem_12741 _ _ hSc, aux_sym_6739]; exact aux_sym_6589.2⟩
  let γ : aux_sym_5458 g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : aux_sym_2041 ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have aux_sym_5952 : aux_sym_2041 ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [aux_sym_2041, γ, Matrix.J, Matrix.one_apply]
    rw [aux_sym_5952, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have aux_sym_6589 : ∀ v ∈ aux_sym_7103 g, aux_decl_70 (sym v) (Sum.elim p q) = aux_decl_70 (sym (auxDef_2809 γ (v - aux_sym_1184 (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v aux_sym_6589
    rw [← hγ, aux_eq_lem_4333 aux_sym_725 γ _ (hmem v aux_sym_6589), aux_lem_2437 _ (aux_lem_19493 _), aux_lem_2437 _ (aux_lem_19493 _), aux_eq_lem_12741 _ _ hSc, aux_sym_6739, aux_sym_8919,
      sub_mulVec, h_step_36126, zero_sub, neg_sub]
  have h_step_6258 : aux_sym_10005.aux_decl_7 ⟨a.c, a.R, fun u => auxDef_2809 γ (a.β u - aux_sym_1184 (S.map ofReal))⟩ :=
    ⟨ha.1, ((aux_sym_725 g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((aux_sym_4350 g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := norm_le_of_complex_dist_lem_9 aux_sym_4153 _ h_step_6258 t ht (-q)
  rw [← aux_sym_6589 _ (ha.2.2 ht), ← aux_sym_6589 _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end aux_sym_9078.aux_sym_6091
