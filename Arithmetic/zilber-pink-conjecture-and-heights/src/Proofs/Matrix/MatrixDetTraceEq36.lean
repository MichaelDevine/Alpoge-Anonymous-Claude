import Proofs.Matrix.MatrixDetTrace35
import Proofs.Matrix.MatrixDetRingHom33
import Proofs.MvPolynomial.MvpolyMatrixDet240
import Proofs.Matrix.MatrixSubgroupComplex18
import Proofs.Matrix.MatrixDetSubmoduleInjective2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.MatrixDetNs14
open Matrix Complex AuxNs383 AuxNs383.AuxNs4960 AuxNs383.aux_sym_4958 AuxNs383.aux_sym_5538
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem aux_eq_lem_14657 (δ δ' : aux_sym_5458 g) : aux_sym_833 (δ * δ') = aux_sym_833 δ * aux_sym_833 δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem aux_eq_lem_11586 : aux_sym_833 (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aux_sym_7239 {δ : aux_sym_5458 g} (h : δ ∈ aux_sym_1148 𝔥) : AuxStruct196 𝔥 (aux_sym_833 δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [aux_eq_lem_11586, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [aux_eq_lem_14657, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have aux_sym_7635 : aux_sym_833 x * aux_sym_833 x⁻¹ = 1 := by rw [← aux_eq_lem_14657, mul_inv_cancel, aux_eq_lem_11586]
    have aux_sym_4725 : aux_sym_833 x⁻¹ * aux_sym_833 x = 1 := by rw [← aux_eq_lem_14657, inv_mul_cancel, aux_eq_lem_11586]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (aux_sym_345 x.1)).comp (LinearMap.mulRight ℚ (aux_sym_345 (x⁻¹).1))
    have z : ∀ y : aux_sym_5458 g, toR (aux_sym_345 y.1) = aux_sym_833 y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have aux_sym_2765 : ∀ A B : AuxNs196 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = aux_sym_833 x * (toR A * aux_sym_833 x⁻¹) := fun A => by rw [← z, ← z, ← aux_sym_2765, ← aux_sym_2765]; rfl
    have e' : ∀ A, aux_sym_833 x⁻¹ * toR (f A) = toR A * aux_sym_833 x⁻¹ := fun A => by rw [e, ← mul_assoc, aux_sym_4725, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * aux_sym_833 x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [aux_sym_7635]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← aux_sym_4725, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          aux_sym_4725, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem aux_sym_3970 (ac : auxDef_8036) (aux_sym_3555 : detSubgroupFinsetDef) {τ₀ : aux_sym_3628 g} (h : aux_sym_7570 𝔥 τ₀) (h0 : τ₀ ∈ aux_sym_108 𝔥) :
    aux_sym_2482 𝔥 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : aux_sym_1148 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨aux_sym_833 δ.1, a2 _⟩) fun _ _ => Subtype.ext (aux_eq_lem_14657 _ _)
  have d := aux_sym_3555 g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact aux_sym_7239 δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) = fun δ => aux_sym_4719 (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : aux_sym_1148 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (auxDef_13675 (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.aux_sym_5811 _,
    fun γ => d.rat _, fun γ => d.aux_sym_3790 _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem trace_eq_lem_79 (τ : aux_sym_3628 g) : aux_decl_268 τ = 1 + ((aux_sym_9137 τ)ᵀ * aux_sym_9137 τ).trace := by
  rw [aux_sym_9137, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, aux_decl_268]

theorem aux_sym_344 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) : aux_sym_4414 𝔥 fun τ => (τ.map im).det / ‖aux_decl_212 τ τ₀‖ ^ 2 := by
  obtain ⟨κ, aux_sym_5270, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ aux_sym_5808 g, (τ.map im).det / ‖aux_decl_212 τ τ₀‖ ^ 2 = (κ * aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀))⁻¹ :=
    ⟨2 ^ g * aux_sym_6 τ₀ ^ 2, mul_pos (by positivity) (pow_pos (aux_lt_lem_31 h).1 2), fun τ u => by
      have a := (aux_lt_lem_31 h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (aux_le_lem_3528 ⟨τ, u⟩ ⟨τ₀, h⟩).1, aux_sym_2058, aux_sym_7793, div_pow, mul_pow, sq (aux_sym_6 τ), (aux_lt_lem_31 u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : aux_sym_3628 g, 1 ≤ aux_decl_268 τ ∧ ∀ i j, |aux_sym_9137 τ i j| ≤ aux_decl_268 τ := fun τ => trace_eq_lem_79 τ ▸ AuxNs1725.aux_le_lem_7593 (aux_sym_9137 τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (aux_sym_6975 g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * aux_decl_268 τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * aux_decl_268 τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := card_le_lem_362 h u.1
  rw [eq_of_matrix_lem_51] at d1 d2
  have t1 := (en τ).1
  have d3 : aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) ≤ N.factorial * aux_decl_268 τ₀ ^ N * aux_decl_268 τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (aux_sym_9137 τ + aux_sym_9137 τ₀)) (x := aux_decl_268 τ₀ * aux_decl_268 τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(aux_decl_268 τ₀ * aux_decl_268 τ) ≤ 2⁻¹ * (aux_sym_9137 τ i j + aux_sym_9137 τ₀ i j) ∧ 2⁻¹ * (aux_sym_9137 τ i j + aux_sym_9137 τ₀ i j) ≤ aux_decl_268 τ₀ * aux_decl_268 τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have aux_sym_5663 : aux_decl_268 τ ≤ (1 + N * (N * (8 * aux_decl_268 τ₀) ^ 2)) * aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) ^ 4 := by
    have p := ((aux_sym_9078.aux_lem_18853 g).1 τ u.1).2.2.1
    have dg : ∀ i, aux_sym_9137 τ i i ≤ 4 * aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) ^ 2 * aux_decl_268 τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, aux_sym_9137 τ i j * aux_sym_9137 τ i j ≤ (8 * aux_decl_268 τ₀) ^ 2 * aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) ^ 4 := fun i j => by
      have s : aux_sym_9137 τ j i = aux_sym_9137 τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) ^ 2 * aux_decl_268 τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * aux_decl_268 τ₀ * aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [trace_eq_lem_79, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize aux_sym_687 (aux_sym_9137 τ) (aux_sym_9137 τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 aux_sym_5270.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (aux_sym_5663.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem aux_sym_5903 (aux_sym_3555 : detSubgroupFinsetDef) : aux_decl_889 := by
  intro ac aux_sym_4706 g 𝔥 τ₀ h
  have l1 := aux_sym_9078.aux_lem_18853
  have h_step_42064 : ∀ τ ∈ aux_sym_108 𝔥, auxDef_6068 τ (aux_sym_822 τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ aux_sym_108 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := aux_sym_3970 ac aux_sym_3555 h h0
  have K := aux_decl_255 (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (aux_sym_1148 𝔥)
  have hn : ∀ τ ∈ aux_sym_108 𝔥, aux_decl_212 τ τ₀ ≠ 0 := fun τ u => K.aux_sym_8036 ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => aux_decl_212 (of τ) τ₀ := by
    simp only [aux_decl_212, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : AuxStruct249 𝔥 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) (fun δ τ => (den δ.1.1 τ).det * aux_decl_212 (aux_sym_47 δ.1.1 τ) τ₀ * (aux_decl_212 τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖aux_decl_212 τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨aux_sym_2764 d γ u, fun δ => ⟨aux_lem_16729 d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.aux_sym_5811 γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.aux_sym_5811 γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.aux_sym_5811 γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (aux_sym_2764 d γ w).1).2.2.2.2 _).1 (v τ w _ (h_step_42064 τ w))).symm⟩, fun γ τ u => ?_, aux_sym_344 h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (aux_sym_1148 𝔥) (⟨τ₀, h.1⟩ : aux_sym_5808 g) : Set (aux_sym_1148 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (aux_sym_2764 d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.aux_sym_3790 γ τ u
      have := norm_ne_zero_iff.2 (hn _ (aux_sym_2764 d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := aux_iff_lem_658.1 c
    refine ⟨aux_iff_lem_658.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (aux_lem_24490 d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, aux_sym_2616⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ aux_decl_268 τ ∧ ∀ i j, |aux_sym_822 τ i j| ≤ aux_decl_268 τ := AuxNs1725.aux_le_lem_7593 (aux_sym_822 τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * aux_decl_268 τ ^ e := aux_sym_2616 τ u _ (h_step_42064 τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * aux_decl_268 τ ^ e * (g.factorial * aux_decl_268 τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, aux_sym_2616⟩ := c2 _ (aux_sym_2764 d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (aux_sym_2616 τ v)))
  obtain ⟨c1, c2⟩ := aux_iff_lem_658.1 ((aux_sym_4706 g 𝔥 _ _ _ _ D Γ W).2 c)
  refine aux_iff_lem_658.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, aux_sym_2616⟩, aux_sym_3055, aux_sym_2416⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (aux_decl_212 σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero aux_sym_3055 (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (aux_sym_2416 σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (aux_sym_2764 d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (aux_decl_212 (aux_sym_47 _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((aux_sym_2616 σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end aux_sym_2281.MatrixDetNs14
