import Proofs.Matrix.MatrixDetSubgroup7
import Proofs.Matrix.MatrixDetLinIndep4

set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxNs1725
open Matrix Complex aux_sym_9078
variable {g : ℕ}

def aux_decl_268 (τ : aux_sym_3628 g) : ℝ := 1 + ((aux_sym_822 τ)ᵀ * aux_sym_822 τ).trace
lemma aux_le_lem_7593 {n : Type} [Fintype n] (Y : Matrix n n ℝ) : 1 ≤ 1 + (Yᵀ * Y).trace ∧ ∀ i j, |Y i j| ≤ 1 + (Yᵀ * Y).trace := by
  have e : (Yᵀ * Y).trace = ∑ j, ∑ i, Y i j * Y i j := rfl
  have p : ∀ j, 0 ≤ ∑ i, Y i j * Y i j := fun j => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨by rw [e]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => p j], fun i j => ?_⟩
  have h1 := Finset.single_le_sum (f := fun i => Y i j * Y i j) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun j => ∑ i, Y i j * Y i j) (fun j _ => p j) (Finset.mem_univ j)
  rw [e]
  have := abs_mul_abs_self (Y i j)
  nlinarith [abs_nonneg (Y i j), sq_nonneg (|Y i j| - 1)]
lemma le_of_matrix_lem_79 (u : Matrix (Fin g) (Fin g) ℝ) {t : ℝ} (h : ∀ i j, |u i j| ≤ t) (m : Fin g → ℝ) :
    m ⬝ᵥ u *ᵥ m ≤ g * t * (m ⬝ᵥ m) := by
  have : m ⬝ᵥ u *ᵥ m ≤ ∑ i, ∑ j, (t / 2 * (m i * m i) + t / 2 * (m j * m j)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a, b⟩ := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 b) (sq_nonneg (m i + m j)),
      mul_nonneg (by linarith : 0 ≤ t + u i j) (sq_nonneg (m i - m j))]
  refine this.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, dotProduct]
  ring
lemma le_of_matrix_lem_32 {x y : Matrix (Fin g) (Fin g) ℝ} (aux_sym_10903 : xᵀ = x) (aux_sym_4960 : yᵀ = y) (aux_sym_10818 : y.PosDef) {t : ℝ} (t1 : 1 ≤ t)
    (h1 : ∀ i j, |(x * y⁻¹) i j| ≤ t) (h2 : ∀ i j, |(y + x * y⁻¹ * x) i j| ≤ t) (h3 : ∀ i j, |y⁻¹ i j| ≤ t) :
    (∀ i j, |y i j| ≤ t ∧ |x i j| ≤ g * (t * t)) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ (g + 1) * (t * t) * (m ⬝ᵥ y *ᵥ m) := by
  have u := (isUnit_iff_isUnit_det _).1 aux_sym_10818.isUnit
  have q : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ y *ᵥ m := fun m => by simpa using aux_sym_10818.posSemidef.dotProduct_mulVec_nonneg m
  have q' : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ y⁻¹ *ᵥ m := fun m => by simpa using aux_sym_10818.inv.posSemidef.dotProduct_mulVec_nonneg m
  have d : ∀ i, y i i ≤ t := fun i => by
    have a := q' (x *ᵥ Pi.single i 1)
    rw [← vecMul_transpose x, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, aux_sym_10903,
      single_one_dotProduct, mulVec_single_one] at a
    have b := (abs_le.1 (h2 i i)).2
    rw [Matrix.add_apply] at b
    exact le_trans (le_add_of_nonneg_right a) b
  have o : ∀ i j, |y i j| ≤ t := fun i j => by
    have s : y j i = y i j := congrFun (congrFun aux_sym_4960 i) j
    have a := q (Pi.single i 1 + Pi.single j 1)
    have b := q (Pi.single i 1 - Pi.single j 1)
    simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      single_one_dotProduct, mulVec_single_one, col_apply, Pi.add_apply, Pi.sub_apply] at a b
    exact abs_le.2 ⟨by linarith [d i, d j], by linarith [d i, d j]⟩
  refine ⟨fun i j => ⟨o i j, ?_⟩, fun m => ?_⟩
  · rw [← nonsing_inv_mul_cancel_right y x u, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (t * t) fun k _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_mul (h1 i k) (o k j) (abs_nonneg _) (by linarith)
  · obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g + 1) * (t * t) := ⟨_, rfl⟩
    have aux_sym_6713 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h_step_42716 : t ≤ t * t := by nlinarith
    have K1 : g * t ≤ K := by rw [hK]; nlinarith
    have K0 : 0 < K := by rw [hK]; positivity
    have e : y *ᵥ y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    have e' : (y⁻¹ *ᵥ m) ⬝ᵥ y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, aux_sym_4960, e]
    have a := q (K • m - y⁻¹ *ᵥ m)
    rw [mulVec_sub, e, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, e', dotProduct_comm (y⁻¹ *ᵥ m) m] at a
    have b := le_of_matrix_lem_79 _ h3 m
    have c : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [smul_eq_mul] at a
    rw [← hK]
    refine le_of_mul_le_mul_left ?_ K0
    nlinarith [mul_le_mul_of_nonneg_right K1 c]

def aux_sym_8368 (F : aux_sym_3628 g → ℝ) : Prop := ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ aux_sym_5808 g, |F τ| ≤ C * aux_decl_268 τ ^ n
lemma aux_le_lem_540 (τ : aux_sym_3628 g) : 1 ≤ aux_decl_268 τ := (aux_le_lem_7593 _).1
lemma aux_sym_8368.mul {F F' : aux_sym_3628 g → ℝ} (h : aux_sym_8368 F) (h' : aux_sym_8368 F') : aux_sym_8368 fun τ => F τ * F' τ := by
  obtain ⟨C, n, c, h⟩ := h
  obtain ⟨C', n', c', h'⟩ := h'
  refine ⟨C * C', n + n', mul_nonneg c c', fun τ m => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h τ m) (h' τ m) (abs_nonneg _) ((abs_nonneg _).trans (h τ m))
lemma aux_sym_8368.pow {F : aux_sym_3628 g → ℝ} (h : aux_sym_8368 F) (k : ℕ) : aux_sym_8368 fun τ => F τ ^ k := by
  induction k with
  | zero => exact ⟨1, 0, zero_le_one, fun τ _ => by simp⟩
  | succ k ih => simpa only [pow_succ] using ih.mul h
lemma aux_decl_53 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : (∀ i j, |(τ.map im) i j| ≤ aux_decl_268 τ ∧ |(τ.map re) i j| ≤ g * (aux_decl_268 τ * aux_decl_268 τ)) ∧
    ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ (g + 1) * (aux_decl_268 τ * aux_decl_268 τ) * (m ⬝ᵥ τ.map im *ᵥ m) :=
  le_of_matrix_lem_32 (h.1.map _) (h.1.map _) h.2 (aux_le_lem_540 τ) (fun i j => (aux_le_lem_7593 (aux_sym_822 τ)).2 (.inl i) (.inl j))
    (fun i j => (abs_neg _).symm.trans_le ((aux_le_lem_7593 (aux_sym_822 τ)).2 (.inl i) (.inr j)))
    fun i j => (aux_le_lem_7593 (aux_sym_822 τ)).2 (.inr i) (.inl j)
lemma det_lem_45 : aux_sym_8368 fun τ : aux_sym_3628 g => (τ.map im).det := ⟨g.factorial, g, Nat.cast_nonneg _, fun τ h => by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := τ.map im) fun i j => ((aux_decl_53 h).1 i j).1
  simpa using this⟩
lemma norm_lem_25 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (m0 : aux_sym_5475.complexDef_634) (y : aux_sym_6975 g → ℚ) : aux_sym_8368 fun τ => ‖aux_sym_5344 τ y‖ := by
  obtain ⟨-, C, n, h⟩ := (m0 g y).1
  refine ⟨|C| * (g + 1) ^ n, 2 * n, by positivity, fun τ m => ?_⟩
  have e := (aux_sym_4350 g).1 τ m
  have t := aux_le_lem_540 τ
  have aux_sym_6713 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have t2 : aux_decl_268 τ ≤ aux_decl_268 τ * aux_decl_268 τ := by nlinarith
  have := h (aux_sym_5475.aux_sym_1184 τ) (by change aux_sym_5475.sym (aux_sym_5475.aux_sym_1184 τ) ∈ aux_sym_5808 g; rwa [e]) ((g + 1) * (aux_decl_268 τ * aux_decl_268 τ)) (by nlinarith)
    ⟨fun p => by
      obtain ⟨a, b⟩ := (aux_decl_53 m).1 p.1.1 p.1.2
      refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add b (a.trans t2)).trans (le_of_eq (by ring))),
    by rw [e]; exact (aux_decl_53 m).2⟩
  beta_reduce at this
  rw [e] at this
  rw [abs_norm, mul_assoc, pow_mul, ← mul_pow, sq]
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
lemma mvpoly_norm_of_complex_lem (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (m0 : aux_sym_5475.complexDef_634) (M : ℕ) (P : MvPolynomial (aux_sym_6119 g M) ℂ) :
    aux_sym_8368 fun τ => ‖MvPolynomial.eval (aux_sym_9136 M τ) P‖ := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun τ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, n, c, h⟩ := hp
    obtain ⟨C', n', c', h'⟩ := hq
    refine ⟨C + C', n + n', add_nonneg c c', fun τ m => ?_⟩
    have a := h τ m
    have b := h' τ m
    rw [abs_norm] at a b ⊢
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (aux_le_lem_540 τ) (by omega)) c))
      (b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (aux_le_lem_540 τ) (by omega)) c')))
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X, norm_mul]; exact hp.mul (norm_lem_25 aux_sym_4350 m0 _)

theorem aux_sym_772 (ac : auxDef_8036) (l1 : AuxNs382) (a2 : aux_sym_10) (st : mvpolySubgroupComplexDef_13) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (m0 : aux_sym_5475.complexDef_634) : AuxNs383.AuxNs1725 := by
  intro g 𝔥 G _ a j w G₀ M 𝒯 S
  have D := S.aux_sym_10990
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := ac g
  have aux_sym_7014 : aux_sym_833 (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have am : ∀ δ δ' : aux_sym_5458 g, ∀ τ ∈ aux_sym_5808 g, aux_sym_47 (δ * δ').1 τ = aux_sym_47 δ.1 (aux_sym_47 δ'.1 τ) ∧
      den (δ * δ').1 τ = den δ.1 (aux_sym_47 δ'.1 τ) * den δ'.1 τ := fun δ δ' τ h => by
    have := ((aux_sym_10046 _ (c2 δ')).2.2 τ h).2.2.2 _ (c2 δ)
    rwa [show aux_sym_833 δ * aux_sym_833 δ' = aux_sym_833 (δ * δ') from (Matrix.map_mul (f := Int.castRingHom ℝ)).symm, (c1 _ _).1, (c1 _ _).2,
      (c1 δ' τ).1, (c1 _ _).1, (c1 _ _).2, (c1 _ _).2] at this
  have a1 : ∀ τ : aux_sym_3628 g, aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := fun τ => by rw [← (c1 1 τ).1, aux_sym_7014, aux_sym_10146]
  have d1 : ∀ τ ∈ aux_sym_5808 g, (den (1 : aux_sym_5458 g).1 τ).det = 1 := fun τ h => by
    have n := ((aux_sym_10046 _ (c2 1)).2.2 τ h).2.2.1
    have e := congrArg det (am 1 1 τ h).2
    rw [mul_one, a1, det_mul] at e
    rw [(c1 1 τ).2] at n
    exact mul_left_cancel₀ (fun c => h.2.det_pos.ne' (by rw [← n, c]; simp)) (e.symm.trans (mul_one _).symm)
  have aux_sym_7167 : ∀ τ ∈ aux_sym_108 𝔥, j 1 τ = 1 := fun τ h => by
    have e := (((D.mul τ h).2 1).2 1).2
    rw [mul_one, (D.mul τ h).1] at e
    exact mul_left_cancel₀ (fun c => (pow_pos h.1.2.det_pos w).ne' (by rw [← D.aux_sym_3790 1 τ h, c]; simp))
      (e.symm.trans (mul_one _).symm)
  let H : Subgroup (G × aux_sym_5458 g) :=
    { carrier := {p | aux_sym_96 𝔥 a j w p.1 p.2}
      one_mem' := fun τ h => ⟨(D.mul τ h).1.trans (a1 τ).symm, (aux_sym_7167 τ h).trans (by
        rw [Prod.snd_one, d1 τ h.1, one_pow])⟩
      mul_mem' := fun {p q} hp hq τ h => by
        obtain ⟨m, e⟩ := (D.mul τ h).2 q.1
        rw [Prod.fst_mul, Prod.snd_mul, (e _).1, (e _).2, (hp _ m).1, (hp _ m).2, (hq τ h).1, (hq τ h).2,
          (am _ _ τ h.1).1, (am _ _ τ h.1).2, det_mul, mul_pow]
        exact ⟨rfl, rfl⟩
      inv_mem' := fun {p} hp τ h => by
        obtain ⟨m, e⟩ := (D.mul τ h).2 p.1⁻¹
        have e1 : a p.1 (a p.1⁻¹ τ) = τ := by rw [← (e _).1, mul_inv_cancel, (D.mul τ h).1]
        have e2 := (e p.1).2
        obtain ⟨aux_sym_7858, aux_sym_755⟩ := am p.2⁻¹ p.2 _ m.1
        rw [mul_inv_cancel, aux_sym_7167 τ h, (hp _ m).2] at e2
        rw [inv_mul_cancel, ← (hp _ m).1, e1] at aux_sym_7858 aux_sym_755
        have aux_sym_6595 := congrArg (fun X => det X ^ w) aux_sym_755
        simp only [d1 _ m.1, det_mul, mul_pow, one_pow] at aux_sym_6595
        rw [Prod.fst_inv, Prod.snd_inv]
        exact ⟨(a1 _).symm.trans aux_sym_7858, (left_inv_eq_right_inv aux_sym_6595.symm e2.symm).symm⟩ }
  let φ : H →* G := (MonoidHom.fst _ _).comp H.subtype
  let ψ : H →* aux_sym_5458 g := (MonoidHom.snd _ _).comp H.subtype
  have := (a2 g M 𝒯 S.aux_sym_5190).2.2.1
  have := S.fin
  have f1 : φ.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ h =>
    (S.rep γ h).elim fun δ r => ⟨⟨(γ, δ), r⟩, rfl⟩
  have f2 : ((aux_sym_472 g M).comap ψ).FiniteIndex := ⟨by
    rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero (H := (aux_sym_472 g M).subgroupOf ψ.range)⟩
  have aux_sym_2616 : ((aux_sym_472 g M).comap ψ ⊔ φ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  obtain ⟨e, e0, -, st⟩ := st g M 𝒯 S.aux_sym_5190
  refine ⟨((aux_sym_472 g M).comap ψ).map φ, ⟨by rw [Subgroup.index_map]; exact mul_ne_zero aux_sym_2616.1 f1.1⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp, fun τ h => (p.2 τ h).1⟩
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have F := st k P hP
    refine ⟨fun τ => (MvPolynomial.eval (aux_sym_9136 M τ) P ^ (2 * e)) ^ w, ⟨e * k, (F.1.mono fun τ h => h.1).pow w, ?_, ?_⟩,
      fun τ _ => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ τ h
      have i := F.2 _ hp τ h.1
      have r1 : a (φ p) τ = aux_sym_47 (ψ p).1 τ := (p.2 τ h).1
      have r2 : j (φ p) τ = (den (ψ p).1 τ).det ^ w := (p.2 τ h).2
      beta_reduce at i ⊢
      rw [r1, r2, i]; ring
    · obtain ⟨C, n, -, hC⟩ := ((((mvpoly_norm_of_complex_lem aux_sym_4350 m0 M P).pow (2 * e)).pow w).pow 2).mul (det_lem_45.pow (w * (e * k)))
      refine ⟨C, n, fun τ h Y c => ?_⟩
      rw [(((l1 g).1 τ h.1).2.2.2.2 Y).1 c, norm_pow, norm_pow]
      exact (le_abs_self _).trans (hC τ h.1)
    · beta_reduce
      rw [pow_eq_zero_iff D.pos.ne', pow_eq_zero_iff (by omega)]

end AuxNs383.AuxNs1725
