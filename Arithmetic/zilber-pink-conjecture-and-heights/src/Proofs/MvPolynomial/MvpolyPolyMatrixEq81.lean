import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.Padic.PadicMatrixZmodIff
import Proofs.Matrix.MatrixTraceLinearMapEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K Filter
open MvPolynomial hiding funext
open aux_sym_7836 (AuxNs5604 Eqv aux_sym_3395 AuxNs781 aux_sym_225)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_10665.P (aux_sym_10006)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d d' M k κ j : ℕ} {α β : aux_sym_5046 D.n ℚ} {f g : aux_sym_3583 D.n ℝ → ℂ} {x : aux_sym_3583 D.n ℝ}

theorem aux_sym_3679 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d β) {A B : aux_sym_5046 D.n ℤ} (a : aux_sym_3395 A = (d : ℚ) • α) (b : aux_sym_3395 B = (d : ℚ) • β)
    (c : aux_sym_2711 (M * d ^ 2) A B) : ∃ γ ∈ D.aux_sym_5807 M, α = aux_sym_5088 γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : aux_sym_5046 D.n ℚ} {A B : aux_sym_5046 D.n ℤ}, aux_sym_10430 D D d β → aux_sym_3395 A = (d : ℚ) • α → aux_sym_3395 B = (d : ℚ) • β → aux_sym_2711 (M * d ^ 2) A B →
      ∃ Z : aux_sym_5046 D.n ℤ, aux_sym_3395 (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.2
    choose Z aux_sym_5944 using c
    have e : α = β + ((M : ℚ) * d) • aux_sym_3395 (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, aux_sym_3395, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, aux_eq_lem_8832 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (aux_sym_3395 (of Z) * aux_sym_3395 B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := aux_lem_11536 (aux_lem_5129 h (aux_lem_33225 h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (aux_eq_lem_8832 h')]))
  exact ⟨γ, aux_iff_lem_611.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show aux_sym_5088 γ = _ from (congrArg aux_sym_3395 g2).trans e, mul_assoc, aux_eq_lem_14076 h', mul_one]⟩
theorem aux_lem_184 (S : Set (aux_sym_5046 D.n ℚ)) (N : ℕ) (aux_sym_3759 : 0 < N) (A : aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, aux_sym_2711 N (A α) (A β) → ∃ γ ∈ D.aux_sym_5807 M, α = aux_sym_5088 γ * β) : ∃ T : Finset (aux_sym_5046 D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.aux_sym_5807 M, α = aux_sym_5088 γ * β := by
  classical
  have : NeZero N := ⟨aux_sym_3759.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.aux_sym_5807 M, α.1 = aux_sym_5088 γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show aux_sym_5088 1 = 1 from L.aux_eq_lem_9070, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (L.aux_eq_lem_10532 γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', aux_lem_23664, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem aux_lem_28755 : coprimeFinsetCardDef := fun D d M m => by
  have ch : ∀ d, ∃ A : aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℤ, ∀ α, aux_sym_10430 D D d α → aux_sym_3395 (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : aux_sym_10430 D D d α) => (aux_iff_lem_2089.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (aux_lem_184 {α | aux_sym_10430 D D d α} (M * d ^ 2) (by positivity) A fun α a β b => aux_sym_3679 a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine aux_lem_184 _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => aux_sym_3679 a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := aux_lem_19064 m (aux_sym_2605.2 fun q => (aux_sym_2605.1 e q).trans (aux_sym_2605.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have aux_sym_7858 := congrFun (congrFun (h α a) r) s
  have aux_sym_755 := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, aux_sym_3395, map_apply, smul_eq_mul] at e1 aux_sym_7858 aux_sym_755 ⊢
  push_cast at aux_sym_7858 aux_sym_755 ⊢
  linear_combination (p : ℚ) ^ i * (aux_sym_7858 - aux_sym_755) + p ^ j * e1

theorem aux_lem_9989 (h : aux_sym_10430 D D d α) : D.AuxNs199 D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (aux_eq_lem_8832 h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem aux_ne_zero_lem_419 (cn : aux_sym_10665.auxDef_10560) (h : aux_sym_10430 D D d α) (m : x ∈ D.X) : D.aux_sym_9256 (aux_decl_38 α) x ≠ 0 ∧
    ∀ β, D.aux_sym_9256 (aux_decl_38 (β * α)) x = D.aux_sym_9256 (aux_decl_38 β) (aux_sym_79 α x) * D.aux_sym_9256 (aux_decl_38 α) x := by
  have a : N.AuxNs120 D (aux_sym_4062 α) := ⟨isUnit_det_of_right_inverse (B := aux_sym_4062 α⁻¹) (by rw [← L.aux_eq_lem_15563, aux_eq_lem_8832 h, L.aux_eq_lem_4667]),
    L.aux_eq_lem_6556 h.2.1⟩
  have := (cn D).1 _ (aux_sym_2902.Ab.aux_lem_19037 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (aux_sym_4062 α).map Complex.ofReal = aux_decl_38 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => aux_eq_lem_12289 β α ▸ this.2.1 _⟩
def aux_sym_273 (k : ℕ) (α : aux_sym_5046 D.n ℚ) (f : aux_sym_3583 D.n ℝ → ℂ) (x : aux_sym_3583 D.n ℝ) : ℂ := f (aux_sym_79 α x) / D.aux_sym_9256 (aux_decl_38 α) x ^ k
theorem aux_eq_lem_16204 (cn : aux_sym_10665.auxDef_10560) (h : aux_sym_10430 D D d α) (m : x ∈ D.X) : aux_sym_273 k β f (aux_sym_79 α x) = D.aux_sym_9256 (aux_decl_38 α) x ^ k * aux_sym_273 k (β * α) f x := by
  rw [aux_sym_273, aux_sym_273, (aux_ne_zero_lem_419 cn h m).2, aux_lem_12298, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (aux_ne_zero_lem_419 cn h m).1)]
theorem aux_eq_lem_13237 (cn : aux_sym_10665.auxDef_10560) (a : D.AuxStruct153 M k f) {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 M) (h : aux_sym_10430 D D d α) (m : x ∈ D.X) :
    aux_sym_273 k (aux_sym_5088 γ * α) f x = aux_sym_273 k α f x := by
  rw [aux_sym_273, aux_sym_273, (aux_ne_zero_lem_419 cn h m).2, aux_lem_12298, aux_eq_lem_2869, a.2 γ g (aux_sym_79 α x) (h.2.1.2 x m), mul_pow, ← complex_eq_lem_569,
    mul_div_mul_left _ _ (pow_ne_zero _ (aux_ne_zero_lem_419 cn (aux_lem_11085 g) (x := aux_sym_79 α x) (h.2.1.2 x m)).1)]
theorem aux_lem_6664 (a : D.AuxStruct153 M k f) (b : D.AuxStruct153 M κ g) : D.AuxStruct153 M (k + κ) fun x => f x * g x :=
  ⟨(aux_sym_10006 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem aux_sym_7250 (a : D.AuxStruct153 M k f) (n : ℕ) : D.AuxStruct153 M (k * n) fun x => f x ^ n :=
  ⟨(aux_sym_10006 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem aux_lem_14267 {M' : ℕ} (a : D.AuxStruct153 M k f) (h : M ∣ M') : D.AuxStruct153 M' k f := ⟨a.1, fun γ c => a.2 γ (aux_sym_10111 h c)⟩
theorem aux_lem_5866 {ι : Type} {θ : aux_sym_3583 D.n ℝ → ι → ℂ} (w : AuxStruct23.aux_sym_7418 D M θ k) (i : ι) : D.AuxStruct153 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : AuxNs5604 p)
theorem aux_le_lem_2832 (x : aux_sym_3583 D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ aux_sym_225 C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem aux_lem_9971 (m : x ∈ D.X) : 0 < aux_sym_225 C v x ∧ ∃ i, aux_sym_225 C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (aux_le_lem_2832 v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem aux_iff_lem_696 (w : ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    AuxNs781 C v M κ f ↔ D.AuxStruct153 M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ aux_sym_225 C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.aux_sym_5807 M) y m => (funext fun i => (w i).2 γ (aux_sym_10111 h3 g) y m :
    C.θ 3 (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem aux_sym_4590 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem complex_finset_iff_lem_2 (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) (m : 0 < M) (a : D.AuxStruct153 M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.aux_sym_5807 3, F = D.X.restrict (aux_sym_273 k (aux_sym_5088 γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.aux_sym_4913, F = D.X.restrict F' ∧ ∀ γ ∈ D.aux_sym_5807 3, D.X.restrict (aux_sym_10665.aux_sym_120 D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (aux_lem_28755 D 1 M m).1
  have aux_sym_4494 : {F | ∃ γ ∈ D.aux_sym_5807 3, F = D.X.restrict (aux_sym_273 k (aux_sym_5088 γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (aux_sym_273 k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (aux_lem_11085 g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (aux_eq_lem_13237 cn a (inv_mem c) (aux_lem_11085 g) x.2)⟩
      rw [e, ← mul_assoc, show aux_sym_5088 δ⁻¹ * aux_sym_5088 δ = 1 from (L.aux_eq_lem_10532 δ).2, one_mul]
      rfl)
  refine ⟨aux_sym_4494.toFinset, fun F => aux_sym_4494.mem_toFinset, aux_sym_4494.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = aux_sym_273 k (aux_sym_5088 1) f x
    rw [aux_sym_273, show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from L.aux_eq_lem_9070, aux_lem_7875, aux_eq_lem_8533, aux_sym_10665.P.aux_eq_lem_13875 cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := aux_sym_4494.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (aux_lem_9989 (aux_lem_11085 g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => aux_sym_4494.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show aux_sym_273 k (aux_sym_5088 γ) f (aux_sym_47 δ x) / D.aux_sym_9256 (δ.1.map Int.cast) x ^ k = _
  rw [← aux_eq_lem_2869, aux_eq_lem_16204 cn (aux_lem_11085 c) x.2, ← complex_eq_lem_569, mul_div_cancel_left₀ _ (pow_ne_zero _ (aux_ne_zero_lem_419 cn (aux_lem_11085 c) x.2).1), aux_lem_23664]
  rfl
theorem aux_decl_379 (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) (aux_sym_4960 : aux_sym_7103.auxDef_3028) (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (m : 0 < M) (a : D.AuxStruct153 M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * aux_sym_225 C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := complex_finset_iff_lem_2 cn sl m a
  obtain ⟨P, p1, -, p2, aux_sym_838⟩ := aux_sym_4960 D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (aux_lem_9971 v h).1 κ).le)
  have z := (aux_sym_838 ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (aux_lem_9971 (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := aux_sym_4590 v (p2 e) (aux_le_lem_2832 v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end aux_sym_6671.aux_sym_5162.Q
