import Proofs.MvPolynomial.MvpolyPolyMatrix169

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs3009
open MvPolynomial Matrix W W.AuxNs3346 aux_sym_7188.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
variable (Y z) in
def AuxNs369 (a : Option τ × κ → ℂ) : Prop := ∀ i, ∃ g h : MvPolynomial (Option τ) ℂ, ¬aux_sym_3505 Y z a g ∧
  ∀ x ∈ aux_sym_1100 Y 1 z, eval (aux_decl_188 a x) g * x i = eval (aux_decl_188 a x) h
def ev (p : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval p).toLinearMap
def aux_sym_7311 (p : Option τ → ℂ) : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ := (ev p).comp (pderiv none).toLinearMap
theorem aux_sym_4299 (p : σ → ℂ) (F : MvPolynomial σ ℂ) : ev p F = eval p F := by
  rfl
theorem aux_eq_lem_9860 (p : Option τ → ℂ) (F : MvPolynomial (Option τ) ℂ) : aux_sym_7311 p F = eval p (pderiv none F) := by
  rfl
attribute [irreducible] ev aux_sym_7311

theorem aux_sym_168 [Fintype τ] [DecidableEq τ] (v : (Option τ × κ → ℂ) → aux_sym_10920 (Option τ) d → ℂ) (aux_sym_6589 : ∀ μ, Differentiable ℂ (v · μ))
    (h : ∀ a, aux_sym_3505 Y z a (G (v a))) (a) (ha : ¬aux_sym_3505 Y z a (pderiv none (G (v a)))) : AuxNs369 Y z a := by
  classical
  intro i
  let b : ℂ → Option τ × κ → ℂ := fun t => aux_sym_1666 a ((fun i => a (none, i)) + t • Pi.single i 1)
  have aux_sym_3389 : b 0 = a := by simp only [b, zero_smul, add_zero, eq_of_complex_option_lem_5]
  have aux_sym_8407 : Differentiable ℂ b := (complex_deriv_of_option_lem a).comp (by fun_prop)
  refine ⟨_, -G fun μ => deriv (fun t => v (b t) μ) 0, ha, fun x hx => ?_⟩
  have d1 : ∀ F, HasDerivAt (fun t => eval (aux_decl_188 (b t) x) F) (aux_sym_7311 (aux_decl_188 a x) F * x i) 0 := fun F => by
    have e : ∀ t, aux_decl_188 (b t) x none = aux_decl_188 a x none + t * x i := fun t => by
      simp [aux_decl_188, b, aux_sym_1666, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have := ((aux_sym_251 F (aux_decl_188 a x ∘ some)).hasDerivAt (aux_decl_188 a x none)).comp_of_eq 0
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (x i)).const_add (aux_decl_188 a x none)) (by simp)
    rw [← mvpoly_eq_of_complex_option_lem, aux_lem_33271, ← aux_eq_lem_9860] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => (aux_lem_33271 F (aux_decl_188 (b t) x)).symm.trans ?_)
    rw [e]
    rfl
  have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (d1 (aux_sym_1403 μ)).fun_mul (((aux_sym_6589 μ).comp aux_sym_8407) 0).hasDerivAt
  have d3 := d2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (eval_eq_of_complex_lem_8 (aux_decl_188 (b t) x) (v (b t))).symm.trans (h (b t) x hx)))
  rw [map_neg, ← aux_eq_lem_9860, eq_of_mvpoly_linear_map_lem_2, eval_eq_of_complex_lem_8, eq_neg_iff_add_eq_zero, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) d3
  simp only [Function.comp_def, aux_sym_3389]
  ring

theorem aux_sym_216 {e Δ N : ℕ} [IsDomain (aux_sym_7723 Y 1 z)] (hd : AuxNs6552 Y 1 z e Δ) {Φ : (Fin (e + 1) → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0)
    (h2 : Function.Injective (fderiv ℂ Φ 0)) (h3 : map Φ (𝓝 0) = 𝓝[aux_sym_1100 Y 1 z] (Φ 0)) (h0 : Φ 0 ≠ 0) (hx : Φ 0 ∈ aux_sym_1100 Y 1 z)
    (hδ : (e + 1) * (Δ * (e + 1) ^ e) = d) (hN : Fintype.card (aux_sym_10920 (Option (Fin (e + 1))) d) = N) :
    ∃ M : Option (Fin (e + 1)) × κ → ℕ, (∀ i, M i ≤ N * d + (d + N * d)) ∧ aux_sym_8611 Y z (M ·) ∧ AlgebraicIndependent ℂ (aux_sym_8367 Y z (M ·)) ∧
      AuxNs369 Y z (M ·) ∧ ∃ v : aux_sym_10920 _ d → ℂ, aux_sym_3505 Y z (M ·) (G v) ∧ aux_sym_7311 (aux_decl_188 (M ·) (Φ 0)) (G v) ≠ 0 := by
  classical
  obtain ⟨p, v, p1, ⟨a₀, p0⟩, v1, v2, v3⟩ := complex_card_ne_zero_lem (α := Option (Fin (e + 1)) × κ) (ι := aux_sym_1100 Y 1 z) (κ := aux_sym_10920 _ d)
    (fun a x μ => eval (aux_decl_188 a x.1) (aux_sym_1403 μ)) d fun x μ => by exact eval_of_mvpoly_complex_lem_17 (aux_lem_21225 μ) x.1
  rw [hN] at p1 v1
  have r1 : ∀ k a, aux_sym_3505 Y z a (G (v k a)) := fun k a x hx => (eval_eq_of_complex_lem_8 _ _).trans (v2 k a ⟨x, hx⟩)
  have key : ∀ a, p a ≠ 0 → ∀ F : MvPolynomial _ ℂ, F.IsHomogeneous d → aux_sym_3505 Y z a F → ∀ φ : _ →ₗ[ℂ] ℂ, φ F ≠ 0 →
      ∃ k, φ (G (v k a)) ≠ 0 := fun a ha F f1 f2 φ aux_sym_2616 => by
    obtain ⟨w, rfl⟩ := complex_eq_of_mvpoly_lem_2 f1
    simp only [eq_of_mvpoly_linear_map_lem_2] at aux_sym_2616 ⊢
    exact v3 a ha w (fun x => (eval_eq_of_complex_lem_8 (aux_decl_188 a x.1) w).symm.trans (f2 x x.2)) _ aux_sym_2616
  obtain ⟨F, aux_sym_1305, f1, -, f2⟩ := aux_decl_297 hd 1 (L a₀) fun o => by cases o <;> exact of_complex_lem_971 a₀ _
  rw [mul_one, hδ, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from option_eq_lem_20] at f1
  let sh : (Option (Fin (e + 1)) → ℂ) → Option (Fin (e + 1)) × κ → ℂ := fun c q =>
    q.1.elim (a₀ q) fun j => c none * a₀ q - c (some j) * a₀ (none, q.2)
  have s1 : Continuous sh := continuous_pi fun ⟨o, i⟩ => by cases o <;> simp only [sh, Option.elim] <;> fun_prop
  obtain ⟨c, c1, c2⟩ := (mvpoly_eval_ne_zero_of_complex_lem_14 F aux_sym_1305).1.both (y := Pi.single none 1) (mvpoly_eval_ne_zero_of_complex_lem_14 F aux_sym_1305).2.choose_spec (p1.aux_decl_22.comp s1) (by
    rwa [Function.comp, show sh _ = a₀ from funext fun ⟨o, i⟩ => by cases o <;> simp [sh]])
  obtain ⟨k₁, aux_sym_5336⟩ := key _ c2 (aeval (fun o => C (c o) * X none + o.elim 0 fun j => X (some j)) F)
    (AuxNs6544.aux_lem_7 (w := 1) (w' := 1) (fun o => ((isHomogeneous_X _ _).C_mul _).add (by
      cases o; exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _])) f1) (fun x hx => by
      rw [aeval_eq_lem_122]
      refine Eq.trans (congrArg (eval · F) (funext fun o => ?_)) (aux_iff_lem_1993.1 (of_complex_lem_267.2 f2) _ (aux_lem_22779 x hx (c none)))
      cases o <;> simp [aux_decl_188, sh, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]) (ev (Pi.single none 1)) (by
      rw [aux_sym_4299, aeval_eq_lem_122]
      exact (congrArg (eval · F) (funext fun o => by cases o <;> simp)).trans_ne c1)
  have l1 : aux_sym_8188 (N * d) fun a => ev (Pi.single none 1) (G (v k₁ a)) := by
    simp only [eq_of_mvpoly_linear_map_lem_2]
    exact aux_sym_8188.aux_sym_39 _ fun μ => ((aux_sym_8188.const (n := 0) _).mul (v1 k₁ μ)).mono (by simp)
  have nn := of_mvpoly_complex_lem_12 _ l1.aux_decl_22 fun a ha => ⟨_, of_complex_lem_204 _, aux_sym_4299 _ _ ▸ ha, r1 k₁ a⟩
  obtain ⟨a₁, a1, a2⟩ := aux_decl_367 h1 h2 h3 (p1.mul l1) (mul_ne_zero c2 aux_sym_5336)
  have n1 := nn _ (right_ne_zero_of_mul a1)
  generalize Φ 0 = x₀ at *
  obtain ⟨aux_sym_1323, b₀, aux_sym_1492⟩ := mvpoly_eval_ne_zero_of_complex_lem_14 (∏ x ∈ (n1.aux_sym_347 (aux_decl_188 a₁ x₀ ∘ some)).toFinset.erase x₀, ∑ i, C (x i - x₀ i) * X i)
    (Finset.prod_ne_zero_iff.2 fun x hx e0 => Finset.ne_of_mem_erase hx (funext fun i => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e0))
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_1323.both (y := fun i => a₁ (none, i)) aux_sym_1492 (p1.aux_decl_22.comp (complex_deriv_of_option_lem a₁).continuous) (by
    rw [Function.comp, eq_of_complex_option_lem_5]; exact left_ne_zero_of_mul a1)
  have aux_sym_6544 : aux_sym_8611 Y z (aux_sym_1666 a₁ b) := n1
  obtain ⟨n, m1, H, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_decl_326 hd aux_sym_6544 (x₀ := x₀) a2 fun x hx e0 => by_contra fun hn => by
    rw [map_prod] at aux_sym_8407
    refine Finset.prod_ne_zero_iff.1 aux_sym_8407 x (Finset.mem_erase.2 ⟨hn, (Set.Finite.mem_toFinset _).2
      ⟨hx, funext fun j => congrFun e0 (some j)⟩⟩) ?_
    simpa [aux_decl_188, aux_sym_1666, mul_sub, mul_comm, sub_eq_zero] using congrFun e0 none
  obtain ⟨o, ho⟩ := Function.ne_iff.1 fun e0 => h0 (aux_sym_6544.aux_sym_256 _ hx e0)
  have d0 : n ≤ d := m1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨k₂, aux_sym_5555⟩ := key _ aux_sym_6691 (H * X o ^ (d - n)) (by
      simpa only [one_mul, Nat.add_sub_cancel' d0] using aux_sym_1112.mul ((isHomogeneous_X ℂ o).pow (d - n)))
    (fun x hx => by rw [map_mul, aux_sym_9946 x hx, zero_mul]) (aux_sym_7311 (aux_decl_188 (aux_sym_1666 a₁ b) x₀)) (by
      rw [aux_eq_lem_9860, pderiv_mul, map_add, map_mul, map_mul, aux_sym_9946 _ hx, zero_mul, add_zero, map_pow, eval_X]
      exact mul_ne_zero aux_sym_3185 (pow_ne_zero _ ho))
  have aux_sym_1247 : aux_sym_8188 (d + N * d) fun a => aux_sym_7311 (aux_decl_188 a x₀) (G (v k₂ a)) := by
    simp only [eq_of_mvpoly_linear_map_lem_2]
    simp only [aux_eq_lem_9860]
    exact aux_sym_8188.aux_sym_39 _ fun μ => ((eval_of_mvpoly_complex_lem_17 (aux_lem_21225 μ).pderiv x₀).mono (Nat.sub_le _ _)).mul (v1 k₂ μ)
  obtain ⟨a, a3, aux_sym_6438⟩ := l1.both aux_sym_5336 aux_sym_1247.aux_decl_22 aux_sym_5555
  obtain ⟨M, aux_sym_8362, aux_sym_4723⟩ := (l1.mul aux_sym_1247).aux_sym_121 (mul_ne_zero a3 aux_sym_6438)
  have aux_sym_1186 := nn _ (left_ne_zero_of_mul aux_sym_4723)
  exact ⟨M, aux_sym_8362, aux_sym_1186, (aux_lem_8853 _ _ a2.aux_sym_294 aux_sym_1186 0).1, aux_sym_168 (v k₂) (fun μ x => ((v1 k₂ μ).aux_sym_5420 x trivial).differentiableAt) (r1 k₂) _
    fun h => right_ne_zero_of_mul aux_sym_4723 ((aux_eq_lem_9860 _ _).trans (h _ hx)), _, r1 k₂ _, right_ne_zero_of_mul aux_sym_4723⟩

theorem aux_decl_294 {R : Type} [CommRing R] (c : ℕ → R) (f q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), c m * (f * q) ^ m * q ^ (n - m) = q ^ n * ∑ m ∈ Finset.range (n + 1), c m * f ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [Nat.add_sub_cancel_left]
  ring
theorem mvpoly_complex_ne_zero_of_option_lem_4 [IsDomain (aux_sym_7723 Y 1 z)] [Fintype τ] {a : Option τ × κ → ℂ} (nn : aux_sym_8611 Y z a) (ind : AlgebraicIndependent ℂ (aux_sym_8367 Y z a))
    (pr : AuxNs369 Y z a) {F : MvPolynomial (Option τ) ℂ} (f1 : F.IsHomogeneous d) (f2 : aux_sym_3505 Y z a F) (k : ℕ) (f : A → ℂ) (i : ℕ)
    (P Q : MvPolynomial κ ℂ) (hi : Int Y Set.univ k f z) (hP : P.IsHomogeneous (i + k)) (hQ : Q.IsHomogeneous i)
    (q0 : ∃ y ∈ Y, eval (z y) Q ≠ 0) (h : ∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) : ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) (aeval (L a) (pderiv none F)) = eval (z y) R := by
  let _ := (aeval (aux_sym_8367 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (aux_sym_7723 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) (aux_sym_7723 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have : Algebra.IsIntegral (MvPolynomial τ ℂ) (aux_sym_7723 Y 1 z) := ⟨nn.int⟩
  have tr : ∀ H, (optionEquivLeft ℂ τ H).aeval (aux_sym_3475 Y 1 z (L a none)) = aux_sym_3475 Y 1 z (aeval (L a) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have aux_sym_1323 : aux_sym_3475 Y 1 z Q ≠ 0 := fun e0 => by
    obtain ⟨y, hy, e⟩ := q0
    exact e ((eval_iff_of_mvpoly_complex_lem_4 hQ).1 e0 y hy)
  obtain ⟨r, hr⟩ := aux_decl_449 (P := MvPolynomial τ ℂ) (aux_sym_3475 Y 1 z (L a none)) (fun i => aux_sym_3475 Y 1 z (X i)) (fun T hT => gen (T.restrictScalars ℂ) hT) (fun i => by
    obtain ⟨g, h, aux_sym_6713, e⟩ := pr i
    refine ⟨optionEquivLeft ℂ τ g, optionEquivLeft ℂ τ h, by rw [tr]; exact mt aux_iff_lem_1993.1 aux_sym_6713, ?_⟩
    rw [tr, tr, ← map_mul, ← sub_eq_zero, ← map_sub, eval_iff_of_mvpoly_complex_lem_5]
    intro x hx
    rw [map_sub, map_mul, aeval_eval_eq_of_mvpoly_lem_8, aeval_eval_eq_of_mvpoly_lem_8, eval_X, e x hx, sub_self]) _ ((tr F).trans (aux_iff_lem_1993.2 f2)) (aux_sym_3475 Y 1 z P) _ aux_sym_1323 (by
    obtain ⟨H, h1, h2, h3⟩ := hi
    refine ⟨H.map (aux_sym_3475 Y 1 z).toRingHom, h1.map _, ?_⟩
    have h4 : aux_sym_3475 Y 1 z (∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * P ^ m * Q ^ (H.natDegree - m)) = 0 := by
      refine (eval_iff_of_mvpoly_complex_lem_4 (j := H.natDegree * (i + k)) (IsHomogeneous.sum _ _ _ fun m hm => ?_)).2 fun y hy => ?_
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        convert ((h2 m).1.mul (hP.pow m)).mul (hQ.pow (H.natDegree - m)) using 1
        rw [hj, Nat.add_sub_cancel_left]
        ring
      · simp only [map_sum, map_mul, map_pow, ← h y hy]
        rw [aux_decl_294, ← Polynomial.eval₂_eq_sum_range, h3 y hy, mul_zero]
    have h5 := congrArg (algebraMap _ (FractionRing (aux_sym_7723 Y 1 z))) h4
    have aux_sym_1492 := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (aux_sym_7723 Y 1 z)))).2 aux_sym_1323
    simp only [map_sum, map_mul, map_pow, map_zero] at h5
    rw [← div_mul_cancel₀ (algebraMap _ _ (aux_sym_3475 Y 1 z P)) aux_sym_1492, aux_decl_294] at h5
    rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ aux_sym_1492))
  obtain ⟨r, rfl⟩ := aux_surjective_lem_44 r
  rw [← mvpoly_complex_eq_of_option_lem_2, tr, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, of_complex_lem_267, map_sub, sub_eq_zero] at hr
  refine ⟨_, homogeneousComponent_isHomogeneous _ r, fun y hy e => mul_right_cancel₀ e ?_⟩
  have h1 := congrArg (fun p => (p ⟨y, hy⟩).coeff (d - 1 + k + i)) hr
  rw [poly_eq_of_mvpoly_lem_9 Y 1 z ((aeval_of_mvpoly_complex_lem_5 a f1.pderiv).mul hP), map_mul (aux_decl_194 Y 1 z), Pi.mul_apply, poly_eq_of_mvpoly_lem_9 Y 1 z hQ, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, aux_lem_10041, Polynomial.coeff_X_pow,
    ite_eq_left (by omega), one_mul, map_mul, ← h y hy] at h1
  exact Eq.trans (by ring) h1

theorem mvpoly_card_le_of_option_lem_2 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (μ : aux_sym_10920 (Option τ) d) (ν : κ →₀ ℕ) :
    ∃ c ≤ d * (Fintype.card κ * D + 1) ^ d, (aeval (L (M ·)) (pderiv none (aux_sym_1403 μ))).coeff ν = (c : ℕ) := by
  let E : MvPolynomial κ ℕ := C (μ.1 none) * ∏ o, (∑ i, C (M (o, i)) * X i) ^ (μ.1 - Finsupp.single none 1 : _ →₀ ℕ) o
  refine ⟨E.coeff ν, le_trans (b := eval 1 E) ?_ ?_, ?_⟩
  · by_cases h : ν ∈ E.support
    · rw [eval_eq]
      simpa using Finset.single_le_sum (f := E.coeff) (fun _ _ => Nat.zero_le _) h
    · rw [notMem_support_iff.1 h]; exact Nat.zero_le _
  · simp only [E, map_mul, map_prod, map_pow, map_sum, eval_C, eval_X, Pi.one_apply, mul_one]
    refine Nat.mul_le_mul ((Finset.single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans (sum_eq_lem_648 μ).le) ?_
    conv_rhs => rw [← sum_eq_lem_648 μ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun o _ => (Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun i _ => hM (o, i)
  · refine Eq.trans (congrArg (fun p : MvPolynomial κ ℂ => p.coeff ν) ?_) (coeff_map (Nat.castRingHom ℂ) E ν)
    rw [aux_sym_1403, pderiv_monomial, aeval_monomial, Finsupp.prod_pow]
    simp [E, L]

theorem aux_sym_1439 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : aux_sym_10920 (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, aux_sym_1830 B (w μ)) (ν : κ →₀ ℕ) : aux_sym_1830 (Fintype.card (aux_sym_10920 (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : aux_sym_10920 _ d => mvpoly_card_le_of_option_lem_2 M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := aux_sym_3091.aux_sym_378 (B' := Fintype.card (aux_sym_10920 (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, eq_of_mvpoly_linear_map_lem_2]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem aux_sym_357 {S : Set (κ → ℂ)} {x w : κ → ℂ} (h : x ∈ Submodule.span ℂ S) (h0 : w ⬝ᵥ x ≠ 0) : ∃ v ∈ S, w ⬝ᵥ v ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h0 (Submodule.span_induction (p := fun v _ => w ⬝ᵥ v = 0) hn ?_ ?_ ?_ h) <;> simp +contextual
theorem aux_sym_8430 [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : aux_sym_10453 Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (aux_sym_10920 (Option τ) d) = N) (v : aux_sym_10920 _ d → ℂ) (aux_sym_6589 : aux_sym_3505 Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : aux_sym_10920 _ d → ℂ, aux_sym_3505 Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      aux_sym_1830 (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.aux_sym_8060
  choose! l aux_sym_7933 l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ aux_sym_1100 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := aux_sym_3091.aux_sym_6646 S _ (fun y (μ : aux_sym_10920 _ d) => eval (aux_decl_188 (M ·) (l y • z y)) (aux_sym_1403 μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [aux_sym_1403, eval_monomial, one_mul, Finsupp.prod_pow]
      refine aux_sym_3091.mono (aux_sym_3091.aux_decl_100 _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => aux_sym_3091.pow ?_ _) ?_
      · simpa [aux_decl_188] using aux_sym_3091.aux_sym_378 Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, sum_eq_lem_648])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_eq_of_complex_lem_8 _ v).symm.trans (aux_sym_6589 _ (zc y y.2))
  rw [eq_of_mvpoly_linear_map_lem_2] at h0
  obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_6643⟩ := aux_sym_357 sp h0
  rw [← eq_of_mvpoly_linear_map_lem_2] at aux_sym_6643
  refine ⟨w, aux_iff_lem_1993.1 ((eval_iff_of_mvpoly_complex_lem_4 (aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w))).2 (s2 d hQ _ (aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w)) fun y hy => ?_)), aux_sym_6643, fun ν => ?_⟩
  · have := (eval_eq_of_complex_lem_8 _ w).trans (aux_sym_3055 ⟨y, hy⟩)
    rw [eq_of_complex_lem_498, aux_eq_lem_10476 (of_complex_lem_204 w)] at this
    rw [aeval_eval_eq_of_mvpoly_lem_8]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (aux_sym_7933 y hy))
  · have := aux_sym_1439 M D hM w aux_sym_2416 ν
    rwa [hN] at this

theorem aux_sym_373 (N d k B W : ℝ) (n0 : 0 ≤ N) (d0 : 0 ≤ d) (aux_sym_5270 : 0 ≤ k) (aux_sym_3389 : 0 ≤ B) (a1 : N ≤ W) (a2 : d ≤ W) (a3 : k ≤ W) (aux_sym_6438 : B ≤ W)
    (aux_sym_6135 : 2 ≤ W) : N + (d + d * (k * (N * d + (d + N * d)))) + N * (d * (k * (N * d + (d + N * d)) + B) + N) ≤ W ^ 9 := by
  have up : ∀ i ≤ 5, W ^ i ≤ W ^ 5 := fun i hi => pow_le_pow_right₀ (by linarith) hi
  have aux_sym_6643 : 0 ≤ W := by linarith
  calc _ ≤ W + (W + W * (W * (W * W + (W + W * W)))) + W * (W * (W * (W * W + (W + W * W)) + W) + W) := by gcongr
    _ = 2 * W ^ 1 + W ^ 2 + 2 * W ^ 3 + 3 * W ^ 4 + 2 * W ^ 5 := by ring
    _ ≤ 2 ^ 4 * W ^ 5 := by linarith [pow_nonneg aux_sym_6643 5, up 1 (by omega), up 2 (by omega), up 3 (by omega), up 4 (by omega)]
    _ ≤ W ^ 4 * W ^ 5 := by gcongr
    _ = _ := by ring

theorem aux_sym_8622 : auxDef_12252 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (aux_sym_10920 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_le_lem_83 _ d).trans (d2 _ (by simp))
  have aux_sym_5663 := d2 1 (by omega)
  have aux_sym_6133 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have aux_sym_7310 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have aux_sym_3055 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have aux_sym_2416 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have aux_sym_10939 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at aux_sym_5663
  have hW := aux_sym_373 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) aux_sym_2416)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) aux_sym_2416) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, aux_sym_1830 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := hs y y.2
    have : IsDomain (aux_sym_7723 Y 1 z) := aux_lem_17630 h.aux_sym_4779 ⟨y, y.2⟩
    rw [← mvpoly_complex_eq_zero_lem_5, ← p2] at aux_sym_7726
    obtain ⟨M, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, v, aux_sym_8362, aux_sym_4723⟩ := aux_sym_216 h.deg p1 aux_sym_2364 aux_sym_7726 (p2 ▸ aux_sym_838) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, aux_sym_9222⟩ := aux_sym_8430 h hB (by omega) M _ m1 hN v aux_sym_8362 _ aux_sym_4723
    exact ⟨_, by rw [aeval_eval_eq_of_mvpoly_lem_8, ← p2, ← aux_eq_lem_9860]; exact t2, aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w).pderiv, fun μ => aux_sym_3091.mono (aux_sym_9222 μ) (by push_cast; exact hW),
      mvpoly_complex_ne_zero_of_option_lem_4 aux_sym_1112 aux_sym_9946 aux_sym_3185 (of_complex_lem_204 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, aux_sym_7167⟩, aux_sym_4350⟩ := complex_sum_ne_zero_of_lin_indep_lem (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J aux_sym_5952 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) aux_sym_5952
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) aux_sym_6133))) aux_sym_10939, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := aux_sym_4350 J aux_sym_7167 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end aux_sym_6671.aux_sym_10278.AuxNs3009
