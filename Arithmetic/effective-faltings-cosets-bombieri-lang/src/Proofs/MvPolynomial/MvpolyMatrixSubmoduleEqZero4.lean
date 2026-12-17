import Proofs.Submodule.TraceSubmoduleLinearMapEq
import Proofs.Matrix.MatrixDetComplexEq36
import Proofs.NumberField.NumberFieldMvpolyPolyIff3

section

open aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : auxDef_5114 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → auxDef_5114 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem AuxNs1173.aux_lem_15347 [Fintype ι] (h : AuxNs1173 f Λ) (hp : AuxNs401.mvpolyComplexEvalDef_22 f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine AuxNs401.aux_lem_15347 (fun z => Matrix.of fun b j => j.elim (f z b) fun i =>
    fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => det_ne_zero_of_matrix_lem_3 fun v aux_sym_6589 => ?_
  · obtain _ | i := j
    · have e := deriv_of_complex_lem_4 (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f
          z b)) Q
      simp only [eval_eq_lem_43 hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := complex_deriv_of_norm_lem h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := deriv_of_complex_lem_4 (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← aux_sym_6589, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim,
        Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.complex_fld_17 z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem aux_sym_280.AuxNs6188.eval_iff_of_mvpoly_linear_map_lem [Fintype ι] (h : X.AuxNs6188 ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, eval_eq_lem_43 hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem aux_sym_280.AuxNs3886.aux_lem_157 [Fintype ι] (s : X.AuxNs3886 ψ) {κ : Type} (L : (ι →
    ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    AuxNs6166 (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine AuxNs6166.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i,
    (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => AuxNs6166.add) AuxNs6166.aux_sym_256 fun i _ =>
    (AuxNs6166.const _).mul (s.isTheta i).aux_lem_157

theorem aux_sym_280.AuxNs6188.aux_sym_3218 [Fintype ι] (h : X.AuxNs6188 ψ f Λ) (s : X.AuxNs3886 ψ) {y : ι →
    ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) :
      ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (auxDef_1742 g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : AuxNs6490 (RingHom.id ℂ) Λ f :=
    ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.complex_fld_17, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧
    (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.complex_eq_of_mvpoly_eval_lem_5 y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.aux_lem_15347 fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have h_step_47210 : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (AuxNs6166.prod_ne_zero_lem X.aux_sym_5808 Finset.univ
      (fun t _ => s.aux_lem_157 LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.eval_iff_of_mvpoly_linear_map_lem LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ :=
      not_forall.1 fun H₀ => hx (by simpa using (h.eval_iff_of_mvpoly_linear_map_lem LinearMap.id h_step_47210).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ :=
    mvpoly_complex_ne_zero_of_linear_map_lem_2 (p := f) (r := auxDef_1742 g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.complex_eval_ne_zero_of_mvpoly_lem_4 H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ :=
      AuxNs401.mvpoly_lin_indep_exists_lem (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ :=
      AuxNs401.mvpoly_complex_ne_zero_of_lin_indep_lem_2 (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := AuxNs6166.aux_lem_451 X.aux_sym_5808 hN N₀ (by positivity) (fun u => s.aux_lem_157 L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.eval_iff_of_mvpoly_linear_map_lem L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.eval_iff_of_mvpoly_linear_map_lem LinearMap.id hQ).1 Q₀, Q₁⟩

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : aux_sym_280 g k C Γ}
  {F F' F'' G G' : auxDef_5114 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → auxDef_5114 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem aux_sym_280.AuxNs3886.complex_eq_lem_562 [Fintype ι] (h : X.AuxNs3886 ψ)
    {t : auxDef_5114 (Fin g)}
    (ht : AuxNs1177 X.map.ker ((16 : ℝ) • t)) :
      ∃ c : ι → ℂ, ∀ y, aux_decl_655 1 t (matrixComplexDef_110 X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := aux_eq_lem_1553 (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181, aux_eq_lem_14144] at hn
    exact ⟨-n, by rw [aux_eq_lem_14144, aux_eq_lem_15463]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ :=
    (aux_iff_lem_286.2 ⟨l,
    (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).aux_exists_lem_26 k₀
  obtain rfl : t = auxDef_9866 b + aux_sym_1429 l' := by
    simpa [aux_decl_185, sub_eq_iff_eq_add'] using e
  have hb : AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [aux_eq_lem_8181, aux_eq_lem_10640,
      aux_eq_lem_11825] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [aux_eq_lem_8181]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.aux_sym_2770 b)
  have e' := eq_of_complex_lem_118 1 (auxDef_9866 b) (aux_sym_1429 l')
    (matrixComplexDef_110 X.Ω)
  rw [X.aux_sym_5808.complex_eq_lem_72, eq_of_complex_lem_14,
    ← inv_smul_eq_iff₀ (ne_zero_of_complex_lem_14 _), smul_smul] at e'
  rw [aux_sym_280.aux_decl_183, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by
    rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem aux_sym_280.AuxNs3886.aux_exists_lem_33 [Fintype ι] (h : X.AuxNs3886 ψ) : ∃ f Λ, X.AuxNs6188 ψ f Λ := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : auxDef_5114 (Fin g)) : (16 : ℝ) • a = 16 • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : auxDef_5114 (Fin g)) :=
    complexExpDef_7 ((1 : ℝ) * (complexDef_592 (16 • a).1 ⬝ᵥ matrixComplexDef_131 X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by
    rw [value, inv_smul_smul₀ (ne_zero_of_complex_lem_14 _)]
  have diff : Differentiable ℂ f :=
    differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : auxDef_246 (Fin g) 2 =>
    h.complex_eq_lem_562 (aux_lem_7457 (Λ := X.map.ker) X.integral b)
  have two (z) :
    matrixComplexDef_132 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.aux_sym_5808.aux_eq_lem_5758 2 ((8 : ℝ) • a)
    have h₂ : complexExpDef_7 ((2 : ℕ) ^ 2 * (complexDef_592 ((8 : ℝ) • a).1 ⬝ᵥ matrixComplexDef_131 X.Ω
      ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, complex_eq_lem_749, complex_eq_lem_556, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, complex_eq_lem_556, ← inv_smul_eq_iff₀ (ne_zero_of_complex_lem_14 _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [auxDef_6720, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 :=
    AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩,
      hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (ne_zero_of_complex_lem_14 _), hP ▸ value' a⟩⟩
  · exact (aux_lem_27088 X.aux_sym_5808).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((aux_lem_27088 X.aux_sym_5808).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z
          (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (aux_lem_27088 X.aux_sym_5808).complex_fld_17 _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ =>
      mem_of_matrix_complex_lem_18 (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.aux_sym_5808 X.integral
      fun t ht => ?_, fun o =>
        ⟨(E a)⁻¹ * (complexExpDef_7 ((1 : ℝ) * auxDef_850 (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.complex_eq_lem_562 ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), aux_decl_655, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • aux_sym_1429 (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩,
      ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by
        simpa [aux_sym_1429] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [aux_sym_1429] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end AuxNs4304

end
