import Proofs.NumberField.NumberFieldMvpolyMatrix38
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe5
import Proofs.Scheme.SchemeNumberFieldMvpolyEqZero

namespace AuxNs4304

open AuxNs2092.K SchemeGaloisNs Module

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem aux_lem_3257 {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (aux_sym_4240.K.aux_sym_7618.of_ring_hom_lem i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem matrix_lem_41 {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => AuxNs2092.K.aux_mem_lem_2754 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => aux_lem_3257 i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem mvpoly_complex_eq_lem_19 (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace AuxNs1145

variable (X : AuxNs1145 A σ g k N m)

private def aux_sym_271 : aux_sym_1701.AuxStruct9 A.X (Fin m) :=
  let c := X.aux_sym_10633
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem aux_lem_47 {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.aux_sym_10633.AuxNs2941 P y) {x}
    (e : (X.exp (X.linear *ᵥ aux_sym_5201 X.Ω x)).aux_decl_92 = schemeRingHomDef_27 ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 (aux_sym_1701.AuxStruct9.aux_sym_6738.map X.aux_sym_271 ψ h)).1 (e ▸ X.aux_sym_9165 x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem exp_eq_zero_lem_7 (l) : X.exp (X.linear *ᵥ aux_sym_5201 X.Ω ((k : ℝ) • aux_sym_5846 l)) = 0 := by
  rw [complex_eq_lem_304, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102 X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem aux_lem_32223 (l) : AuxNs6166 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.aux_sym_4241 l, fun v => X.periodic l _ (by
    rw [← X.exp_eq_zero_lem_7 (2 • v)]
    congr 3
    ext <;> simp [aux_sym_5846] <;> ring)⟩

omit [NumberField K] in
private theorem of_complex_lem_397 (w : Fin m → ℂ) : AuxNs6166 (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := mvpoly_complex_eq_lem_19 w
  simpa only [e, one_mul] using AuxNs6166.eval_lem_4 X.aux_lem_32223 hQ

omit [NumberField K] in
private theorem exp_eq_lem_37 (Q : aux_sym_3628 A σ) : ∃ x, X.exp (X.linear *ᵥ aux_sym_5201 X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.exp_fld_19.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem aux_sym_8031 {P : aux_sym_3628 A (RingHom.id K)} (dense : ringHomDef_20 P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ aux_sym_5201 X.Ω (n • a))).aux_decl_92 = schemeRingHomDef_27 σ ≫ (n • P).aux_decl_92) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.aux_sym_4241
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (aux_sym_5201 X.Ω x))) :=
    ⟨_, ne_zero_of_complex_lem_37 _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.aux_sym_10633.AuxNs2941 (X.exp v).aux_decl_92 fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, aux_sym_6518, q⟩ := value x
    exact (aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 (X.aux_sym_9165 x)).2 ⟨(Units.mk0 κ aux_sym_6518)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, eval_eq_lem_43 hQ]
  refine mul_eq_zero_of_right _ (eval_eq_zero_of_number_field_mvpoly_lem_2 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.exp_fld_19.1, X.exp_fld_19.2, X.exp_fld_19.3, X.exp_fld_19.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (aux_sym_5201 X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 (co v)).1 (p ▸ aux_sym_1701.AuxStruct9.aux_sym_6738.map X.aux_sym_271 (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, aux_sym_6518, q⟩ := value (n • a)
    have := zero n
    rw [q, eval_eq_lem_43 hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ aux_sym_6518)

end AuxNs1145

theorem AuxNs1145.galois_number_field_le_of_ring_hom_lem (X : AuxNs1145 A σ g k N m) (N₀ : N ≠ 0) (h_step_21241 : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : aux_sym_3628 A (RingHom.id K)} (dense : ringHomDef_20 P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.aux_sym_10633.AuxNs2941 (j • P).aux_decl_92 (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : AuxNs5762 K L g k N m),
      finrank ℚ L ≤ auxDef_12209 g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) h_step_21241)
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  let j : V (Fin g) →+ aux_sym_4240.aux_sym_7528.AuxStruct232 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ aux_sym_5201 X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • aux_sym_5846 l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.exp_eq_zero_lem_7 l
  obtain ⟨L, _, _, le, deg, fix⟩ := galois_number_field_le_lem (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (j := j) ⟨X.dim_eq, X.aux_sym_5808, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact aux_sym_2950.T.aux_iff_lem_303.2 ⟨_, R.injective (by rw [hR, aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (aux_sym_2950.T.aux_iff_lem_303.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.exp_fld_19.1, X.exp_fld_19.2, X.exp_fld_19.3, X.exp_fld_19.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ h_step_21241
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L aux_sym_4014)
  obtain ⟨a, ha⟩ := X.exp_eq_lem_37 (aux_sym_3628.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ aux_sym_5201 X.Ω (n • a))).aux_decl_92 = schemeRingHomDef_27 (e.comp (algebraMap K aux_sym_4014)) ≫ (n • P).aux_decl_92 := by
    rw [← hj, map_nsmul, hj]
    exact congrArg SchemeGaloisNs.aux_sym_3628.aux_decl_92 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ aux_sym_6518 hκ using fun n => X.aux_lem_47 _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.aux_sym_2770 b)
  replace hC (x) : of C *ᵥ (X.form · x) = aux_sym_296 N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := matrix_lem_41 i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => aux_ne_zero_lem_1156 X.aux_sym_5808 hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := AuxNs6166.aux_lem_243 (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.aux_sym_5808 (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.of_complex_lem_397 _) (fun b => X.of_complex_lem_397 _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (aux_ne_zero_lem_1156 X.aux_sym_5808 hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.exp_eq_lem_37 (aux_sym_4240.aux_sym_7528.aux_sym_4629 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.aux_lem_47 (τ.symm : ℂ →+* ℂ) (X.aux_sym_9165 x) (x := y)
            ((congrArg SchemeGaloisNs.aux_sym_3628.aux_decl_92 hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (aux_sym_6518 n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.aux_sym_5808,
    X.ne_zero, X.aux_lem_32223, fun n => ⟨_, aux_sym_6518 n, hκ n⟩, fun x b => ?_, fun Q n => X.aux_sym_8031 dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := mvpoly_complex_eq_lem_19 (C b - f • i ∘ M b)
  have := X.aux_sym_8031 dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end AuxNs4304
