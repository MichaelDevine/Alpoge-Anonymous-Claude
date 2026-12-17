import Proofs.Matrix.MatrixDetTrace51
import Proofs.Matrix.MatrixTraceSubmoduleIff4
import Proofs.Polynomial.PolyMatrixSubmoduleEq13
import Proofs.Matrix.MatrixTraceSubmoduleEqZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5441
open Matrix aux_sym_9078 AuxStruct26 NormedSpace
open W (aux_sym_816 aux_sym_1372 aux_sym_11009 aux_sym_4831 Pair matrixDef_334)
open aux_sym_10278 (aux_decl_777 aux_sym_9049 aux_sym_8639 AuxNs2478 aux_sym_8690 aux_sym_74)
open aux_sym_10278.A
variable {D : AuxStruct54} {m g g' X Y : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a e' : aux_sym_5046 m ℚ} {z A : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {h : aux_sym_5046 D.n ℝ} {x y v : aux_sym_3583 D.n ℝ} {q : ℚ} {i : Fin 2} {l α : aux_sym_5046 D.n ℚ}
theorem aux_eq_lem_1740 {n : ℕ} (b c : aux_sym_5046 n ℚ) : aux_sym_1372 (b * c) = aux_sym_1372 b * aux_sym_1372 c := map_mul aux_sym_8297 b c
theorem trace_eq_lem_83 (b : aux_sym_5046 m ℚ) : (aux_sym_1372 b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem aux_sym_3866.r {b b' : aux_sym_5046 m ℚ} (j : aux_sym_3866 ψ b b') : aux_sym_3866 (aux_sym_1372 ψ) (aux_sym_1372 b) (aux_sym_1372 b') := (aux_eq_lem_1740 bᵀ ψ).symm.trans ((congrArg aux_sym_1372 j).trans (aux_eq_lem_1740 _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem aux_lem_31359 (f : aux_sym_816 (t i) v = v) : Commute (aux_sym_248 ρ v) (aux_sym_1372 (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (aux_sym_1372 (e i)) ∘ₗ aux_sym_3178 ρ ∘ₗ (aux_sym_1372 (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (aux_sym_1372 (e i)) ∘ₗ aux_sym_3178 ρ ∘ₗ (aux_sym_1372 (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = aux_sym_8218 (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [aux_sym_8218, c]
      have := congrArg aux_sym_1372 (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [aux_eq_lem_1740, aux_eq_lem_1740, sum_eq_lem_835, ← aux_eq_lem_9007, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, aux_eq_lem_6269 (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show aux_sym_8297 (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem aux_lem_18653 (v) : aux_sym_3866 (aux_sym_1372 ψ) (aux_sym_248 ρ v) (-aux_sym_248 ρ v) := (aux_lem_25425 p v).trans (mul_neg _ _).symm
theorem aux_lem_1717 (v) : aux_sym_3866 (aux_sym_1372 ψ) (aux_sym_3313 ρ z v) (-aux_sym_3313 ρ z v) := by
  rw [aux_sym_3866, aux_sym_3313, transpose_add, transpose_smul, add_mul, smul_mul_assoc, aux_lem_25425 p, aux_iff_lem_1478.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem aux_eq_lem_5483 {x'} (u : A * aux_sym_3313 ρ z x = aux_sym_3313 ρ z x' * A) : A * aux_sym_10634 ρ z x = aux_sym_10634 ρ z x' * A := by
  have : A * (Real.pi / 2) • aux_sym_3313 ρ z x = (Real.pi / 2) • aux_sym_3313 ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem aux_eq_lem_11329 (u : aux_sym_1065 ρ ψ a h (e i) e') : e' * e' = e' ∧ aux_sym_3866 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_lem_29857 p u
  obtain ⟨-, -, -, aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := p.inv i
  have k : aux_sym_1372 e' = aux_sym_4629 aux_sym_7635 (aux_sym_1372 (e i)) := by rw [← mul_one (aux_sym_1372 e'), ← aux_sym_4725, ← mul_assoc, w]; rfl
  have j : aux_sym_3866 (aux_sym_1372 ψ) A A⁻¹ := by rw [aux_sym_3866, ← mul_one (_ * _), ← aux_sym_4725, ← mul_assoc, u.1]
  have j' : aux_sym_3866 (aux_sym_1372 ψ) A⁻¹ A := by rw [aux_sym_3866, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, aux_sym_4725, transpose_one, one_mul]
  have d : e' * e' = e' := aux_injective_lem_332 ((aux_eq_lem_1740 _ _).trans (by rw [k, ← map_mul, ← aux_eq_lem_1740, aux_sym_8407, ← k]; rfl))
  have c : aux_sym_1372 a = aux_sym_4629 aux_sym_7635 (aux_sym_1372 a) := show aux_sym_1372 a = A * aux_sym_1372 a * A⁻¹ by rw [u.2.1, mul_assoc, aux_sym_4725, mul_one]
  refine ⟨d, aux_injective_lem_332 ((aux_eq_lem_1740 _ _).trans (.trans ?_ (aux_eq_lem_1740 _ _).symm)), aux_injective_lem_332 ((aux_eq_lem_1740 _ _).trans (.trans ?_ (aux_eq_lem_1740 _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (aux_sym_3866.r aux_sym_6691)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => aux_sym_3866 (aux_sym_1372 ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← aux_eq_lem_1740, aux_sym_5404, aux_eq_lem_1740]
  · rw [← trace_eq_lem_73 d, ← trace_eq_lem_73 aux_sym_8407, ← trace_eq_lem_83, ← trace_eq_lem_83, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [aux_sym_7635, one_mul])
omit p in
theorem aux_sym_6869 (hh : h ∈ aux_sym_11009 D) (c : aux_sym_1372 l * h = h * aux_sym_1372 (t i)) (f : aux_sym_816 l v = v) : ∃ w, h *ᵥ w = v ∧ aux_sym_816 (t i) w = w :=
  have I := aux_lem_20006 (aux_sym_2952 hh)
  ⟨_, I.symm.aux_sym_73 v, by rw [← I.aux_sym_73 (aux_sym_816 _ _), aux_sym_816, mulVec_mulVec _ h]; exact congrArg _ (by rw [← aux_sym_1372, ← c, ← mulVec_mulVec, I.symm.aux_sym_73]; exact f)⟩
theorem aux_lem_30770 (hh : h ∈ aux_sym_11009 D) (c : aux_sym_1372 l * h = h * aux_sym_1372 (t i)) (u : aux_sym_1065 ρ ψ a h (e i) e') (f : aux_sym_816 l v = v) : Commute (aux_sym_248 ρ v) (aux_sym_1372 e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := aux_sym_6869 hh c f
  exact (IsUnit.of_mul_eq_one _ (aux_lem_29857 p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (aux_lem_31359 p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure AuxNs34 : Prop where
  id : e' * e' = e' ∧ aux_sym_3866 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  aux_sym_1126 : ∀ v, aux_sym_816 l v = v → Commute (aux_sym_248 ρ v) (aux_sym_1372 e')
  ne : (aux_sym_4831 D (aux_sym_1372 l)).Nonempty
  mv : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), (∃ h ∈ aux_sym_11009 D, h *ᵥ y = x ∧ aux_sym_1065 ρ ψ a h (e i) e') ∧ aux_sym_3313 ρ z x ^ 2 * aux_sym_1372 e' = -aux_sym_1372 e' ∧
    Commute (aux_sym_1372 e') (aux_sym_3313 ρ z x) ∧ aux_sym_1372 ψ * aux_sym_10634 ρ z x * aux_sym_1372 e' = aux_sym_1372 ψ * aux_sym_3313 ρ z x * aux_sym_1372 e' ∧
    ∀ v ∈ D.pp x, aux_sym_816 l v = v → (aux_sym_248 ρ v ^ 2 * aux_sym_1372 e').trace = q * aux_sym_8639 D x v
variable (R : aux_sym_8586 ρ ψ a z y t e X q)
include R
theorem aux_sym_6886 (hx : x ∈ D.X) : (aux_sym_1372 ψ * aux_sym_10634 ρ z x).PosDef := aux_lem_12690 R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem aux_sym_6480 (hx : x ∈ D.X) : aux_sym_3866 (aux_sym_1372 ψ * aux_sym_10634 ρ z x) (aux_sym_1372 a) (-aux_sym_1372 a) := by
  rw [aux_sym_3866, ← mul_assoc, aux_eq_lem_3069 R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (aux_lem_6290 R.pair.1 (.refl _) (aux_lem_7826 R.pair.1 x).symm).eq]
theorem aux_sym_326 (n : AuxNs2478 D Y α) (c : l * α = α * t i) (r : aux_sym_10665.aux_sym_4497 D (aux_sym_1372 l)) (u : aux_sym_1065 ρ ψ a (aux_sym_1372 α) (e i) e') : AuxNs34 ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (aux_eq_lem_1740 _ _).symm.trans ((congrArg aux_sym_1372 c).trans (aux_eq_lem_1740 _ _))
  have cm := fun v => aux_lem_30770 (v := v) p n.2.1 c u
  have x0 : aux_sym_1372 α *ᵥ y ∈ aux_sym_4831 D (aux_sym_1372 l) := ⟨(aux_sym_2952 n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨aux_eq_lem_11329 p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := aux_sym_2787 x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have aux_sym_10896 : Commute (aux_sym_1372 e') (aux_sym_1372 a) := (aux_eq_lem_1740 _ _).symm.trans ((congrArg aux_sym_1372 (aux_eq_lem_11329 p u).2.2.1.symm).trans (aux_eq_lem_1740 _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := aux_lem_264 (exp_lem_3 p v) u
  have w' : aux_sym_1372 e' * (exp (aux_sym_248 ρ v) * A) = exp (aux_sym_248 ρ v) * A * aux_sym_1372 (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : aux_sym_1372 l * (exp (ad D.L ℝ v) * aux_sym_1372 α) = exp (ad D.L ℝ v) * aux_sym_1372 α * aux_sym_1372 (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (aux_sym_1372 l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := aux_mem_lem_2090 (exp_mem_lem_11 v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (aux_sym_248 ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * aux_sym_1372 α = h at u' c' hh hx
  obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_lem_29857 p u'
  have two : aux_sym_3313 ρ z (h *ᵥ y) ^ 2 * aux_sym_1372 e' = -aux_sym_1372 e' := (IsUnit.of_mul_eq_one _ aux_sym_4725).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (aux_eq_lem_1077 p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, aux_lem_18619 p aux_sym_10896 (cm _ hx.2).symm, ?_, fun v aux_sym_2167 f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (aux_sym_10634 ρ z _ * ·) (LT.A.aux_sym_123.exp_eq_lem_10 ((mul_assoc _ _ _).symm.trans (sq (aux_sym_3313 ρ z _) ▸ two))),
      ← mul_assoc (aux_sym_10634 ρ z _), L.exp_eq_lem_88, one_mul]
  obtain ⟨v, rfl, f'⟩ := aux_sym_6869 hh c' f
  have I := aux_lem_20006 (aux_sym_2952 hh)
  obtain ⟨s, b⟩ := aux_sym_2167
  rw [show aux_sym_8639 D _ _ = aux_sym_8639 D y v from I.aux_sym_8639 y v, ← R.aux_sym_752.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.aux_sym_73 v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.aux_sym_73]⟩ f', ← mul_one (_ * aux_sym_1372 e'), ← aux_sym_4725,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, aux_sym_7635, one_mul]
theorem aux_decl_120 : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = aux_sym_1372 a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (aux_sym_1372 a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (aux_sym_1372 a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-aux_sym_1372 a) ^ k := (aux_lem_30602 p).mul_left_cancel (by
    rw [← aux_iff_lem_1478.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, aux_sym_3866.pow ((aux_eq_lem_3069 p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = aux_sym_1372 a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem aux_le_lem_928 (V : AuxNs34 ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : aux_sym_3866 (aux_sym_1372 ψ) (aux_sym_1372 a) (-aux_sym_1372 a) := (aux_eq_lem_3069 p).trans (mul_neg _ _).symm
  have w := aux_lem_6290 p (.refl _) (aux_lem_7826 p x).symm
  obtain ⟨P, P', o, Q⟩ := aux_eq_lem_9100 (aux_sym_6886 R hx.1)
  have aux_sym_5471 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : aux_sym_3866 (Pᵀ * P) (aux_sym_1372 a) (-aux_sym_1372 a) := Q ▸ aux_sym_6480 R hx.1
  have aux_sym_8407 := of_trace_lem_8 o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← aux_eq_lem_1740, trace_eq_lem_83]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have aux_sym_6691 : ∀ k, aux_sym_5701 (X + 2) (k * (1 + m)) (aux_sym_4629 (mul_eq_one_comm.1 o) (aux_sym_1372 a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul aux_sym_5471 aux_sym_8407
  have := (aux_decl_365 (aux_sym_6886 R hx.1) (aux_sym_6886 R hx.1) (w.pow_left k).eq (j.pow k) ((aux_eq_lem_1740 _ _).symm.trans (congrArg aux_sym_1372 V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((trace_le_lem_2 o (j'.pow k) aux_sym_5471 (aux_sym_6691 k)).trans (aux_sym_5684 aux_sym_5471 (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [aux_eq_lem_6269 a, aux_eq_lem_6269 e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← aux_eq_lem_6269, trace_eq_lem_83] at this
  exact_mod_cast this

end aux_sym_6671.aux_sym_6529.AuxNs5441
