import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.Scheme.SchemeMvpolyRingHom
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.NumberField.NumberFieldSubmoduleRingHomDefs
import Proofs.Matrix.MatrixLinearMapComplexIff
import Proofs.NumberField.NumberFieldMvpolyPolyLe15

namespace aux_sym_4191.H

open NumberField AuxNs1944 AuxNs372 Matrix Complex
open AuxNs2092.K (V aux_sym_6119 aux_sym_4990 aux_sym_4578 aux_sym_79 aux_sym_283 aux_sym_5846 sym aux_sym_5201 Cone aux_sym_317 ex aux_sym_8435)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem eq_zero_of_complex_lem_17 (s : aux_sym_4990 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : aux_sym_8435 Ω (2 * k : ℕ) F) (h₃ : ∀ l, aux_sym_79 (2 * k : ℕ) (aux_sym_5846 l) F = F)
    (h₄ : ∀ a, aux_sym_83 m a → F a = 0) : F = 0 :=
  eq_zero_of_complex_lem_123 s h₀ h₁ h₂ h₃ h₄

theorem aux_lem_980 (s : aux_sym_4990 Ω) : Cone Set.univ (AuxNs2092.K.aux_sym_7047 2 Ω) ∧
    aux_sym_1701.AuxNs882 Set.univ (fun _ : Unit => AuxNs2092.K.aux_sym_7047 2 Ω) ∧ AuxNs1384 Set.univ (AuxNs2092.K.aux_sym_7047 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, complex_lem_372 s, fun u _ => aux_ne_zero_lem_239 s u, (compact_eq_lem_2 s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (aux_iff_lem_2089 s).2 m.2⟩⟩,
    fun u _ t c => s.eq_zero_of_complex_deriv_lem_17⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (aux_iff_lem_2089 s).1 (h ())
    filter_upwards [(continuous_sub_right (aux_sym_5201 Ω (aux_sym_5846 l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (aux_iff_lem_2089 s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.aux_ne_zero_lem_1108 even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.aux_lem_29120
  have f := fun a' => mvpoly_eval_of_complex_lem_7 s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.aux_le_lem_110 (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => aux_sym_8435.aux_ne_zero_lem_26 s (mvpoly_eval_of_complex_lem_7 s m).1
    (mvpoly_eval_of_complex_lem_7 s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := complex_ne_zero_lem_36 s y
  have := aux_sym_4990.eval_lem m c (aux_sym_317 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem complex_eq_lem_287 (s : aux_sym_4990 Ω) (s' : aux_sym_4990 Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), aux_sym_317 2 Ω a = x • aux_sym_317 2 Ω' a')
    (h₀ : ∃ x : ℂ, aux_sym_317 2 Ω 0 = x • aux_sym_317 2 Ω' 0) :
    ∃ T u, aux_sym_5292 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, aux_sym_317 2 Ω a = x • aux_sym_317 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨P', hP'⟩ := s'.aux_lem_29120
  have v : ∀ a a', (∃ x : ℂ, aux_sym_317 2 Ω a = x • aux_sym_317 2 Ω' a') ↔
      ∃ x : ℂ, AuxNs2092.K.aux_sym_7047 2 Ω (P a) = x • AuxNs2092.K.aux_sym_7047 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := complex_ne_zero_lem_36 s a
    obtain ⟨c', p', q'⟩ := complex_ne_zero_lem_36 s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := complex_eq_lem_330 s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, aux_sym_317 2 Ω a = x • aux_sym_317 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.aux_ne_zero_lem_1108 even_two two_ne_zero
  have n' := s'.aux_ne_zero_lem_1108 even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (aux_sym_5846 l) = aux_sym_5846 l' := fun l => by
    have := s.aux_eq_lem_8871 even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.aux_lem_494 this
  have aux_sym_3836 : ∀ {W : Matrix ν ν ℂ}, aux_sym_4990 W → ∀ b, Continuous (aux_sym_317 2 W · b) := fun w b =>
    (w.aux_sym_5811.aux_sym_79 w _).continuous_lem_6.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((aux_sym_3836 s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((aux_sym_3836 s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, AuxNs2092.K.aux_sym_6445.aux_eq_lem_12285]; ring)
    (fun _ _ _ => by simp only [map_smul, AuxNs2092.K.aux_sym_6445.aux_eq_lem_6377, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, AuxNs2092.K.aux_sym_6445.aux_eq_lem_11325]; ring)
    (fun _ _ _ => by simp only [map_smul, AuxNs2092.K.aux_sym_6445.aux_eq_lem_9227, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + aux_sym_5846 l) = exp (Real.pi * I * 4 * β a (aux_sym_5846 l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.aux_eq_lem_8871 even_two a l
    rw [hx, hx a, map_add, e, s'.aux_eq_lem_8871 even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (AuxNs2092.K.aux_sym_6445.aux_ne_zero_lem_866 _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (aux_sym_5846 l) (aux_sym_5846 l') = 0 := fun l l' => by
    have := eq_of_complex_continuous_lem_18 c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [AuxNs2092.K.aux_sym_6445.aux_eq_lem_2536 (aux_sym_5846 l'), AuxNs2092.K.aux_sym_6445.aux_eq_lem_2536 (T (aux_sym_5846 l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (AuxNs2092.K.eq_zero_of_linear_map_lem (N := β.flip b) fun l =>
      LinearMap.congr_fun (AuxNs2092.K.eq_zero_of_linear_map_lem (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem aux_lem_21714 : ∃ Φ, AuxNs307 Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → aux_sym_4990 Ω → aux_sym_4990 Ω' →
    (∀ b : aux_sym_6119 ν m, ∃ x : ℂ, aux_sym_317 2 Ω (aux_sym_283 b) = x • aux_sym_317 2 Ω' (aux_sym_283 b)) →
      ∃ T u, aux_sym_5292 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := aux_decl_196
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.aux_ne_zero_lem_1108 even_two two_ne_zero
  have k' : ∀ a, aux_sym_83 m a → ∃ x : ℂ, aux_sym_317 2 Ω a = x • aux_sym_317 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := AuxNs2092.K.aux_sym_6445.aux_sym_27 (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show AuxNs2092.K.aux_sym_6445.up (0 : aux_sym_6119 ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = aux_sym_283 r + aux_sym_5846 l' := by
      rw [AuxNs2092.K.aux_sym_6445.aux_sym_10726, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', AuxNs2092.K.aux_sym_6445.aux_lem_8507,
        AuxNs2092.K.aux_sym_6445.aux_eq_lem_10001, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.aux_eq_lem_8871 even_two, s'.aux_eq_lem_8871 even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.aux_lem_29120
  obtain ⟨T, u, r, t⟩ := complex_eq_lem_287 s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : aux_sym_6119 ν 2 × aux_sym_6119 ν 2 =>
      MvPolynomial.C (aux_sym_317 2 Ω a p.1) * .X p.2 - .C (aux_sym_317 2 Ω a p.2) * .X p.1) (by simp; omega)
      (aux_lem_980 s').1 (fun k r P a b => ((aux_lem_980 s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (complex_iff_lem_56 (x := aux_sym_317 2 Ω a) (aux_ne_zero_lem_239 s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := complex_ne_zero_lem_36 s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (eq_zero_of_complex_lem_17 s m0 d (mvpoly_eval_of_complex_lem_7 s m).1 (mvpoly_eval_of_complex_lem_7 s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.aux_eq_lem_3278, smul_smul, aux_sym_4990.eval_lem m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (aux_sym_317 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [AuxNs2092.K.aux_sym_6445.aux_eq_zero_lem_1117]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • aux_sym_5846 l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • aux_sym_5846 l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.aux_lem_494 (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end aux_sym_4191.H
