import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
import Proofs.IntermediateField.IntermediateFieldValuationDerivation12
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial AuxNs
variable {κ : Type} [Field κ]

def primeDef_161 : Prop := AuxNs76 fun _ _ f => ∀ q c k, Prime q → AuxNs781 q → f.pull q = C c * q ^ f.d → ¬ Associated f.aux_sym_211 (q ^ k)

set_option maxHeartbeats 400000 in
theorem aux_lem_9776 (aux_sym_1175 : algHomPrimeDef_11) (aux_sym_1134 : primeDef_63) : primeDef_161 := fun κ _ _ _ f d2 q c k hq aux_sym_8277 h ⟨u, hu⟩ => by
  obtain ⟨aux_sym_1028, hb⟩ : ∃ aux_sym_1028 : aux_sym_7951 κ 2 → aux_sym_7951 κ 2 → aux_sym_7951 κ 2 → aux_sym_7951 κ 2, ∀ Q A B, aux_sym_1028 Q A B =
    (Matrix.of ![fun a => pderiv a Q, fun a => pderiv a A, fun a => pderiv a B]).det := ⟨_, fun _ _ _ => rfl⟩
  have hb' : ∀ Q A B, aux_sym_1028 Q A B = (pderiv 1 Q * pderiv 2 A - pderiv 2 Q * pderiv 1 A) * pderiv 0 B + (pderiv 2 Q * pderiv 0 A -
      pderiv 0 Q * pderiv 2 A) * pderiv 1 B + (pderiv 0 Q * pderiv 1 A - pderiv 1 Q * pderiv 0 A) * pderiv 2 B := fun Q A B => by
    refine (hb _ _ _).trans ((Matrix.det_fin_three _).trans ?_)
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  have c0 : c * f.d ≠ 0 := mul_ne_zero (fun e => (f.mvpoly_eq_lem_14 aux_sym_8277).1.1 (by simp [h, e])) (Nat.cast_ne_zero.2 f.d_pos.ne')
  have key : ∀ i j, q ^ (f.d - 1) * (aux_sym_1028 q (f.F i) (f.F j) * (C (c * f.d) * (u : aux_sym_7951 κ 2))) =
      q ^ k * (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j => by
    have : aux_sym_1028 (f.pull q) (f.F i) (f.F j) = (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det * f.aux_sym_211 := by
      refine (hb _ _ _).trans (.trans (congrArg _ (Matrix.ext fun a b => ?_)) (Matrix.det_mul _ _))
      fin_cases a
      exacts [f.mvpoly_sum_eq_lem_2 q b, ((single_dotProduct (fun l => pderiv b (f.F l)) 1 i).trans (one_mul _)).symm,
        ((single_dotProduct (fun l => pderiv b (f.F l)) 1 j).trans (one_mul _)).symm]
    rw [← hu, mul_right_comm, mul_comm f.aux_sym_211, ← this, h, hb', hb', map_mul, map_natCast]
    simp only [pderiv_C_mul, pderiv_pow]
    ring
  obtain ⟨b, nb⟩ := mvpoly_lem_4 hq hq.squarefree dvd_rfl
  rcases lt_trichotomy k (f.d - 1) with l | l | l
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
    have aux_sym_3308 : ∀ i j, q ∣ (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j =>
      ⟨_, mul_left_cancel₀ (pow_ne_zero k hq.ne_zero) (by rw [← key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
    obtain ⟨q', a1, -, a2⟩ := (aux_sym_1175.1 κ 2 f).1 q hq
    refine nb ((a1.associated_of_dvd hq ((a2 q).1 (h ▸ (dvd_pow_self q f.d_pos.ne').mul_left _))).symm.dvd.trans ((a2 _).1 ?_))
    fin_cases b
    exacts [by simpa [Matrix.det_fin_three] using aux_sym_3308 1 2, by simpa [Matrix.det_fin_three] using aux_sym_3308 2 0,
      by simpa [Matrix.det_fin_three] using aux_sym_3308 0 1]
  · obtain ⟨c', -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    have := (aux_sym_8277.2.pow k).inj_right (by rw [← hu, hc, mul_comm]; exact f.aux_lem_28674.C_mul c') (pow_ne_zero k hq.ne_zero)
    exact aux_sym_1134 κ f d2 q c hq ((Nat.eq_of_mul_eq_mul_right (by omega) (l ▸ this) : q.totalDegree = 3) ▸ aux_sym_8277.2) h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
  have aux_sym_3308 : ∀ i j, q ∣ aux_sym_1028 q (f.F i) (f.F j) := fun i j => ((c0.isUnit.map C).mul u.isUnit).dvd_mul_right.1
    ⟨_, mul_left_cancel₀ (pow_ne_zero (f.d - 1) hq.ne_zero) (by rw [key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
  have := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  obtain ⟨K, _, _, ψ, hψ⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (ψ : aux_sym_7951 κ 2 →ₐ[κ] K), ∀ A, ψ A = 0 ↔ q ∣ A :=
    ⟨FractionRing (aux_sym_7951 κ 2 ⧸ Ideal.span {q}), inferInstance, inferInstance, (IsScalarTower.toAlgHom κ (aux_sym_7951 κ 2 ⧸ Ideal.span {q}) _).comp
      (Ideal.Quotient.mkₐ κ (Ideal.span {q})), fun A => ((IsFractionRing.to_map_eq_zero_iff (R := aux_sym_7951 κ 2 ⧸ Ideal.span {q})).trans
        Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton⟩
  have := charZero_of_injective_algebraMap (algebraMap κ K).injective
  have lb : ∀ A B B', aux_sym_1028 q A (B * B') = B * aux_sym_1028 q A B' + B' * aux_sym_1028 q A B := fun A B B' => by simp only [hb', pderiv_mul]; ring
  have mem : ∀ A, ψ (f.pull A) ∈ Algebra.adjoin κ (ψ '' Set.range f.F) := fun A => by
    rw [← Set.range_comp, Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, (comp_aeval_apply f.F ψ A).symm⟩
  have z : ∀ i a, q ∣ aux_sym_1028 q (f.F i) (X a) := fun i a => by
    let D : aux_sym_7951 κ 2 →ₗ[κ] aux_sym_7951 κ 2 := ⟨⟨aux_sym_1028 q (f.F i), fun A B => by simp only [hb', map_add]; ring⟩, fun t A => by
      simp only [hb', RingHom.id_apply, smul_eq_C_mul, pderiv_C_mul]; ring⟩
    have h_step_42735 : ∀ A, (ψ.toLinearMap ∘ₗ D) A = ψ (aux_sym_1028 q (f.F i) A) := fun A => rfl
    rw [← hψ, ← h_step_42735]
    refine aux_sym_10583.AuxNs406.aux_eq_zero_lem_1846 ψ (ψ.toLinearMap ∘ₗ D) (fun A B => ?_) (fun A e => ?_) (Set.range f.F)
      (Set.forall_mem_range.2 fun j => ?_) ?_
    · simp only [h_step_42735]
      rw [lb, map_add, map_mul, map_mul]
    · rw [h_step_42735]
      refine (hψ _).2 ?_
      obtain ⟨w, rfl⟩ := (hψ A).1 e
      exact ⟨aux_sym_1028 q (f.F i) w, (lb _ _ _).trans (by rw [hb' q _ q]; ring)⟩
    · rw [h_step_42735]
      exact (hψ _).2 (aux_sym_3308 i j)
    · obtain ⟨p, hp, hp'⟩ := f.aux_lem_32796 (X a)
      refine IsIntegral.isAlgebraic ⟨p.map ((ψ.comp f.pull).codRestrict _ mem).toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ p f.pull.toRingHom ψ.toRingHom (X a)).symm.trans ((congrArg _ hp').trans (map_zero _))
  have aux_sym_3129 : (fun a => ψ (X a)) = 0 := by_contra fun e => f.aux_ne_zero_lem_715 e (funext fun i => by
    refine (comp_aeval_apply X ψ _).symm.trans ((hψ _).2 ?_)
    rw [aeval_X_left_apply]
    refine (((Nat.cast_ne_zero (R := κ)).2 f.d_pos.ne').isUnit.map C).dvd_mul_left.1 ((hq.dvd_or_dvd ?_).resolve_left nb)
    obtain ⟨aux_sym_6643, z0⟩ := z i 0
    obtain ⟨aux_sym_3055, aux_sym_7014⟩ := z i 1
    obtain ⟨aux_sym_2416, aux_sym_619⟩ := z i 2
    have e1 := (Fin.sum_univ_three _).symm.trans (f.hom i).sum_X_mul_pderiv
    have e2 := (Fin.sum_univ_three _).symm.trans aux_sym_8277.2.sum_X_mul_pderiv
    rw [nsmul_eq_mul] at e1 e2
    simp [hb'] at z0 aux_sym_7014 aux_sym_619
    rw [map_natCast, ← e1]
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    exacts [⟨(q.totalDegree : aux_sym_7951 κ 2) * pderiv 0 (f.F i) + X 1 * aux_sym_2416 - X 2 * aux_sym_3055, by
      linear_combination pderiv 0 (f.F i) * e2 + X 1 * aux_sym_619 - X 2 * aux_sym_7014⟩, ⟨(q.totalDegree : aux_sym_7951 κ 2) * pderiv 1 (f.F i) + X 2 * aux_sym_6643 - X 0 * aux_sym_2416, by
      linear_combination pderiv 1 (f.F i) * e2 + X 2 * z0 - X 0 * aux_sym_619⟩, ⟨(q.totalDegree : aux_sym_7951 κ 2) * pderiv 2 (f.F i) + X 0 * aux_sym_3055 - X 1 * aux_sym_6643, by
      linear_combination pderiv 2 (f.F i) * e2 + X 0 * aux_sym_7014 - X 1 * z0⟩])
  obtain ⟨w, hw⟩ := (hq.associated_of_dvd X_prime ((hψ _).1 (congrFun aux_sym_3129 0))).symm.dvd.trans ((hψ _).1 (congrFun aux_sym_3129 1))
  simpa using congrArg (eval (Pi.single 1 1)) hw

end aux_sym_10004.AuxNs3998
