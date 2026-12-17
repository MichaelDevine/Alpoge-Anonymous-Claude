import Proofs.WittVector.WittMvpolyPoly60
import Proofs.Derivation.DerivationIdealAlgHomEq2
import Proofs.MvPolynomial.MvpolyEq4
import Proofs.MvPolynomial.MvpolyIdealFinsetLe4

noncomputable section
namespace aux_sym_4781.AuxNs6255
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem of_mvpoly_lem_140 (Δ : MvPolynomial (Fin 2) K) :
    aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem eq_zero_of_mvpoly_lem_15 (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    derivationMvpolyDef_3 p K (aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v aux_sym_6589 => ?_
  rw [of_mvpoly_lem_140] at aux_sym_6589
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ aux_sym_6589)
  fin_cases i <;> simp [mvpoly_eq_lem_37, pderiv_X]

private theorem of_mvpoly_lem_362 (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (aux_sym_9031 a p) δ := by
  classical
  rw [of_mvpoly_lem_140]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • aux_sym_9031 a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [aux_sym_9031, aux_sym_9140]

end Helpers

private theorem aux_le_lem_2074 (p a M : ℕ) (ha : 1 ≤ a) :
    p * (auxDef_9966 a (M + 1) + 1) ≤
      (auxDef_3432 p a (M + 1) + auxDef_12160 p (M + 1)) *
        auxDef_2086 a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * auxDef_12160 p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [auxDef_12160]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [auxDef_9966, auxDef_3432, auxDef_2086, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem mvpoly_eval_eq_zero_of_ideal_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {aux_sym_6643 aux_sym_3055 Q : mvpolyDef_105 K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : derivationMvpolyDef_3 p K aux_sym_6643 ≠ 0) (hw1 : derivationMvpolyDef_3 p K aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * derivationMvpolyDef_3 p K aux_sym_6643))
    (h_step_41195 : (derivationMvpolyDef_3 p K aux_sym_6643).IsWeightedHomogeneous (aux_sym_9031 a p) (a * (N - 1)))
    (h_step_26697 : aux_sym_6643.IsWeightedHomogeneous (aux_sym_9031 a p) (a * N))
    (h_step_37415 : aux_sym_3055.IsWeightedHomogeneous (aux_sym_9031 a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (aux_sym_9031 a p) (auxDef_3432 p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (auxDef_3432 p a N + auxDef_12160 p N), aux_sym_6643,
        aux_sym_3055}) :
    ∃ P A aux_sym_5432 aux_sym_10280 : mvpolyDef_105 K, P.IsWeightedHomogeneous (aux_sym_9031 a p) (p
      * auxDef_9966 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ aux_sym_6643 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (derivationMvpolyDef_3 p K aux_sym_6643) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ auxDef_2086 a N) ∧
      aux_decl_236 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * auxDef_2086 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (auxDef_9966 a N + 1)) + aux_sym_5432 * aux_sym_6643 ^ p + aux_sym_10280 * aux_sym_3055 ∧
      A.IsWeightedHomogeneous (aux_sym_9031 a p)
        (p * (auxDef_2086 a N * δ + auxDef_9966 a N) - p * (auxDef_9966 a N + 1)) ∧
      aux_sym_5432.IsWeightedHomogeneous (aux_sym_9031 a p)
        (p * (auxDef_2086 a N * δ + auxDef_9966 a N) - p * (a * N)) ∧
      aux_sym_10280.IsWeightedHomogeneous (aux_sym_9031 a p)
        (p * (auxDef_2086 a N * δ + auxDef_9966 a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : derivationMvpolyDef_3 p K (aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * auxDef_2086 a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, eq_zero_of_mvpoly_lem_15, smul_zero, smul_zero]
  have hX : ∀ k, derivationMvpolyDef_3 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, mvpoly_eq_lem_37, pderiv_X]
  have h_step_5868 : (aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643
      (Q ^ auxDef_2086 a (M + 1))).IsWeightedHomogeneous (aux_sym_9031 a p)
        (p * auxDef_9966 a (M + 1)) := by
    have h_step_27701 : aux_sym_6643.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (iff_of_mvpoly_lem_34 _ _ _).2 h_step_26697 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := aux_lem_15600 hp a ((iff_of_mvpoly_lem_34 _ _ _).2 h_step_41195)
      h_step_27701 ((iff_of_mvpoly_lem_34 _ _ _).2 (hQ.pow (auxDef_2086 a (M + 1))))
    rw [← iff_of_mvpoly_lem_34]
    convert h using 1
    simp only [auxDef_9966, auxDef_3432, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have aux_sym_398 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ aux_sym_6643 = 0 →
      eval ξ (aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (Q ^ auxDef_2086 a (M + 1))) =
        eval ξ (derivationMvpolyDef_3 p K aux_sym_6643) ^ (2 * p) * eval ξ Q ^ auxDef_2086 a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (ideal_mem_lem_45 (derivationMvpolyDef_3 p K) p (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (Q ^ auxDef_2086 a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_step_18328⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ auxDef_2086 a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (auxDef_3432 p a (M + 1) +
        auxDef_12160 p (M + 1))) ^ auxDef_2086 a (M + 1) ∈ Ideal.span {aux_sym_6643, aux_sym_3055} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [h_step_18328, add_sub_cancel_left])
  obtain ⟨aux_sym_5432, aux_sym_10280, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have h_step_2030 : aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * auxDef_2086 a (M + 1)) *
      aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (Q ^ auxDef_2086 a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((auxDef_3432 p a (M + 1) +
        auxDef_12160 p (M + 1)) * auxDef_2086 a (M + 1)) *
          aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (α ^ auxDef_2086 a (M + 1)) +
        (aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (aux_sym_6643 * aux_sym_5432) +
          aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (aux_sym_3055 * aux_sym_10280)) := by
    rw [← aux_eq_lem_8512 _ _ _ _ hL, ← aux_eq_lem_8512 _ _ _ _ (hX _),
      ← aux_eq_lem_8518, ← aux_eq_lem_8518]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (auxDef_9966 a (M + 1) + 1)), aux_sym_6643 ^ p, aux_sym_3055])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (auxDef_9966 a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {aux_sym_6643 ^ p, aux_sym_3055} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have h_step_39648 : aux_decl_236 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * auxDef_2086 a (M + 1)) *
      aux_decl_743 p (derivationMvpolyDef_3 p K) (derivationMvpolyDef_3 p K aux_sym_6643) aux_sym_6643 (Q ^ auxDef_2086 a (M + 1)) ∈ I := by
    rw [h_step_2030]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (aux_le_lem_2074 p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (ideal_mem_of_prime_lem _ p _ aux_sym_6643 aux_sym_5432 rfl))
    · exact ideal_mem_lem_30 _ p _ aux_sym_6643 aux_sym_3055 aux_sym_10280 hw1
  have h_step_27057 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (auxDef_9966 a (M + 1) + 1)),
      aux_sym_6643 ^ p, aux_sym_3055] i).IsWeightedHomogeneous (aux_sym_9031 a p)
        (![p * (auxDef_9966 a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [aux_sym_9031, aux_sym_9140] using
        (isWeightedHomogeneous_X K (aux_sym_9031 a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (auxDef_9966 a (M + 1) + 1))
    · simpa using h_step_26697.pow p
    · exact h_step_37415
  have hLP := ((of_mvpoly_lem_362 a p hΔ).pow
    (p * auxDef_2086 a (M + 1))).mul h_step_5868
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, h_step_19795⟩ := mvpoly_sum_eq_zero_of_ideal_lem _ _ _ h_step_27057 hLP h_step_39648
  refine ⟨_, c 0, c 1, c 2, h_step_5868, aux_sym_398, ?_, (h_step_19795 0).1, (h_step_19795 1).1, (h_step_19795 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end aux_sym_4781.AuxNs6255
