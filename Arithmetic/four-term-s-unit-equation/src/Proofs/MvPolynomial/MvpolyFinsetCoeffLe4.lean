module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037
open aux_sym_4157 MvPolynomial

private theorem aux_le_lem_5949 {m b : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : aux_sym_388 b H)
    {d : Fin m →₀ ℕ} (hd : d ∈ H.support) (i : Fin m) : d i ≤ b :=
  ((Finsupp.le_degree i d).trans (le_totalDegree hd)).trans hH.1

private theorem coeff_le_lem_30 {m b : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : aux_sym_388 b H)
    (d : Fin m →₀ ℕ) : |H.coeff d| ≤ 2 ^ b := by
  by_cases hd : d ∈ H.support
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · simp [notMem_support_iff.1 hd]

private theorem mvpoly_lem_199 (m b : ℕ) :
    {H : MvPolynomial (Fin m) ℤ | aux_sym_388 b H}.Finite := by
  let φ : MvPolynomial (Fin m) ℤ → (Fin m → Fin (b + 1)) → ℤ :=
    fun H f => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ))
  refine Set.Finite.of_finite_image (f := φ) ((Set.Finite.pi
    (t := fun _ : Fin m → Fin (b + 1) => Set.Icc (-(2 ^ b : ℤ)) (2 ^ b))
    fun _ => Set.finite_Icc _ _).subset ?_) fun H hH H' h_step_47210 h => ?_
  · rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun f => abs_le.1 (coeff_le_lem_30 hH _)
  · ext d
    by_cases hb : ∀ i, d i ≤ b
    · have := congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩
      simpa [φ] using this
    · obtain ⟨i, hi⟩ := not_forall.1 hb
      rw [notMem_support_iff.1 fun hd => hi (aux_le_lem_5949 hH hd i),
        notMem_support_iff.1 fun hd => hi (aux_le_lem_5949 h_step_47210 hd i)]

private theorem mvpoly_sum_lem_14 {m : ℕ} {G : MvPolynomial (Fin m) ℤ} (hG : G ≠ 0) :
    ¬ (∑ i, X i : MvPolynomial (Fin (m + 1)) ℤ) ∣ rename Fin.castSucc G := by
  rintro ⟨Q, hQ⟩
  have h := congrArg (aeval (Fin.lastCases (-∑ j, X j) X : Fin (m + 1) → MvPolynomial (Fin m) ℤ)) hQ
  rw [aeval_rename, map_mul, map_sum, Fin.sum_univ_castSucc] at h
  simp only [Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, aeval_X,
    add_neg_cancel, zero_mul] at h
  exact hG (by simpa [aeval_X_left_apply] using h)

private theorem aux_le_lem_6782 (k : ℕ) : 1 ≤ aux_sym_9553 k :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem aux_lem_4376 : auxDef_13203 := by
  intro e K hK n hn ε hε
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  set g := m + N
  set S := {H : MvPolynomial (Fin m) ℤ | H ≠ 0 ∧ (∃ k, H.IsHomogeneous k) ∧ aux_sym_388 (e g) H}
  have hS : S.Finite := (mvpoly_lem_199 m (e g)).subset fun H hH => hH.2.2
  have hG : (∏ H ∈ hS.toFinset, H) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun H hH => ((hS.mem_toFinset).1 hH).1
  refine ⟨rename Fin.castSucc (∏ H ∈ hS.toFinset, H), ∑ H ∈ hS.toFinset, H.totalDegree, K g,
    (IsHomogeneous.prod _ _ _ fun H hH => ?_).rename_isHomogeneous, mvpoly_sum_lem_14 hG, ?_⟩
  · obtain ⟨aux_sym_8036, ⟨k, hk⟩, -⟩ := (hS.mem_toFinset).1 hH
    rwa [hk.totalDegree aux_sym_8036]
  intro a hsum hgcd _ ha i
  rcases hK g m (by omega) a hsum hgcd with ⟨H, k, aux_sym_8036, hk, hb, hH⟩ | h
  · obtain ⟨Q, hQ⟩ :=
      Finset.dvd_prod_of_mem (fun H => H) ((hS.mem_toFinset).2 ⟨aux_sym_8036, ⟨k, hk⟩, hb⟩)
    refine absurd ?_ ha
    rw [eval_rename, hQ, map_mul]
    exact mul_eq_zero_of_left hH _
  · refine (h i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast aux_le_lem_6782 _) ?_) (Nat.cast_nonneg _))
    have hN' : (0 : ℝ) < N := (inv_pos.2 hε).trans hN
    have : (1 : ℝ) / (g + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (inv_lt_iff_one_lt_mul₀ hε).1 hN
      push_cast [g]
      nlinarith
    linarith

end aux_sym_5167.V.aux_sym_7037
