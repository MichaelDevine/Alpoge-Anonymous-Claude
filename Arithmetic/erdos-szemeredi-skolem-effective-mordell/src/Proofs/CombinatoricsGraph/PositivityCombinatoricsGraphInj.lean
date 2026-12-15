import Proofs.ArtinGalois.PositivityNatDegEq

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem combinatorics_graph_prop_of_inj_nat_deg_lem {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsRecurrence k H a u) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (μ : Fin n → ℕ) (R : Fin n → ℂ[X]) (π : Equiv.Perm (Fin n)),
      Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧ ∑ i, μ i = k ∧ (∀ i, (R i).natDegree < μ i) ∧
      (∀ m, (u m : ℂ) = expPolySum γ R m) ∧
      (∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) ∧
      ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ skolemPeriod k = 1 := by
  classical
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, IsPolyCoeffNatDegLePred6, hστ, hinj, coeff_ne_zero_of_val_lem, -, hμ, -, h_exists_hyp_336, hD, -, h_mem_hyp_3346, -,
    hPe⟩ := FinrankInjSumStruct2 hu
  have h_eq_hyp_4036 : σ D ≠ 0 := (map_ne_zero σ).2 hD
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n → ℂ, ∀ i, γ i = σ (α i) := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℂ[X], ∀ i, R i = C (σ D)⁻¹ * (P i).map σ := ⟨_, fun _ => rfl⟩
  have h_inj_hyp_192 : Function.Injective γ := fun i j h => hinj (σ.injective (by rw [← hγ, ← hγ, h]))
  have h_ne_zero_hyp_468 : ∀ i, γ i ≠ 0 := fun i => by rw [hγ]; exact (map_ne_zero σ).2 (coeff_ne_zero_of_val_lem i)
  have h_deg_hyp_20 : ∀ i, (R i).natDegree < μ i := fun i => by
    rw [hR]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt (h_mem_hyp_3346 i))
  have sumDef_264 : ∀ m, (u m : ℂ) = expPolySum γ R m := by
    intro m
    have hσ := congrArg σ (hPe m)
    rw [map_mul, map_intCast, artin_galois_eq_lem_3812] at hσ
    unfold expPolySum at hσ ⊢
    simp only [hγ, hR, eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ h_eq_hyp_4036, one_mul]
  choose h_step_hyp_20498 h_step_hyp_14306 h_step_hyp_14028 using h_exists_hyp_336
  have h_mem_hyp_2746 : ∀ x, τ (τ x) = x := fun x => σ.injective (by rw [hστ, hστ]; simp)
  have hinv : Function.Involutive h_step_hyp_20498 := fun i => hinj (by rw [h_step_hyp_14306, h_step_hyp_14306, h_mem_hyp_2746])
  let π := Function.Involutive.toPerm h_step_hyp_20498 hinv
  have h_ne_zero_hyp_1086 : ∀ i, π (π i) = i := hinv
  have h_step_hyp_35336 : ∀ i, γ (π i) = starRingEnd ℂ (γ i) := fun i => by
    rw [hγ, hγ]
    change σ (α (h_step_hyp_20498 i)) = _
    rw [h_step_hyp_14306, hστ]
  have h_step_hyp_19720 : ∀ m, (u m : ℂ) = expPolySum γ (fun i => (R (π i)).map (starRingEnd ℂ)) m := by
    intro m
    have h := congrArg (starRingEnd ℂ) (sumDef_264 m)
    rw [map_intCast, artin_galois_eq_lem_3812] at h
    rw [h]
    unfold expPolySum
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp only [h_ne_zero_hyp_1086, h_step_hyp_35336]
  have h_mem_hyp_1406 := core_arithmetic_eq_lem_16672 ℂ k n γ (fun i => R i - (R (π i)).map (starRingEnd ℂ))
    h_inj_hyp_192 h_ne_zero_hyp_468 (by
      rw [← hμ]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := h_deg_hyp_20 i
      have h2 := h_deg_hyp_20 (π i)
      have h3 : μ (π i) = μ i := h_step_hyp_14028 i
      have h4 := natDegree_sub_le (R i) ((R (π i)).map (starRingEnd ℂ))
      have h5 : ((R (π i)).map (starRingEnd ℂ)).natDegree ≤ (R (π i)).natDegree :=
        natDegree_map_le
      omega)
    (fun m _ => by
      have h1 := sumDef_264 m
      have h2 := h_step_hyp_19720 m
      unfold expPolySum at h1 h2 ⊢
      simp only [eval_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← h2, sub_self])
  refine ⟨n, γ, μ, R, π, h_inj_hyp_192, h_ne_zero_hyp_468, hμ, h_deg_hyp_20, sumDef_264, fun i => ⟨h_step_hyp_35336 i, ?_⟩, ?_⟩
  · have h := h_mem_hyp_1406 (π i)
    simp only [h_ne_zero_hyp_1086] at h
    exact sub_eq_zero.1 h
  · rintro i j ⟨M, hM, h⟩
    have hζ : (α i / α j) ^ skolemPeriod k = 1 := artin_galois_eq_of_finrank_lem IsPolyCoeffNatDegLePred6
      ⟨M, hM, σ.injective (by rw [map_pow, map_div₀, map_one, ← hγ, ← hγ, h])⟩
    rw [hγ, hγ, ← map_div₀, ← map_pow, hζ, map_one]


theorem combinatorics_graph_exists_of_inj_nat_deg_lem {u : ℕ → ℤ} {n k L : ℕ} {γ : Fin n → ℂ} {μ : Fin n → ℕ}
    {R : Fin n → ℂ[X]} (π : Equiv.Perm (Fin n)) (hinj : Function.Injective γ)
    (coeff_ne_zero_of_val_lem : ∀ i, γ i ≠ 0) (hμ : ∑ i, μ i = k) (hR : ∀ i, (R i).natDegree < μ i)
    (hu : ∀ m, (u m : ℂ) = expPolySum γ R m)
    (hπ : ∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) (hL : 0 < L)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ L = 1) (r : ℕ) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u L r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ IsWittSubspaceNeZeroPred44 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ) := by
  classical
  set q : ℂ[X] := C (L : ℂ) * X + C (r : ℂ) with hq
  let G : ℂ → ℂ[X] := fun b =>
    ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), C (γ i ^ r) * (R i).comp q
  let B : Finset ℂ := (Finset.univ.image fun i => γ i ^ L).filter fun b => G b ≠ 0
  let e := B.equivFin.symm
  have h_le_hyp_7698 : ∀ b ∈ B, G b ≠ 0 := fun b hb => (Finset.mem_filter.1 hb).2
  have h_exists_hyp_372 : ∀ b ∈ B, ∃ i, γ i ^ L = b := fun b hb => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
    exact ⟨i, hi⟩
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), γ i ^ L ∈ Finset.univ.image fun i => γ i ^ L :=
    fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have coreArithmeticDef_2274 : ∀ m : ℕ, (u (L * m + r) : ℂ) = ∑ b ∈ B, (G b).eval (m : ℂ) * b ^ m := by
    intro m
    have h_abs_hyp_36 : ∀ i, (R i).eval ((L * m + r : ℕ) : ℂ) * γ i ^ (L * m + r) =
        (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m := by
      intro i
      have h_step_hyp_24144 : ((L * m + r : ℕ) : ℂ) = (L : ℂ) * m + r := by push_cast; ring
      rw [h_step_hyp_24144, eval_mul, eval_C, eval_comp, hq, eval_add, eval_mul, eval_C, eval_C, eval_X,
        pow_add, pow_mul]
      ring
    have h_step_hyp_26934 : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m = (G b).eval (m : ℂ) * b ^ m := by
      intro b
      rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    calc (u (L * m + r) : ℂ) = ∑ i, (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m := by
          rw [hu]; unfold expPolySum; exact Finset.sum_congr rfl fun i _ => h_abs_hyp_36 i
      _ = ∑ b ∈ Finset.univ.image (fun i => γ i ^ L), (G b).eval (m : ℂ) * b ^ m := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          exact Finset.sum_congr rfl fun b _ => h_step_hyp_26934 b
      _ = ∑ b ∈ B, (G b).eval (m : ℂ) * b ^ m := by
          refine (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
          intro h0
          apply hb
          rw [h0, eval_zero, zero_mul]
  have IsPolyCoeffNatDegLePred6 : ∀ b ∈ B,
      (G b).natDegree + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i := by
    intro b hb
    obtain ⟨i₀, hi₀⟩ := h_exists_hyp_372 b hb
    have hle : ∀ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        μ i ≤ ∑ j ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ j :=
      fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have polynomial_rings_eq_lem_774 : q.natDegree ≤ 1 := natDegree_linear_le
    have hG : (G b).natDegree ≤ (∑ j ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ j) - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have h1 := natDegree_C_mul_le (γ i ^ r) ((R i).comp q)
      have h2 : ((R i).comp q).natDegree ≤ (R i).natDegree :=
        natDegree_comp_le.trans ((Nat.mul_le_mul_left _ polynomial_rings_eq_lem_774).trans (by rw [mul_one]))
      have h3 := hR i
      have h4 := hle i hi
      omega
    have h5 := hle i₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩)
    have core_arithmetic_eq_lem_23628 := hR i₀
    omega
  have hqc : q.map (starRingEnd ℂ) = q := by
    rw [hq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      map_natCast, Polynomial.map_natCast]
  have h_step_hyp_20684 : ∀ b, G (starRingEnd ℂ b) = (G b).map (starRingEnd ℂ) := by
    intro b
    change (∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = starRingEnd ℂ b),
      C (γ i ^ r) * (R i).comp q) = (∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        C (γ i ^ r) * (R i).comp q).map (starRingEnd ℂ)
    rw [Polynomial.map_sum]
    symm
    refine Finset.sum_equiv π (fun i => ?_) (fun i _ => ?_)
    · rw [Finset.mem_filter, Finset.mem_filter, (hπ i).1, ← map_pow]
      simp only [Finset.mem_univ, true_and]
      exact ((starRingEnd ℂ).injective.eq_iff).symm
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hqc, (hπ i).1, (hπ i).2,
        map_pow]
  have h_ne_zero_hyp_798 : ∀ t, (e t : ℂ) ≠ 0 := fun t => by
    obtain ⟨i, hi⟩ := h_exists_hyp_372 _ (e t).2
    rw [← hi]
    exact pow_ne_zero _ (coeff_ne_zero_of_val_lem i)
  refine ⟨B.card, fun t => (e t : ℂ), fun t => G (e t),
    ⟨fun t t' h => e.injective (Subtype.ext h), h_ne_zero_hyp_798, fun t => h_le_hyp_7698 _ (e t).2, fun m => ?_⟩,
    ?_, ⟨h_ne_zero_hyp_798, fun t t' htt' M hM h => htt' ?_⟩, fun t => ?_⟩
  · rw [coreArithmeticDef_2274 m]
    unfold expPolySum
    exact (Finset.sum_coe_sort B fun b => (G b).eval (m : ℂ) * b ^ m).symm.trans
      (Equiv.sum_comp e (fun b : B => (G b).eval (m : ℂ) * (b : ℂ) ^ m)).symm
  · calc ∑ t, ((G (e t)).natDegree + 1) = ∑ b ∈ B, ((G b).natDegree + 1) :=
          (Equiv.sum_comp e (fun b : B => (G b).natDegree + 1)).trans
            (Finset.sum_coe_sort B fun b => (G b).natDegree + 1)
      _ ≤ ∑ b ∈ B, ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i := Finset.sum_le_sum IsPolyCoeffNatDegLePred6
      _ ≤ ∑ b ∈ Finset.univ.image (fun i => γ i ^ L),
            ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = k := by rw [Finset.sum_fiberwise_of_maps_to hmaps, hμ]
  · obtain ⟨i, hi⟩ := h_exists_hyp_372 _ (e t).2
    obtain ⟨j, hj⟩ := h_exists_hyp_372 _ (e t').2
    have h' : (γ i / γ j) ^ (L * M) = 1 := by
      simp only at h
      rw [pow_mul, div_pow, hi, hj, h]
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_138 i j ⟨L * M, Nat.mul_pos hL hM, h'⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (coeff_ne_zero_of_val_lem j)), hi, hj] at h1
    exact e.injective (Subtype.ext h1)
  · obtain ⟨i, hi⟩ := h_exists_hyp_372 _ (e t).2
    have hmem : starRingEnd ℂ (e t : ℂ) ∈ B := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨π i, Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [(hπ i).1, ← map_pow, hi]
      · rw [h_step_hyp_20684]
        exact (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).2 (h_le_hyp_7698 _ (e t).2)
    refine ⟨e.symm ⟨_, hmem⟩, by simp, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact h_step_hyp_20684 _

theorem combinatorics_graph_eq_lem_1928 : IsNatDegSumExistsPred := by
  intro k H a u hu r _
  obtain ⟨n, γ, μ, R, π, hinj, coeff_ne_zero_of_val_lem, hμ, hR, sumDef_264, hπ, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := combinatorics_graph_prop_of_inj_nat_deg_lem hu
  exact combinatorics_graph_exists_of_inj_nat_deg_lem π hinj coeff_ne_zero_of_val_lem hμ hR sumDef_264 hπ (Nat.factorial_pos _) witt_subspace_prop_of_mvpoly_poly_lem_138 r

end Arithmetic2.Roth.Positivity
