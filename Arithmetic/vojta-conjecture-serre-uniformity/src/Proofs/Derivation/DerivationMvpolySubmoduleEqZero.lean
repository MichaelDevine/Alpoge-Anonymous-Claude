import Proofs.WittVector.WittMvpolyPoly19

noncomputable section
namespace aux_sym_5167.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem eq_zero_of_derivation_mvpoly_lem (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem finsupp_eq_lem_7 (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem DerivationMvpolyNs.of_mvpoly_lem_169 {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsupp_eq_lem_7 w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section aux_sym_1455
variable (p : ℕ) (K : Type) [Field K]

theorem aux_eq_zero_lem_1632 (j : Fin 3) (hj : j ≠ 1) : derivationMvpolyDef_4 p K (X (j, 0)) = 0 := by
  classical
  simp [derivationMvpolyDef_4, pderiv_X, hj]

theorem eq_zero_of_mvpoly_lem_14 (Δ : MvPolynomial (Fin 2) K) :
    derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [mvpolyAlgHomDef_11, rename_rename]
    rfl
  rw [this]
  refine eq_zero_of_derivation_mvpoly_lem _ _ (fun i => ?_) Δ
  fin_cases i
  · exact aux_eq_zero_lem_1632 p K 0 (by decide)
  · exact aux_eq_zero_lem_1632 p K 2 (by decide)

theorem aux_eq_zero_lem_930 (k : ℕ) : derivationMvpolyDef_4 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, aux_eq_zero_lem_1632 p K 0 (by decide), smul_zero, smul_zero]

theorem of_mvpoly_lem_103 (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (aux_sym_2875 a p) δ := by
  have : mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [mvpolyAlgHomDef_11, rename_rename]
    rfl
  rw [this]
  refine DerivationMvpolyNs.of_mvpoly_lem_169 _ (fun i => ?_) hΔ
  fin_cases i <;> simp [aux_sym_2875, aux_sym_9490]

end aux_sym_1455

section Arithmetic

theorem aux_le_lem_2255 (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * aux_sym_5336 p N := by
  unfold aux_sym_5336
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem aux_le_lem_6384 (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (aux_decl_457 a N + 1) ≤ (aux_sym_6867 p a N + aux_sym_5336 p N) * aux_sym_4230 a N := by
  have hk := aux_le_lem_2255 p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize aux_sym_5336 p (M + 1) = k at hk ⊢
  simp only [aux_decl_457, aux_sym_6867, aux_sym_4230, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem aux_eq_lem_5435 (p a N : ℕ) (hN : 1 ≤ N) :
    aux_sym_4230 a N * aux_sym_6867 p a N + 2 * p * (a * (N - 1)) = p * aux_decl_457 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [aux_decl_457, aux_sym_6867, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem iff_of_mvpoly_lem_26 {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem of_mvpoly_lem_138 {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem aux_lem_33433 : mvpolyIdealPrimeDef_4 := by
  intro p _ K _ _ a N δ aux_sym_6643 aux_sym_3055 Q Δ h_step_42554 h_step_46785 h_step_11541 ha hN hg hw1 h_step_41195 hw0 h_step_37415 hQ hΔ hmem
  obtain ⟨aux_sym_8385, aux_sym_1264, hdiff, h_step_30888⟩ := h_step_42554 p K (aux_sym_1455 K) (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 aux_sym_3055 hg rfl hw1
  have h_step_5868 : (proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ aux_sym_4230 a N)).IsWeightedHomogeneous (aux_sym_2875 a p) (p * aux_decl_457 a N) := by
    have h_step_27701 : aux_sym_6643.IsWeightedHomogeneous (aux_sym_2875 a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have h_step_25692 := (iff_of_mvpoly_lem_26 (aux_sym_2875 a p) _ _).2 h_step_41195
    have h_step_8710 := (iff_of_mvpoly_lem_26 (aux_sym_2875 a p) _ _).2 h_step_27701
    rw [Nat.cast_add] at h_step_8710
    have h_step_39029 := (iff_of_mvpoly_lem_26 (aux_sym_2875 a p) _ _).2 (of_mvpoly_lem_138 hQ (aux_sym_4230 a N))
    have h := h_step_46785 p K a _ _ _ aux_sym_6643 _ h_step_25692 h_step_8710 h_step_39029
    have e : ((aux_sym_4230 a N * aux_sym_6867 p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * aux_decl_457 a N : ℕ) : ℤ) := by
      rw [← aux_eq_lem_5435 p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (iff_of_mvpoly_lem_26 (aux_sym_2875 a p) _ _).1 h
  have aux_sym_398 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ aux_sym_6643 = 0 →
      eval ξ (proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ aux_sym_4230 a N)) =
        eval ξ (derivationMvpolyDef_4 p K aux_sym_6643) ^ (2 * p) * eval ξ Q ^ aux_sym_4230 a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ aux_sym_4230 a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_step_18328⟩ := Ideal.mem_span_insert.1 hmem
  have h_step_30350 : (mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ aux_sym_4230 a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (aux_sym_6867 p a N + aux_sym_5336 p N)) ^ aux_sym_4230 a N ∈ Ideal.span {aux_sym_6643, aux_sym_3055} := by
    rw [← Ideal.Quotient.eq, h_step_18328]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_step_40091⟩ := Ideal.mem_span_pair.1 h_step_30350
  have hc : derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * aux_sym_4230 a N)) = 0 := by
    rw [Derivation.leibniz_pow, eq_zero_of_mvpoly_lem_14, smul_zero, smul_zero]
  have h_step_2030 : mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * aux_sym_4230 a N) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ aux_sym_4230 a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((aux_sym_6867 p a N + aux_sym_5336 p N) * aux_sym_4230 a N) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (α ^ aux_sym_4230 a N) +
        (proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (aux_sym_6643 * E) + proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (aux_sym_3055 * E')) := by
    rw [← aux_sym_8385 _ _ hc]
    have e : mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * aux_sym_4230 a N) * Q ^ aux_sym_4230 a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((aux_sym_6867 p a N + aux_sym_5336 p N) * aux_sym_4230 a N) * α ^ aux_sym_4230 a N + (aux_sym_6643 * E + aux_sym_3055 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_step_40091
    rw [e, aux_sym_1264, aux_sym_1264, aux_sym_8385 _ _ (aux_eq_zero_lem_930 p K _)]
  have hle := aux_le_lem_6384 p a N ha hN
  have h_step_39648 : mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * aux_sym_4230 a N) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ aux_sym_4230 a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (aux_decl_457 a N + 1)), aux_sym_6643 ^ p, aux_sym_3055]) := by
    have hsub : Ideal.span {aux_sym_6643 ^ p, aux_sym_3055} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (aux_decl_457 a N + 1)), aux_sym_6643 ^ p, aux_sym_3055]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [h_step_2030]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_step_30888 E).1) (hsub (h_step_30888 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_step_27057 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (aux_decl_457 a N + 1)), aux_sym_6643 ^ p, aux_sym_3055] i).IsWeightedHomogeneous (aux_sym_2875 a p)
      (![p * (aux_decl_457 a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := of_mvpoly_lem_138 (isWeightedHomogeneous_X K (aux_sym_2875 a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (aux_decl_457 a N + 1))
      simpa [aux_sym_2875, aux_sym_9490] using h
    · exact of_mvpoly_lem_138 hw0 p
    · exact h_step_37415
  have hPe : (mvpolyAlgHomDef_11 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * aux_sym_4230 a N) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ aux_sym_4230 a N)).IsWeightedHomogeneous
      (aux_sym_2875 a p) (p * (aux_sym_4230 a N * δ + aux_decl_457 a N)) := by
    have h := (of_mvpoly_lem_138 (of_mvpoly_lem_103 p K a hΔ) (p * aux_sym_4230 a N)).mul h_step_5868
    have e : p * (aux_sym_4230 a N * δ + aux_decl_457 a N) = p * aux_sym_4230 a N * δ + p * aux_decl_457 a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, h_step_19795⟩ := h_step_11541 K (aux_sym_2875 a p) _ _ _ _ h_step_27057 hPe h_step_39648
  refine ⟨proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ aux_sym_4230 a N), c 0, c 1, c 2, h_step_5868, aux_sym_398, ?_, (h_step_19795 0).1, (h_step_19795 1).1,
    (h_step_19795 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end aux_sym_5167.D
