import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.ArtinGalois.ArtinGaloisNs364Indicator

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs364
open MvPowerSeries Set
section
variable {k F K σ ι : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Fintype ι] (τ : F →ₐ[k] MvPowerSeries σ F) {U U' W : Set K} {s s' : MvPowerSeries σ K}
theorem artin_galois_mem_lem_730 (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : coeffSumDef_2 τ u c ∈ CoreArithmeticStepNs2 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem co (u : ι → K) (c : ι → F) (α : σ →₀ ℕ) : coeff α (coeffSumDef_2 τ u c) = ∑ i, u i * algebraMap F K (coeff α (τ (c i))) := by
  simp only [coeffSumDef_2, map_sum, coeff_C_mul, coeff_map]
theorem matrix_linear_mem_lem_2418 {u : K} (h : u ∈ U) : C u ∈ CoreArithmeticStepNs2 τ U := by
  have := artin_galois_mem_lem_730 τ (fun _ : Unit => u) (fun _ => 1) fun _ => h
  rwa [coeffSumDef_2, Fintype.sum_unique, map_one, map_one, mul_one] at this
variable {τ}
theorem matrix_linear_mem_lem_2786 (a : s ∈ CoreArithmeticStepNs2 τ U) (b : s' ∈ CoreArithmeticStepNs2 τ U') (h : ∀ u ∈ U, ∀ u' ∈ U', u * u' ∈ W) : s * s' ∈ CoreArithmeticStepNs2 τ W := by
  obtain ⟨n, u, c, p, rfl⟩ := a
  obtain ⟨n', u', c', q, rfl⟩ := b
  refine (congrArg (· ∈ CoreArithmeticStepNs2 τ W) ?_).mp (artin_galois_mem_lem_730 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun i => h _ (p ⟨_, rfl⟩) _ (q ⟨_, rfl⟩))
  simp only [coeffSumDef_2, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
end

variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {U : Submodule k K} {N : ℕ}
theorem matrix_linear_eq_lem_4104 (n : U ≠ ⊥) : Box k k (U : Set K) N := by
  obtain ⟨u, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have l : ArtinGaloisNs1516 (Empty.elim : Empty → ℕ) (C u) 0 := coeff_eq_lem_916 n
  exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Algebra.ofId k _, Empty.elim, 0, ⟨⟨artin_galois_eq_lem_8102.2, artin_galois_eq_lem_8102.1, fun i => i.elim⟩, artin_galois_eq_lem_10462, fun _ i => i.elim⟩, fun i => i.elim,
    C u, matrix_linear_mem_lem_2418 _ m, l⟩
theorem mvpoly_poly_eq_lem_1986 [CharZero K] (b : Box k F (U : Set K) N) (j N' : ℕ) (h : N' ≤ j * N) : Box k F ((U ^ j :) : Set K) N' := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : ArtinGaloisNs1516 ω s γ := l
  obtain ⟨δ, d1, d2⟩ := IsAbelianHeightsLePred24 (fun i => (w i).2) h
  have a : ∀ j, ∃ s ∈ CoreArithmeticStepNs2 τ ((U ^ j :) : Set K), ArtinGaloisNs1516 ω s (j • γ) := fun j => by
    induction j with
    | zero => rw [zero_nsmul]; exact ⟨C 1, matrix_linear_mem_lem_2418 τ (Submodule.one_le.1 (pow_zero U).ge), coeff_eq_lem_916 one_ne_zero⟩
    | succ j ih =>
      obtain ⟨s', m', l'⟩ := ih
      rw [succ_nsmul, pow_succ]
      exact ⟨s' * s, matrix_linear_mem_lem_2786 m' m fun _ a _ b => Submodule.mul_mem_mul a b, l'.mul l⟩
  obtain ⟨s', m', l'⟩ := low (S := CoreArithmeticStepNs2 τ ((U ^ j :) : Set K)) (by
    rintro _ ⟨n, u, c, p, rfl⟩ i
    refine ⟨coeffSumDef_2 τ u fun a => D i (c a), ⟨n, u, fun a => D i (c a), p, rfl⟩, fun α => ?_⟩
    rw [co, co, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [T.deriv_sum_eq_of_coeff_lem, map_mul, map_add, map_natCast, map_one, mul_left_comm]) d2 (a j)
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, δ, T, fun i => ⟨(w i).1, d1 i⟩, s', m', l'⟩
theorem polynomial_rings_eq_lem_4406 (b : Box k F (U : Set K) N) (c : K) (n : c ≠ 0) (U' : Set K) (h : ∀ u ∈ U, c * u ∈ U') : Box k F U' N := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  have l' := (coeff_eq_lem_916 (ω := ω) n).mul (s' := s) (γ' := γ) l
  rw [zero_add] at l'
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, γ, T, w, C c * s, matrix_linear_mem_lem_2786 (matrix_linear_mem_lem_2418 τ (mem_singleton c)) m fun _ e u q => by rw [mem_singleton_iff.1 e]; exact h u q, l'⟩

theorem matrix_linear_mem_lem_244 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) (sumDef_528 : UniformBounds.IsSumIffPred26) : UniformBounds.IsSumExistsPred40 := by
  intro k F K _ _ _ _ _ _ _ _ U N
  have := submoduleDef_248 k K
  refine ⟨matrix_linear_eq_lem_4104, fun b => ⟨mvpoly_poly_eq_lem_1986 b, polynomial_rings_eq_lem_4406 b, ?_⟩⟩
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : ArtinGaloisNs1516 ω s γ := l
  rintro F' _ _ _ _ _ _ U' ⟨σ', _, _, t', D', τ', ω', γ', T', w', _, ⟨n', u', c', p', rfl⟩, l'⟩
  obtain ⟨M, hM⟩ := exists_gt (Finsupp.weight ω' γ')
  have M0 : 0 < M := (Nat.zero_le _).trans_lt hM
  replace l' : ArtinGaloisNs1516 ω' (coeffSumDef_2 τ' u' c') γ' := l'
  obtain ⟨n, u, c, p, rfl⟩ := m
  have := submoduleDef_248 k F'
  have fg : ArtinGaloisNs k F' := ArtinGaloisNs.trans T.fg T'.fg
  obtain ⟨E, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 k F' fg (σ ⊕ σ') _ (artin_galois_prop_lem_1352 T.tb T'.tb)).1
  obtain ⟨θ, Θ⟩ := (sumDef_528.1 k F' fg _ _ E polynomial_rings_iff_lem_218).1
  have r := (rel k F F' _ σ' _ E D' .inr polynomial_rings_iff_lem_218 T'.toArtinGaloisNs1316 (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])).1
  have e1 := val_mem_lem .inl (algebraMap F F') (τ := τ) (τ' := θ) (D := fun i => D i) (D' := fun i => E i) T.const Θ.const T.deriv_sum_eq_of_coeff_lem Θ.deriv_sum_eq_of_coeff_lem fun i => mvpoly_poly_tot_deg_le_lem_236 T.tb (D i) (E (.inl i)) fun j =>
    (polynomial_rings_iff_lem_218.dual (.inl i) (.inl j)).trans (by
      rw [T.dual, apply_ite (algebraMap F F'), map_one, map_zero]
      exact if_congr Sum.inl_injective.eq_iff rfl rfl)
  have e2 : ∀ α f, coeff (Finsupp.embDomain .inr α) (θ f) = coeff α (τ' f) := val_mem_lem .inr (RingHom.id F') (τ := τ') (τ' := θ) (D := fun i => D' i) (D' := fun i => E i) T'.const Θ.const T'.deriv_sum_eq_of_coeff_lem Θ.deriv_sum_eq_of_coeff_lem r
  choose q a x hx using fun i => Submodule.mem_span_set'.1 (p' ⟨i, rfl⟩)
  have L1 := l.IsCoreArithmeticEqPred10 .inl (ω' := Sum.elim (fun i => M * ω i) ω') (t := coeffSumDef_2 θ u fun i => algebraMap F F' (c i)) M0 (fun _ => rfl)
    (fun α => by
      rw [co, co]
      exact Finset.sum_congr rfl fun i _ => by rw [e1, ← IsScalarTower.algebraMap_apply]) (by
      rintro β (i | i) h z y
      · exact (h ⟨i, rfl⟩).elim
      refine (y ((co _ _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_))).elim
      rw [matrix_det_eq_lem_252 (i := .inr i) (fun α => ?_) z, map_zero, mul_zero]
      rw [← Θ.deriv_sum_eq_of_coeff_lem, show E (.inr i) _ = 0 from (r i _).trans ((D' i).map_algebraMap (c b)), map_zero θ])
  have L2 := l'.IsCoreArithmeticEqPred10 .inr (ω' := Sum.elim (fun i => M * ω i) ω') (t := coeffSumDef_2 θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) fun b => algebraMap F F' (a b.1 b.2) * c' b.1) one_pos
    (fun i => (one_mul (ω' i)).symm) (fun α => by
      rw [co, co, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2, map_mul τ', τ'.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_left_comm, mul_assoc]) (by
      rintro β (i | i) h - -
      · exact (one_mul _).trans_lt (hM.trans_le (Nat.le_mul_of_pos_right M (w i).1))
      · exact (h ⟨i, rfl⟩).elim)
  refine ⟨σ ⊕ σ', inferInstance, inferInstance, _, E, θ, Sum.elim (fun i => M * ω i) ω', Finsupp.embDomain .inl γ + Finsupp.embDomain .inr γ', Θ, ?_, _,
    matrix_linear_mem_lem_2786 (U := U) (U' := U') (artin_galois_mem_lem_730 θ u (fun i => algebraMap F F' (c i)) fun i => p ⟨i, rfl⟩)
      (artin_galois_mem_lem_730 θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) (fun b => algebraMap F F' (a b.1 b.2) * c' b.1) fun b => (x b.1 b.2).2) fun _ a _ b => Submodule.mul_mem_mul a b, L1.mul L2⟩
  rintro (i | i)
  · exact ⟨Nat.mul_pos M0 (w i).1, ((matrix_linear_le_lem_2338 γ γ').1 i).trans (w i).2⟩
  · exact ⟨(w' i).1, ((matrix_linear_le_lem_2338 γ γ').2 i).trans (w' i).2⟩
end UniformBounds.ArtinGaloisNs364
