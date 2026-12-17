module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2481
open MvPolynomial

theorem poly_alg_hom_lem_20 {L : Type*} [CommRing L] [Algebra ℚ L] (p : Polynomial ℚ)
    (hp : p.Monic) (h2 : p.natDegree = 2) (x : L) :
    Polynomial.aeval x p =
      x ^ 2 + algebraMap ℚ L (p.coeff 1) * x + algebraMap ℚ L (p.coeff 0) := by
  have h : p.coeff 2 = 1 := by rw [← h2]; exact hp.coeff_natDegree
  rw [Polynomial.aeval_eq_sum_range, h2]
  simp [Finset.sum_range_succ, h, Algebra.smul_def]
  ring

theorem intermediate_field_ring_hom_ne_of_poly_lem (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    ∃ (K : IntermediateField ℚ ℝ) (τ : K →+* K) (α α' : K), (α : ℝ) = a ∧ α ≠ α' ∧ τ α = α' ∧
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K)) ∧
      α + α' = -algebraMap ℚ K ((minpoly ℚ a).coeff 1) ∧
      α * α' = algebraMap ℚ K ((minpoly ℚ a).coeff 0) := by
  have hint : IsIntegral ℚ a := by
    by_contra h
    rw [minpoly.eq_zero h] at ha
    simp at ha
  have h_step_16576 : (minpoly ℚ a).Monic := minpoly.monic hint
  set p := minpoly ℚ a with h_step_493
  let pb := IntermediateField.adjoin.powerBasis hint
  set α : IntermediateField.adjoin ℚ {a} := IntermediateField.AdjoinSimple.gen ℚ a with h_step_13009
  have hgen : pb.gen = α := IntermediateField.adjoin.powerBasis_gen hint
  have aux_sym_2099 : minpoly ℚ pb.gen = p := by rw [hgen]; exact IntermediateField.minpoly_gen ℚ a
  set β : IntermediateField.adjoin ℚ {a} := algebraMap ℚ _ (p.coeff 1) with hβ
  set γ : IntermediateField.adjoin ℚ {a} := algebraMap ℚ _ (p.coeff 0) with hγ
  have aux_sym_5102 : α ^ 2 + β * α + γ = 0 := by
    have := IntermediateField.aeval_gen_minpoly ℚ a
    rwa [← h_step_493, poly_alg_hom_lem_20 p h_step_16576 ha] at this
  set α' : IntermediateField.adjoin ℚ {a} := -β - α with hα'
  have h_step_19153 : Polynomial.aeval α' (minpoly ℚ pb.gen) = 0 := by
    rw [aux_sym_2099, poly_alg_hom_lem_20 p h_step_16576 ha, hα']
    linear_combination aux_sym_5102
  let σ := pb.lift α' h_step_19153
  have h_step_55080 : σ α = α' := by rw [← hgen]; exact pb.lift_gen α' h_step_19153
  have h_step_17872 : σ β = β := σ.commutes _
  have h_step_26281 : σ.comp σ = AlgHom.id ℚ _ := by
    apply pb.algHom_ext
    rw [AlgHom.comp_apply, hgen, h_step_55080, hα', map_sub, map_neg, h_step_17872, h_step_55080, AlgHom.id_apply, hα']
    ring
  have aux_sym_8036 : α ≠ α' := by
    intro h
    have h1 : α = algebraMap ℚ (IntermediateField.adjoin ℚ {a}) (-(p.coeff 1) / 2) := by
      rw [map_div₀, map_neg (algebraMap ℚ _) (p.coeff 1), ← hβ, map_ofNat (algebraMap ℚ _) 2]
      rw [hα'] at h
      linear_combination h / 2
    have h2 : a = algebraMap ℚ ℝ (-(p.coeff 1) / 2) := by
      rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℚ a, ← h_step_13009, h1,
        ← IsScalarTower.algebraMap_apply]
    rw [h_step_493, h2, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at ha
    norm_num at ha
  refine ⟨IntermediateField.adjoin ℚ {a}, σ.toRingHom, α, α', ?_, aux_sym_8036, h_step_55080, ?_, ?_, ?_, ?_⟩
  · exact IntermediateField.AdjoinSimple.algebraMap_gen ℚ a
  · intro x
    exact congrArg (fun f => f x) h_step_26281
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval x
    have hdim : pb.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim]; exact ha
    have hf1 : f.natDegree ≤ 1 := by omega
    have hfx : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hf1
    have hx' : σ (Polynomial.aeval pb.gen f) = Polynomial.aeval pb.gen f := hx
    rw [PowerBasis.lift_aeval, hgen, hfx] at hx'
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hx'
    have hc : algebraMap ℚ (IntermediateField.adjoin ℚ {a}) (f.coeff 1) * (α - α') = 0 := by
      linear_combination -hx'
    rcases mul_eq_zero.mp hc with h | h
    · refine ⟨f.coeff 0, ?_⟩
      rw [hfx]
      simp [h]
    · exact absurd (sub_eq_zero.mp h) aux_sym_8036
  · rw [hα']; ring
  · rw [hα']; linear_combination -aux_sym_5102

end AuxNs2481
end aux_sym_5167.AuxNs288.AuxNs4518
