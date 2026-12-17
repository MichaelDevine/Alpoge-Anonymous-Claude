module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6300
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem coeff_sum_le_of_mvpoly_lem_14 {σ : Type} (μ : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (μ.coeff a).natAbs ≤ ∑ b ∈ μ.support, (μ.coeff b).natAbs := by
  by_cases h : a ∈ μ.support
  · exact Finset.single_le_sum (f := fun b => (μ.coeff b).natAbs) (fun _ _ => Nat.zero_le _) h
  · have h0 : μ.coeff a = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    simp [h0]

private theorem mvpoly_lem_66 {σ : Type} {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_388 g (C m : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_C m).trans_le (Nat.zero_le g), ?_⟩
  rw [C_apply, support_monomial]
  split_ifs
  · simp
  · rw [Finset.sum_singleton, coeff_monomial, if_pos rfl]
    exact hm

private theorem mvpoly_poly_le_lem_5 (μ : MvPolynomial Unit ℤ) :
    (uniqueAlgEquiv ℤ Unit μ).natDegree ≤ μ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have h' := le_totalDegree (mem_support_iff.mpr h)
  simp only [Finsupp.sum_single_index] at h'
  omega

theorem aux_le_lem_4823 {G : ℕ → ℕ} (hT : AuxNs210 G) {g : ℕ} {k : Type} [Field k] {θ : k}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0)
    (F : Type) [Field F] [NumberField F] [Algebra k F] :
    logHeight₁ (algebraMap k F θ) ≤ finrank ℚ F * G g := by
  obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hμ
  obtain ⟨-, -, -, -, -, -, aux_sym_5102, -⟩ := hT
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℤ, uniqueAlgEquiv ℤ Unit μ = p := ⟨_, rfl⟩
  have hpb : ∀ n, (p.coeff n).natAbs ≤ 2 ^ g := fun n => by
    rw [← hp, coeff_uniqueAlgEquiv]
    exact (coeff_sum_le_of_mvpoly_lem_14 μ _).trans h_step_34433.2
  have hR : AuxNs4315 g (p.map (C : ℤ →+* MvPolynomial (Fin 0) ℤ)) :=
    ⟨Polynomial.natDegree_map_le.trans (hp ▸ (mvpoly_poly_le_lem_5 μ).trans h_step_34433.1),
      fun n => by rw [Polynomial.coeff_map]; exact mvpoly_lem_66 _ (hpb n)⟩
  have hp0 : p ≠ 0 := by
    rw [← hp]
    exact (EmbeddingLike.map_ne_zero_iff).mpr hμ0
  obtain ⟨n, hn⟩ : ∃ n, p.coeff n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp0 (Polynomial.ext fun n => by simpa using h n)
  have aux_sym_8036 : ∃ n, aeval (finZeroElim : Fin 0 → F) ((p.map (C : ℤ →+* MvPolynomial (Fin 0) ℤ)).coeff n) ≠ 0 :=
    ⟨n, by simpa [Polynomial.coeff_map] using hn⟩
  have aux_sym_6647 : (p.map (C : ℤ →+* MvPolynomial (Fin 0) ℤ)).eval₂ (aeval (finZeroElim : Fin 0 → F)).toRingHom
      (algebraMap k F θ) = 0 := by
    rw [Polynomial.eval₂_map, RingHom.ext_int ((aeval (finZeroElim : Fin 0 → F)).toRingHom.comp C)
      (algebraMap ℤ F)]
    have h1 := eval₂_uniqueAlgEquiv (f := μ) (φ := algebraMap ℤ F) (a := fun _ : Unit => algebraMap k F θ)
    rw [hp] at h1
    have h2 := MvPolynomial.hom_eval₂ μ (algebraMap ℤ k) (algebraMap k F) (fun _ => θ)
    have hθ : MvPolynomial.eval₂ (algebraMap ℤ k) (fun _ => θ) μ = 0 := h_step_41775
    rw [hθ, map_zero, RingHom.ext_int ((algebraMap k F).comp (algebraMap ℤ k)) (algebraMap ℤ F)] at h2
    exact h1.trans h2.symm
  have h := aux_sym_5102 g F (Fin 0) finZeroElim (algebraMap k F θ) _ hR aux_sym_8036 aux_sym_6647
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one, aux_sym_4157.ht] at h
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hpos] at h
  linarith

end AuxNs3019.AuxNs3294.AuxNs6300
