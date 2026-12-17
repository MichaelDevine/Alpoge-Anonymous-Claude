module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq38
public import Proofs.Derivation.DerivationKaehlerMvpoly12
public import Proofs.Derivation.DerivationKaehlerFinrankInjective
public import Proofs.Submodule.FinrankSubmoduleLinIndepEq3
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem2
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq11
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem alg_hom_of_mvpoly_matrix_lem {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_step_49849 : z o = 1) {ι : Type} [Fintype ι]
    (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (hxc : ∀ l, x (aux_sym_10735 l) = z l)
    (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021))
    (hwo : w (aux_sym_10735 o) = 1) (h_step_779 : ∀ i, aeval (fun l => w (aux_sym_10735 l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (h_step_24890 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, AuxNs1037 x w (h_step_24890 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_6692 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_step_20037 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, AuxNs1037 x w (Q i))
    (h_step_7095 : ∀ i j, ∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (h_step_11976 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, h_step_24890 j t * aux_sym_7259 ω o w aux_sym_10735 (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, h_step_24890 i t * MvPowerSeries.pderiv t (∑ t', h_step_24890 j t' * aux_sym_7259 ω o w aux_sym_10735 a t') = 0) :
    ω.AuxNs5216 fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := alg_hom_eq_lem_253 hw0 aux_sym_10735 h_step_10021 hcov h_step_9057 Φ h_step_6692
  obtain ⟨Θ, hΘ⟩ := derivation_mvpoly_eq_of_alg_hom_lem hx hw0 h_step_41654 hw aux_sym_10735 h_step_24890 hcU Φ h_step_20037 ψ hψ
  have h_step_26873 := sum_eq_of_derivation_mvpoly_lem_4 ω o hx hw0 h_step_41654 hw aux_sym_10735 C h_step_24890 hcU Φ h_step_6692 h_step_20037 ψ hψ
    Θ hΘ Q hQ h_step_7095 h_step_11976 P hP
  have h_step_16059 := kaehler_alg_hom_of_derivation_lem ω o hx hw0 h_step_41654 hw aux_sym_10735 h_step_24890 hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
        (ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_step_16059]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := linear_map_injective_of_derivation_sum_lem Θ h_step_26873
  have hfin := kaehler_finrank_eq_of_derivation_lem Θ h_step_26873 (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)) := by
    intro a j
    rw [LinearMap.pi_apply, h_step_16059, alg_hom_eq_of_mvpoly_sum_lem aux_sym_10735 h_step_24890 Φ h_step_6692 h_step_20037 ψ hψ
      ⟨_, sum_lem_79 (hcU j) fun t => aux_lem_16605 ω o hx hw0 h_step_41654 hw aux_sym_10735 a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have aux_sym_2720 := finrank_submodule_eq_of_linear_map_lem (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, intermediateFieldAlgHomDef_20 Φ w aux_sym_10735, inferInstance, inferInstance,
    fun l => ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩, by simp [h_step_49849],
    eq_of_alg_hom_lem_195 aux_sym_10735 o hwo Φ ψ, intermediate_field_eq_of_alg_hom_lem_2 aux_sym_10735 Φ ψ hψ,
    alg_hom_aeval_eq_zero_lem_2 aux_sym_10735 h_step_779 Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, aux_sym_2720.trans hfin.symm⟩
  exact alg_hom_eval_eq_zero_of_mvpoly_lem_2 hw0 aux_sym_10735 z o h_step_49849 hxc Φ h_step_6692 ψ hψ G hG

end AuxNs3019.AuxNs4389
