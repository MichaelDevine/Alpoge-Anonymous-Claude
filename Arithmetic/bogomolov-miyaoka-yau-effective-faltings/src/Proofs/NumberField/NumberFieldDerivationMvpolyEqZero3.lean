module
public import Proofs.NumberField.NumberFieldDerivationMvpolyEqZero4
public import Proofs.NumberField.NumberFieldMvpolyMatrixNeZero8
public import Proofs.NumberField.NumberFieldDerivationMvpolyEqZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem derivation_mvpoly_eq_zero_of_number_field_lem_3 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (o : Fin (r + 1)) (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (aux_sym_4336 : ∀ a s, e (Z.aux_sym_198 ω a (Z.D s)) = algebraMap _ _ (aux_sym_7259 ω o w aux_sym_10735 a (ν s)))
    (h_step_28292 : ∀ I, e (Z.aux_sym_177 ω I₀ I) = algebraMap _ _ (auxDef_1660 ω o w aux_sym_10735 ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_3 ω o w aux_sym_10735 ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (aux_sym_5181 : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.aux_sym_177 ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.aux_sym_177 ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (auxDef_1660 ω o w aux_sym_10735 ν I₀ (R i))).det ≠ 0) :
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (h_step_24890 : Fin d → T → MvPowerSeries T F),
      (∀ j t, AuxNs1037 x w (h_step_24890 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.aux_sym_177 ω I₀ I) = 0) ∧
      ∀ i j, Z.aux_sym_198 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', aux_sym_3836, h_step_8070, hV', h_step_37389, h_step_20736, hδ⟩ := derivation_mvpoly_eq_zero_of_number_field_lem_2 ω o Z T aux_sym_6104 x hx w hw0 h_step_41654 hw
    aux_sym_10735 e ν h_step_3931 I₀ aux_sym_4336 h_step_28292 h₀ R C aux_sym_5181 hμ
  obtain ⟨P, hP⟩ := det_ne_zero_lem_39
    (fun a t => MvPowerSeries.constantCoeff (aux_sym_7259 ω o w aux_sym_10735 a t)) I₀ ν
    (by rw [matrixDetDef_3, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (aux_sym_3836 j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, derivation_mvpoly_eq_zero_of_number_field_lem ω o Z T aux_sym_6104 x hx w hw0 h_step_41654 hw aux_sym_10735 e I₀ V' aux_sym_3836 h_step_8070 hV' h_step_37389
    h_step_20736 P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end AuxNs3019.AuxNs4389
