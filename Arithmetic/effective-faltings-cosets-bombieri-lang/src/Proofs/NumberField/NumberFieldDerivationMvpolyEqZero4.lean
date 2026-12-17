module
public import Proofs.NumberField.NumberFieldMvpolyMatrix75
public import Proofs.Matrix.MatrixDetRingHomEqZero4
public import Proofs.NumberField.NumberFieldMvpolyMatrixMem
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq7


@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem derivation_mvpoly_eq_zero_of_number_field_lem_2 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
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
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (aux_sym_3836 : Fin d → T → MvPowerSeries T F),
      (∀ j t, AuxNs1037 x w (aux_sym_3836 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, aux_sym_3836 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.aux_sym_198 ω a (V' j)) =
        algebraMap _ _ (∑ t, aux_sym_3836 j t * aux_sym_7259 ω o w aux_sym_10735 a t)) ∧
      (∀ j I, V' j (Z.aux_sym_177 ω I₀ I) = 0) ∧
      ∀ j j', aux_sym_3836 j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.aux_sym_177 ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (auxDef_1660 ω o w aux_sym_10735 ν I₀ (R i))
  have h_step_32240 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => h_step_3931 _ _ _ (h_step_28292 _)
  have h_step_865 : ∀ i b, AuxNs1037 x w (M i b) := fun i b =>
    AuxNs1037.aux_decl_121 hx hw0 h_step_41654 hw (aux_lem_8420 ω o hx hw0 h_step_41654 hw aux_sym_10735 ν I₀ (R i) h₀) _
  let aux_sym_3033 : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let aux_sym_9774 : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have h_step_15671 : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (aux_sym_3033 i j) = algebraMap _ _ (aux_sym_9774 i j) :=
    fun i j => h_step_32240 i (.inl j)
  have h_step_6072 : MvPowerSeries.constantCoeff aux_sym_9774.det ≠ 0 := hμ
  have h_step_28369 : IsUnit aux_sym_9774.det := det_lem_14 h_step_6072
  have h_step_40594 : aux_sym_3033.det ≠ 0 := det_ne_zero_of_alg_hom_lem _ h_step_15671 h_step_28369
  have hinv : ∀ i j, e (aux_sym_3033⁻¹ i j) = algebraMap _ _ (aux_sym_9774⁻¹ i j) :=
    alg_hom_eq_of_det_lem _ h_step_15671 h_step_28369
  have h_step_26457 : ∀ i j, AuxNs1037 x w (aux_sym_9774⁻¹ i j) :=
    AuxNs1037.of_det_lem hw0 (fun i j => h_step_865 i (.inl j)) h_step_6072
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(aux_sym_3033⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(aux_sym_9774⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, h_step_32240]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have h_step_51808 : ∀ (p : Prop) [Decidable p],
      AuxNs1037 x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using alg_hom_lem_211 (x := x) (w := w) (if p then 1 else 0)
  have h_step_602 : ∀ j b, AuxNs1037 x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (AuxNs1037.aux_sym_39 _ fun l _ => (h_step_26457 i l).mul (h_step_865 l (.inr j))).aux_sym_191
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using h_step_51808 _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let aux_sym_3836 : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', aux_sym_3836, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact AuxNs1037.aux_sym_39 _ fun b _ => (h_step_602 j b).mul (h_step_51808 _)
  · intro j y Y hy
    exact mvpoly_alg_hom_of_derivation_lem_2 Z (fun b y Y hy => mvpoly_alg_hom_eq_lem_11 Z h_step_3931 (C b) hy) (hvU j) hy
  · intro j a
    exact alg_hom_sum_of_derivation_lem_3 Z ω (fun b a => alg_hom_sum_eq_lem_5 Z ω aux_sym_4336 a (C b)) (hvU j) a
  · intro j
    refine aux_sym_5181 (V' j) fun i => ?_
    have h := congrFun (matrix_eq_zero_of_det_lem A h_step_40594 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [aux_sym_3836, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end AuxNs3019.AuxNs4389
