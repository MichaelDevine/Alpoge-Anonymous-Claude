module
public import Proofs.NumberField.NumberFieldMvpolyMatrix75
public import Proofs.Derivation.DerivationMvpolyMatrixEqZero4
public import Proofs.Matrix.MatrixDetFinrankEq14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {aux_sym_6104 : ι → MvPolynomial ι ℤ} {x : ι → F}
  {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

private theorem intermediate_field_eq_lem_23 {E L : Type} [Field E] [Field L] [Algebra E L]
    (S : Set L) :
    IntermediateField.adjoin E (((↑) : IntermediateField.adjoin E S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  exact fun s hs => ⟨⟨s, IntermediateField.subset_adjoin E S hs⟩, rfl⟩

theorem sum_eq_of_derivation_mvpoly_lem_4 [CharZero F] (ω : AuxNs2798 ρ) (o : Fin (r + 1))
    (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (h_step_24890 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, AuxNs1037 x w (h_step_24890 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_6692 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_step_20037 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (hψ : ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f))
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_lem_79 (hcU j) fun t =>
        (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, AuxNs1037 x w (Q i))
    (h_step_7095 : ∀ i j, ∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (h_step_11976 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, h_step_24890 j t * aux_sym_7259 ω o w aux_sym_10735 (P i) t = if i = j then 1 else 0)
    (D : Derivation (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)) :
    ∃ a : Fin d → intermediateFieldAlgHomDef_20 Φ w aux_sym_10735, ∀ m, D m = ∑ j, a j * Θ j m := by
  classical
  let A : Matrix (Fin c) T (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) := Matrix.of fun i t =>
    ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).aux_decl_121 hx hw0 h_step_41654 hw t⟩
  let u : Fin d → T → intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := fun j t => ψ ⟨h_step_24890 j t, hcU j t⟩
  let B : Matrix (Fin d) T (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) := Matrix.of fun i t =>
    ψ ⟨aux_sym_7259 ω o w aux_sym_10735 (P i) t, aux_lem_16605 ω o hx hw0 h_step_41654 hw aux_sym_10735 (P i) t⟩
  let y : T → intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := fun t => D (ψ ⟨w t, aux_lem_30403 (t : ι)⟩)
  have h_step_18482 := eq_of_derivation_mvpoly_lem_6 hx hw0 h_step_41654 hw aux_sym_10735 h_step_24890 hcU Φ ψ Θ hΘ
  have hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0 :=
    mvpoly_matrix_ne_zero_of_alg_hom_lem hx hw0 h_step_41654 hw aux_sym_10735 Φ ψ C Q hQ h_step_11976
  have hu : ∀ j, A.mulVec (u j) = 0 := by
    intro j
    funext i
    have h := mvpoly_sum_eq_zero_of_derivation_lem hx hw0 h_step_41654 hw aux_sym_10735 h_step_24890 Φ h_step_6692 h_step_20037 ψ hψ Q hQ h_step_7095 (Θ j) i
    simp only [h_step_18482] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, u, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ i j, (B.mulVec (u j)) i = if i = j then 1 else 0 := by
    intro i j
    have e : (∑ t, (⟨aux_sym_7259 ω o w aux_sym_10735 (P i) t,
        aux_lem_16605 ω o hx hw0 h_step_41654 hw aux_sym_10735 (P i) t⟩ : subalgebraDef_28 x w) *
        ⟨h_step_24890 j t, hcU j t⟩) = if i = j then 1 else 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, hP i j]
      split_ifs <;> simp
    have e' := congrArg ψ e
    simp only [map_sum, map_mul] at e'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B, u]
    rw [e']
    split_ifs <;> simp
  have hy : A.mulVec y = 0 := by
    funext i
    have h := mvpoly_sum_eq_zero_of_derivation_lem hx hw0 h_step_41654 hw aux_sym_10735 h_step_24890 Φ h_step_6692 h_step_20037 ψ hψ Q hQ h_step_7095 D i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, y, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have h_step_42552 := sum_eq_of_matrix_det_lem_5 C A hA u hu B hB hy
  refine ⟨B.mulVec y, ?_⟩
  set a := B.mulVec y
  let D' : Derivation (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) :=
    Derivation.mk'
      { toFun := fun m => ∑ j, a j * Θ j m
        map_add' := fun m m' => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun e m => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [(Θ j).map_smul, mul_smul_comm] }
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hD' : ∀ m, D' m = ∑ j, a j * Θ j m := fun m => rfl
  have h_step_40667 : ∀ t : T,
      D (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) = D' (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) := by
    intro t
    rw [hD']
    have h := congrFun h_step_42552 t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [h_step_18482]
    exact h
  have hreg : ∀ f, D (ψ f) = D' (ψ f) := by
    intro f
    have h1 : D (ψ f) = ∑ t : T, D (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩ :=
      sum_eq_of_derivation_alg_hom_lem_2 hx hw0 h_step_41654 hw ψ (D.restrictScalars F) f
    have h2 : D' (ψ f) = ∑ t : T, D' (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩ :=
      sum_eq_of_derivation_alg_hom_lem_2 hx hw0 h_step_41654 hw ψ (D'.restrictScalars F) f
    rw [h1, h2]
    simp only [h_step_40667]
  have h_step_3639 : D = D' := by
    refine eq_of_intermediate_field_derivation_lem_7 (intermediate_field_eq_lem_23 _) ?_
    rintro s ⟨l, hl⟩
    have hs : s = ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩ := Subtype.ext (by rw [hψ]; exact hl.symm)
    rw [hs]
    exact hreg _
  intro m
  rw [← hD', ← h_step_3639]

end AuxNs3019.AuxNs4389
