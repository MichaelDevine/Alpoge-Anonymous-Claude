import Proofs.General.AuxLemmas912

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldMvpolyNs10
open AuxNs3968 AuxNs3968.AuxNs204

private def laurentRingHomDef_6 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem eq_of_laurent_ring_hom_lem_5 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    laurentRingHomDef_6 φ y = y.map φ := rfl

private theorem alg_hom_eq_lem_7 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [laurent_alg_hom_eq_lem_28, laurent_alg_hom_eq_lem_28]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem ring_hom_eq_of_laurent_lem {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem alg_hom_of_matrix_lem {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← eq_of_laurent_ring_hom_lem_5]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, eq_of_laurent_ring_hom_lem_5, alg_hom_eq_lem_7]

theorem of_laurent_ring_hom_lem_6 (aux_sym_1831 : AuxNs1996) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : AuxNs781 R}
    {X : Fin 3 → R⸨X⸩} (h : laurentCoeffFinsuppDef δ G X) (φ : R →+* R') :
    laurentCoeffFinsuppDef δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, aux_sym_4595, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply aux_sym_4595 L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((aux_sym_1831 δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem mvpoly_aeval_of_matrix_lem_3 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : AuxNs781 R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem laurent_alg_hom_mem_of_matrix_lem {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem laurent_ring_hom_ne_zero_of_eval_lem (aux_sym_1831 : AuxNs1996) (position : auxDef_171) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : AuxNs781 F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (aux_sym_4595 : mvpolyDef_82 G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : AuxNs781 F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), laurentCoeffFinsuppDef δ G₀ X₀ ∧ laurentDef_15 G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), aux_decl_46 (fun i => (X i).map φ) = aux_decl_46 (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ aux_decl_46 (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ aux_decl_46 (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have h_step_34820 : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, h_step_388, hpos⟩ := position δ F G x hG aux_sym_4595 hx hunit h_step_34820
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((aux_sym_1831 δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [h_step_388] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← h_step_388]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [laurent_alg_hom_eq_lem_5]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (alg_hom_of_matrix_lem φ M.1 X₀)
    rw [hX]
    have h_step_30622 := of_laurent_ring_hom_lem_6 aux_sym_1831 hpos φ
    obtain ⟨h_step_4321, h_step_36039⟩ := h_step_30622.2.2.2.2.2
    rw [mvpoly_aeval_of_matrix_lem_3] at h_step_36039 h_step_30622
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have aux_sym_4336 : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((aux_sym_1831 δ E _ h_step_30622.1).2 _ _ h_step_4321 h_step_36039).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) aux_sym_4336).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [alg_hom_of_matrix_lem φ M.1 X₀ i]
    exact laurent_alg_hom_mem_of_matrix_lem (aux_decl_46 fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem ring_hom_eq_of_laurent_local_ring_lem (aux_sym_1831 : AuxNs1996) (aux_sym_430 : AuxNs5932) (aux_sym_1488 : laurentDef_4)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : AuxNs781 O} {X₀ : Fin 3 → O⸨X⸩}
    (h : laurentCoeffFinsuppDef δ G₀ X₀) :
    ∃ D : AuxStruct209 O (aux_sym_2928 δ), D.AuxNs91 ∧ D.AuxNs1743 (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = aux_decl_46 fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, h_step_35653⟩ := aux_sym_430 δ O G₀ X₀ h
  refine ⟨D, hD, ?_, h_step_35653⟩
  intro L _ _ ρ
  rw [h_step_35653 L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (aux_sym_1488 δ L _ _ (of_laurent_ring_hom_lem_6 aux_sym_1831 h ρ)).1 ‹_›

theorem of_laurent_lem_3 (cells : AuxNs66) (aux_sym_1831 : AuxNs1996) (aux_sym_430 : AuxNs5932)
    (aux_sym_1488 : laurentDef_4) (aux_sym_2370 : AuxNs495) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : AuxNs781 F} {X₀ : Fin 3 → F⸨X⸩} (h : laurentCoeffFinsuppDef δ G₀ X₀) : IsPointedCurve2 (aux_sym_2928 δ) (aux_decl_46 X₀) := by
  obtain ⟨D, hD, hdisc, h_step_35653⟩ := ring_hom_eq_of_laurent_local_ring_lem aux_sym_1831 aux_sym_430 aux_sym_1488 h
  have aux_sym_8526 : D.map (RingHom.id F) = D := by
    cases D
    simp only [AuxStruct209.map, ring_hom_eq_of_laurent_lem]
  have h_step_21353 : D.ring = aux_decl_46 X₀ := by
    have := h_step_35653 F (RingHom.id F)
    simpa only [aux_sym_8526, ring_hom_eq_of_laurent_lem] using this
  have hg : 0 < aux_sym_2928 δ := by
    unfold aux_sym_2928
    exact Nat.choose_pos (by omega)
  have h_step_41736 : IsUnit (small (aux_sym_2928 δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have aux_sym_4595 := aux_sym_2370 F (aux_sym_2928 δ) D hg h_step_41736 hD hdisc
  rw [h_step_21353] at aux_sym_4595
  obtain ⟨h_step_26621, aux_sym_3898, -⟩ := (cells.aux_sym_10313.aux_sym_9094 F (aux_sym_2928 δ) (aux_decl_46 X₀)).2 D hD h_step_21353
  exact ⟨aux_sym_4595, h_step_26621, aux_sym_3898⟩

end aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldMvpolyNs10
