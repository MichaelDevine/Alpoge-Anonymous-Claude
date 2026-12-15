module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.PolynomialRings.GeneratedCotangentTaylorMvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_686 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

private theorem mvpoly_poly_eq_lem_590 {F σ : Type*} [Field F] [CharZero F] (P : MvPolynomial σ ℚ) :
    aeval (X : σ → MvPolynomial σ F) P = map (algebraMap ℚ F) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ x) :
    ∃ w : ι → MvPowerSeries T F, (∀ l, MvPowerSeries.constantCoeff (w l) = x l) ∧
      (∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) ∧
      ∀ i ∉ T, aeval w (ρ i) = 0 := by
  classical
  obtain ⟨witt_subspace_eq_zero_lem_174, hinj⟩ := hx
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let coreArithmeticDef_782 : Fin (Fintype.card {i // i ∉ T}) ≃ {i // i ∉ T} := (Fintype.equivFin _).symm
  let e : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) ≃ ι :=
    (Equiv.sumCongr eT coreArithmeticDef_782).trans (Equiv.sumCompl (· ∈ T))
  have h_ideal_eq_hyp_18 : ∀ s, e (Sum.inl s) = eT s := fun _ => rfl
  have heN : ∀ k, e (Sum.inr k) = coreArithmeticDef_782 k := fun _ => rfl
  have h_step_hyp_35932 : ∀ t : T, e.symm t = Sum.inl (eT.symm t) := fun t =>
    e.symm_apply_eq.mpr (by rw [h_ideal_eq_hyp_18, Equiv.apply_symm_apply])
  let z : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) → F := x ∘ e
  have h_step_hyp_40174 : z ∘ e.symm = x := funext fun l => by simp [z]
  let f : Fin (Fintype.card {i // i ∉ T}) →
      MvPolynomial (Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) F :=
    fun j => rename e.symm (map (algebraMap ℤ F) (ρ (coreArithmeticDef_782 j)))
  have heval : ∀ g : MvPolynomial ι ℤ,
      eval z (rename e.symm (map (algebraMap ℤ F) g)) = aeval x g := by
    intro g
    rw [eval_rename, h_step_hyp_40174, ← aeval_map_algebraMap F x g]
    rfl
  have hz : ∀ j, eval z (f j) = 0 := fun j => by rw [heval]; exact witt_subspace_eq_zero_lem_174 _ (coreArithmeticDef_782 j).2
  have hentry : ∀ j k,
      eval z (pderiv (Sum.inr k) (f j)) = aeval x (pderiv (coreArithmeticDef_782 k : ι) (ρ (coreArithmeticDef_782 j))) := by
    intro j k
    have hk : (Sum.inr k : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) = e.symm (coreArithmeticDef_782 k) := by
      rw [← heN, Equiv.symm_apply_apply]
    simp only [f]
    rw [hk, pderiv_rename e.symm.injective, pderiv_map, heval]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0 := by
    intro diff_det_eq_of_matrix_lem_6
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    let v : ι → F := fun l => if h : l ∈ T then 0 else u (coreArithmeticDef_782.symm ⟨l, h⟩)
    have h_step_hyp_43026 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have h_step_hyp_56878 : ∀ s, v (eT s) = 0 := fun s => h_step_hyp_43026 _ (eT s).2
    have h_step_hyp_38936 : ∀ k, v (coreArithmeticDef_782 k) = u k := fun k => by simp [v, (coreArithmeticDef_782 k).2]
    have hsum : ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
      intro i hi
      have h := congrFun hu (coreArithmeticDef_782.symm ⟨i, hi⟩)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [h_ideal_eq_hyp_18, heN, h_step_hyp_56878, h_step_hyp_38936, zero_mul, Finset.sum_const_zero, zero_add]
      simpa [Matrix.mulVec, dotProduct, hentry, mul_comm] using h
    exact hu0 (funext fun k => by rw [← h_step_hyp_38936, hinj v h_step_hyp_43026 hsum]; rfl)
  obtain ⟨φ, h_ne_zero_hyp_34, hφ⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_892 f z hz diff_det_eq_of_matrix_lem_6
  set a := Sum.elim
    (fun s => algebraMap F (MvPowerSeries (Fin T.card) F) (z (.inl s)) + MvPowerSeries.X s) φ
  have hconst : ∀ s, MvPowerSeries.constantCoeff (a s) = z s := by
    rintro (s | k)
    · simp [a, MvPowerSeries.algebraMap_apply]
    · simp [a, h_ne_zero_hyp_34]
  let zmodDef_198 := MvPowerSeries.renameEquiv F eT
  refine ⟨fun l => zmodDef_198 (a (e.symm l)), fun l => ?_, fun t => ?_, fun i hi => ?_⟩
  · simp [zmodDef_198, MvPowerSeries.constantCoeff_rename, hconst, z]
  · change zmodDef_198 (a (e.symm t)) = _
    rw [h_step_hyp_35932]
    simp [zmodDef_198, a, z, h_ideal_eq_hyp_18, MvPowerSeries.rename_X]
  · have h := hφ (coreArithmeticDef_782.symm ⟨i, hi⟩)
    simp only [f, Equiv.apply_symm_apply, aeval_rename, aeval_map_algebraMap F] at h
    have h_step_hyp_22956 : aeval (fun l => zmodDef_198 (a (e.symm l))) (ρ i) =
        zmodDef_198.toRingHom (aeval (a ∘ e.symm) (ρ i)) :=
      (polynomial_rings_eq_of_mvpoly_poly_lem_686 (R := ℤ) zmodDef_198.toRingHom (fun r => by simp) _ _).symm
    rw [h_step_hyp_22956]
    exact (congrArg zmodDef_198.toRingHom h).trans (map_zero _)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_328 {ι F : Type} [Field F] [CharZero F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) :
    Arithmetic2.V.EffectiveForm.Specialises (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) x ∧
      (∀ i ∉ T,
        aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ
        (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) :=
    IsFractionRing.injective _ _
  have mvpoly_poly_coeff_eq_lem_106 : ∀ P : MvPolynomial ι ℤ,
      aeval (fun l => algebraMap _ K (w l)) P = algebraMap _ K (aeval w P) := fun P =>
    (polynomial_rings_eq_of_mvpoly_poly_lem_686 (algebraMap _ K) (fun r => by simp) w P).symm
  refine ⟨fun P hP => ?_, fun i hi => by rw [mvpoly_poly_coeff_eq_lem_106, hw i hi, map_zero], ?_⟩
  ·
    have hP' : aeval (fun l => algebraMap _ K (w l)) P = 0 := by
      convert hP using 3 <;> exact Subsingleton.elim _ _
    rw [mvpoly_poly_coeff_eq_lem_106, map_eq_zero_iff _ hinj] at hP'
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_686 (R := ℤ)
      (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) (fun r => by simp) w P
    rw [hP', map_zero] at h
    rw [show (fun s => MvPowerSeries.constantCoeff (w s)) = x from funext hw0] at h
    convert h.symm using 3
  ·
    rw [algebraicIndependent_iff]
    intro P hP
    have h_step_hyp_29946 : aeval (fun t : T => algebraMap _ K (w t)) P =
        algebraMap _ K (aeval (fun t : T => w t) P) :=
      (polynomial_rings_eq_of_mvpoly_poly_lem_686 (algebraMap _ K) (fun r => RingHom.map_rat_algebraMap _ r) _ P).symm
    rw [h_step_hyp_29946, map_eq_zero_iff _ hinj] at hP
    simp only [h_mem_hyp_3222] at hP
    set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with h_step_hyp_55996
    have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
        aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
      rw [h_step_hyp_55996, polynomial_rings_eq_of_mvpoly_poly_lem_686 _ (fun r => RingHom.map_rat_algebraMap _ r)]
      refine congrArg (fun g => aeval g P) (funext fun t => ?_)
      simp [MvPowerSeries.algebraMap_apply]
    rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
    have hshift := polynomial_rings_eq_of_mvpoly_poly_lem_686 (R := ℚ)
      (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
      (fun r => RingHom.map_rat_algebraMap _ r) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
    rw [← h_step_hyp_55996, hQ, map_zero] at hshift
    have h_step_hyp_31788 : map (algebraMap ℚ F) P = 0 := by
      rw [← mvpoly_poly_eq_lem_590]
      simpa [MvPolynomial.algebraMap_apply] using hshift.symm
    exact MvPolynomial.map_injective _ (algebraMap ℚ F).injective (h_step_hyp_31788.trans (map_zero _).symm)

end Corollaries.GeneratedCotangent
