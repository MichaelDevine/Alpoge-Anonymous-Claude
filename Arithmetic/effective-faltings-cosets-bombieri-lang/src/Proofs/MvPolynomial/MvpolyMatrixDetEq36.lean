module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.Derivation.DerivationMvpolyMatrix69

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

private theorem aeval_eq_of_mvpoly_ring_hom_lem_22 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

private theorem mvpoly_aeval_eq_lem_31 {F σ : Type*} [Field F] [CharZero F] (P : MvPolynomial σ ℚ) :
    aeval (X : σ → MvPolynomial σ F) P = map (algebraMap ℚ F) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

theorem aux_lem_17129 {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T ρ x) :
    ∃ w : ι → MvPowerSeries T F, (∀ l, MvPowerSeries.constantCoeff (w l) = x l) ∧
      (∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) ∧
      ∀ i ∉ T, aeval w (ρ i) = 0 := by
  classical
  obtain ⟨aux_sym_6647, hinj⟩ := hx
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let aux_sym_2971 : Fin (Fintype.card {i // i ∉ T}) ≃ {i // i ∉ T} := (Fintype.equivFin _).symm
  let e : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) ≃ ι :=
    (Equiv.sumCongr eT aux_sym_2971).trans (Equiv.sumCompl (· ∈ T))
  have h_step_14050 : ∀ s, e (Sum.inl s) = eT s := fun _ => rfl
  have heN : ∀ k, e (Sum.inr k) = aux_sym_2971 k := fun _ => rfl
  have h_step_31701 : ∀ t : T, e.symm t = Sum.inl (eT.symm t) := fun t =>
    e.symm_apply_eq.mpr (by rw [h_step_14050, Equiv.apply_symm_apply])
  let z : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) → F := x ∘ e
  have h_step_35465 : z ∘ e.symm = x := funext fun l => by simp [z]
  let f : Fin (Fintype.card {i // i ∉ T}) →
      MvPolynomial (Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) F :=
    fun j => rename e.symm (map (algebraMap ℤ F) (ρ (aux_sym_2971 j)))
  have heval : ∀ g : MvPolynomial ι ℤ,
      eval z (rename e.symm (map (algebraMap ℤ F) g)) = aeval x g := by
    intro g
    rw [eval_rename, h_step_35465, ← aeval_map_algebraMap F x g]
    rfl
  have hz : ∀ j, eval z (f j) = 0 := fun j => by rw [heval]; exact aux_sym_6647 _ (aux_sym_2971 j).2
  have hentry : ∀ j k,
      eval z (pderiv (Sum.inr k) (f j)) = aeval x (pderiv (aux_sym_2971 k : ι) (ρ (aux_sym_2971 j))) := by
    intro j k
    have hk : (Sum.inr k : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) = e.symm (aux_sym_2971 k) := by
      rw [← heN, Equiv.symm_apply_apply]
    simp only [f]
    rw [hk, pderiv_rename e.symm.injective, pderiv_map, heval]
  have aux_sym_6395 : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0 := by
    intro aux_sym_6395
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    let v : ι → F := fun l => if h : l ∈ T then 0 else u (aux_sym_2971.symm ⟨l, h⟩)
    have h_step_37996 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have h_step_50346 : ∀ s, v (eT s) = 0 := fun s => h_step_37996 _ (eT s).2
    have h_step_34398 : ∀ k, v (aux_sym_2971 k) = u k := fun k => by simp [v, (aux_sym_2971 k).2]
    have hsum : ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
      intro i hi
      have h := congrFun hu (aux_sym_2971.symm ⟨i, hi⟩)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [h_step_14050, heN, h_step_50346, h_step_34398, zero_mul, Finset.sum_const_zero, zero_add]
      simpa [Matrix.mulVec, dotProduct, hentry, mul_comm] using h
    exact hu0 (funext fun k => by rw [← h_step_34398, hinj v h_step_37996 hsum]; rfl)
  obtain ⟨φ, h_step_1004, hφ⟩ := alg_hom_aeval_eq_zero_of_mvpoly_lem_3 f z hz aux_sym_6395
  set a := Sum.elim
    (fun s => algebraMap F (MvPowerSeries (Fin T.card) F) (z (.inl s)) + MvPowerSeries.X s) φ
  have hconst : ∀ s, MvPowerSeries.constantCoeff (a s) = z s := by
    rintro (s | k)
    · simp [a, MvPowerSeries.algebraMap_apply]
    · simp [a, h_step_1004]
  let aux_sym_5447 := MvPowerSeries.renameEquiv F eT
  refine ⟨fun l => aux_sym_5447 (a (e.symm l)), fun l => ?_, fun t => ?_, fun i hi => ?_⟩
  · simp [aux_sym_5447, MvPowerSeries.constantCoeff_rename, hconst, z]
  · change aux_sym_5447 (a (e.symm t)) = _
    rw [h_step_31701]
    simp [aux_sym_5447, a, z, h_step_14050, MvPowerSeries.rename_X]
  · have h := hφ (aux_sym_2971.symm ⟨i, hi⟩)
    simp only [f, Equiv.apply_symm_apply, aeval_rename, aeval_map_algebraMap F] at h
    have h_step_20330 : aeval (fun l => aux_sym_5447 (a (e.symm l))) (ρ i) =
        aux_sym_5447.toRingHom (aeval (a ∘ e.symm) (ρ i)) :=
      (aeval_eq_of_mvpoly_ring_hom_lem_22 (R := ℤ) aux_sym_5447.toRingHom (fun r => by simp) _ _).symm
    rw [h_step_20330]
    exact (congrArg aux_sym_5447.toRingHom h).trans (map_zero _)

theorem localization_alg_hom_eq_zero_of_mvpoly_lem {ι F : Type} [Field F] [CharZero F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) :
    aux_sym_5167.V.aux_sym_7037.AuxNs3351 (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) x ∧
      (∀ i ∉ T,
        aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ
        (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) :=
    IsFractionRing.injective _ _
  have aux_sym_5060 : ∀ P : MvPolynomial ι ℤ,
      aeval (fun l => algebraMap _ K (w l)) P = algebraMap _ K (aeval w P) := fun P =>
    (aeval_eq_of_mvpoly_ring_hom_lem_22 (algebraMap _ K) (fun r => by simp) w P).symm
  refine ⟨fun P hP => ?_, fun i hi => by rw [aux_sym_5060, hw i hi, map_zero], ?_⟩
  ·
    have hP' : aeval (fun l => algebraMap _ K (w l)) P = 0 := by
      convert hP using 3 <;> exact Subsingleton.elim _ _
    rw [aux_sym_5060, map_eq_zero_iff _ hinj] at hP'
    have h := aeval_eq_of_mvpoly_ring_hom_lem_22 (R := ℤ)
      (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) (fun r => by simp) w P
    rw [hP', map_zero] at h
    rw [show (fun s => MvPowerSeries.constantCoeff (w s)) = x from funext hw0] at h
    convert h.symm using 3
  ·
    rw [algebraicIndependent_iff]
    intro P hP
    have h_step_26435 : aeval (fun t : T => algebraMap _ K (w t)) P =
        algebraMap _ K (aeval (fun t : T => w t) P) :=
      (aeval_eq_of_mvpoly_ring_hom_lem_22 (algebraMap _ K) (fun r => RingHom.map_rat_algebraMap _ r) _ P).symm
    rw [h_step_26435, map_eq_zero_iff _ hinj] at hP
    simp only [h_step_41654] at hP
    set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with h_step_49587
    have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
        aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
      rw [h_step_49587, aeval_eq_of_mvpoly_ring_hom_lem_22 _ (fun r => RingHom.map_rat_algebraMap _ r)]
      refine congrArg (fun g => aeval g P) (funext fun t => ?_)
      simp [MvPowerSeries.algebraMap_apply]
    rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
    have hshift := aeval_eq_of_mvpoly_ring_hom_lem_22 (R := ℚ)
      (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
      (fun r => RingHom.map_rat_algebraMap _ r) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
    rw [← h_step_49587, hQ, map_zero] at hshift
    have h_step_28034 : map (algebraMap ℚ F) P = 0 := by
      rw [← mvpoly_aeval_eq_lem_31]
      simpa [MvPolynomial.algebraMap_apply] using hshift.symm
    exact MvPolynomial.map_injective _ (algebraMap ℚ F).injective (h_step_28034.trans (map_zero _).symm)

end AuxNs3019.AuxNs4389
