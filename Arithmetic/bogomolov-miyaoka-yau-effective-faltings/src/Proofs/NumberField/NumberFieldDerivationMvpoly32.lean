module
public import Proofs.Derivation.DerivationMvpolyAlgHom8
public import Proofs.NumberField.NumberFieldMvpolyLocalizationEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField MvPolynomial

def mvpolyFinsetDef_14 {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem aeval_of_mvpoly_lem_23 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_lem_18 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [aeval_of_mvpoly_lem_23]
  simp only [hw0]

theorem eq_of_alg_hom_finset_lem_6 {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    mvpolyFinsetDef_14 w s t = if s = t then 1 else 0 := by
  rw [mvpolyFinsetDef_14, h_step_41654 t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem mvpoly_aeval_eq_zero_of_finset_lem_2 {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, mvpolyFinsetDef_14 w s j * aeval x (pderiv j (aux_sym_6104 i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [AuxNs5524.mvpoly_aeval_lem_20, map_zero, map_sum, map_mul, aeval_lem_18 x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem aeval_eq_of_mvpoly_finset_lem {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (aux_sym_4818 N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w aux_sym_4818 * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x aux_sym_4818 * mvpolyFinsetDef_14 w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, aeval_lem_18 x w hw0, aeval_lem_18 x w hw0] at h'

theorem of_number_field_mvpoly_lem_10 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_step_49849 : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (aux_sym_10735 : Fin (r + 1) → ι) (hxc : ∀ l, x (aux_sym_10735 l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : AuxNs455 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    aux_sym_5167.AuxNs3151.AuxNs332 ρ z (fun l => mvpolyFinsetDef_14 w s (aux_sym_10735 l)) := by
  have aux_sym_6647 : ∀ i, aeval (fun l => w (aux_sym_10735 l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← alg_hom_aeval_eq_of_number_field_lem Z e (fun l => w (aux_sym_10735 l)) h_step_36913, h_step_3592, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (aux_sym_10735 l)) p) = aeval z p := fun p => by
    rw [aeval_of_mvpoly_lem_23]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [h_step_49849] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, aux_sym_6647, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (aux_sym_6647 i)
    simp only [AuxNs5524.mvpoly_aeval_lem_20, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end AuxNs3019.AuxNs4389.AuxNs5524
