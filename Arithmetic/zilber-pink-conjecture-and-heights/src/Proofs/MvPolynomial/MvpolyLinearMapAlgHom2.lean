import Proofs.NumberField.NumberFieldPlaceMvpoly53
import Proofs.MvPolynomial.MvpolyPolyMatrixEq14

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391

namespace AuxNs5467

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem aux_lem_16064 (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.auxDef_7086 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.auxDef_7086 c t ϑ (π ∘ w) l := by
  rw [MvpolyPolyNs38.sum_eq_lem_62, MvpolyPolyNs38.sum_eq_lem_62 (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, MvpolyPolyNs38.eq_of_ring_hom_lem_106, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem of_mvpoly_linear_map_lem_3 (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.mvpolyAevalSumDef_11 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.aux_sym_271 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.aux_sym_271 c t ϑ l) :=
    funext fun l => MvpolyPolyNs38.aux_eq_lem_9564 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.aux_sym_271 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.aux_sym_271 c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.auxDef_7086 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.auxDef_7086 c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [aux_lem_16064, hw]
  rw [hA, MvpolyPolyNs38.aux_eq_lem_9564, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end AuxNs5467

theorem aux_lem_15446 : AuxNs5467 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => AuxNs5467.aux_lem_16064 𝒮 π c t ϑ w l, fun w h => AuxNs5467.of_mvpoly_linear_map_lem_3 𝒮 π ρ w h⟩

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
