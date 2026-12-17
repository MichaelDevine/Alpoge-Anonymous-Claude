import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.MvPolynomial.MvpolyMatrixDetIff4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Z.aux_sym_1601
open Matrix MvPolynomial Filter Topology aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832 (AuxNs6773)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem aux_lem_7174 (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem aux_sym_5142 : AuxNs6773 K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [aux_lem_7174] using h _ (aux_sym_2832.aux_sym_10200.aux_iff_lem_10.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := aux_sym_2832.aux_sym_10200.aux_iff_lem_10.1 hP
    simpa only [aux_lem_7174] using h Q
theorem aux_lem_20678 (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : AuxNs6773 K 𝒰 x ξ)
include h
theorem aux_lem_8187 (π : κ' → κ) : AuxNs6773 K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := aux_sym_5142.2 fun Q => by
  simpa only [aeval_rename] using aux_sym_5142.1 h (rename π Q)
theorem aux_lem_31898 (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((aux_lem_20678 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((aux_sym_5142.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem aux_lem_14744 (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((aux_lem_20678 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((aux_sym_5142.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem prod_lem_103 (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := aux_sym_5142.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem of_eventually_filter_lem_10 (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : AuxNs6773 K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end aux_sym_6671.Z.aux_sym_1601
