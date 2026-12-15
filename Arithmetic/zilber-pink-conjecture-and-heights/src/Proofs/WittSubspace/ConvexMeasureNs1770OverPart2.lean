module

public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Over
variable {Z Z' : Type} {L : Z → ConvexMeasureCellNs8 M} {L' : Z' → ConvexMeasureCellNs8 M} {φ φ' : TensorLiouvilleTellNs M}

def Over (L : Z → ConvexMeasureCellNs8 M) (φ : TensorLiouvilleTellNs M) : Prop := ∀ ψ, (∀ z, (L z).ConvexMeasureCellNs6 ψ) → Commute ψ φ

theorem Over.polynomial_rings_eq_lem_74 (z : Z) (f : ℝ → K) : Over L ((L z).polynomial_rings_eq_lem_74 f) := fun _ hψ => (hψ z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ =>
  (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ =>
  (h ψ hψ).units_inv_right
theorem Over.witt_subspace_prop_lem_6 (keep : ∀ z z', (L z).WittSubspacePointsNs4 (L' z').up ∧ (L z).WittSubspacePointsNs4 (L' z').deriv_norm_integral_le_lem_2)
    (h : Over L φ) (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (keep z z').1 (keep z z').2 f
end Over

section ConvexMeasureNs1594
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → ConvexMeasureCellNs8 M} {c c' : ℝ}

theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceOverNs.over (u : WittSubspaceOverNs L D c) (ξ : WittVector p K) :
    Over L (u.U ξ).1 := fun ψ hψ => (u.polynomialRingsDef_124 ψ hψ).1 ξ
theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceOverNs.witt_subspace_prop_of_witt_lem_86 (u : WittSubspaceOverNs L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).ConvexMeasureShiftNs2 T) : Stab (u.U ξ).1 T := ((u.artin_galois_exists_of_submodule_lem T h).1 ξ).1
theorem _root_.PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceOverNs.witt_subspace_prop_of_witt_lem_92 (u : WittSubspaceOverNs L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).ConvexMeasureShiftNs2 T) : Stab (u.U ξ)⁻¹.1 T := ((u.artin_galois_exists_of_submodule_lem T h).1 ξ).2
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceOverNs.mono (u : WittSubspaceOverNs L D c) (h : c ≤ c') : WittSubspaceOverNs L D c' :=
  { u with
    IsAbsPropPred42 := fun ξ ε => (u.IsAbsPropPred42 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end ConvexMeasureNs1594

theorem convex_measure_eq_lem_6500 {φ e : TensorLiouvilleTellNs M} (he : e * e = e) (h : Stab φ (IsSubmoduleAbsExistsPred2 e))
    (h' : Stab φ (IsSubmoduleAbsExistsPred2 (1 - e))) :
    Commute φ e := by
  have matrix_linear_eq_zero_lem_1192 : (1 - e) * (1 - e) = 1 - e := by noncomm_ring; rw [he]; abel
  have h1 := (convex_measure_iff_lem_86 he).1 ((convex_measure_le_lem_2714 φ e).trans_le h)
  have h2 := (convex_measure_iff_lem_86 matrix_linear_eq_zero_lem_1192).1 ((convex_measure_le_lem_2714 φ _).trans_le h')
  have key : e * φ - e * (φ * e) = 0 := by
    rw [← neg_eq_zero, ← sub_eq_zero.2 h2]; noncomm_ring
  exact ((sub_eq_zero.1 key).trans h1).symm
section Prod
variable {σ : Type}

theorem witt_subspace_eq_lem_2274 {A : Type} [Monoid A] {f g : σ → A}
    (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) :
    (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (g b) (l.map f).prod :=
      Commute.list_prod_right _ _ (List.forall_mem_map.2 fun β hβ => h b β fun e => hb (e ▸ hβ))
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc, hc.left_comm]
theorem witt_subspace_prop_lem_760 {f : σ → TensorLiouvilleTellNs M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact Stab.mvpoly_poly_eq_lem S
  | cons b l ih => simpa only [List.map_cons, List.prod_cons] using (h b).mul ih
theorem witt_subspace_prop_lem_958 {f : σ → TensorLiouvilleTellNs M} {x : M.F} {c : ℝ} (h : ∀ β, HasHasseSchmidtDerivationKernel (f β) x x c)
    (l : List σ) :
    HasHasseSchmidtDerivationKernel (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => Stab.mvpoly_poly_eq_lem (x.step a)
  | cons b l ih =>
    simpa [add_mul, add_comm] using (h b).mul ih
variable [Fintype σ]

def wittSubspaceDef_898 {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem witt_subspace_ne_lem_14 {A : Type} [Monoid A] : wittSubspaceDef_898 (fun _ : σ => (1 : A)) = 1 := by
  simp [wittSubspaceDef_898]
variable {Z : σ → Type} {L : ∀ β, Z β → ConvexMeasureCellNs8 M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).WittSubspacePointsNs4 (L β' z').up ∧ (L β z).WittSubspacePointsNs4 (L β' z').deriv_norm_integral_le_lem_2)
include keep

theorem witt_subspace_eq_lem_100 {f g : σ → TensorLiouvilleTellNs M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    wittSubspaceDef_898 f * wittSubspaceDef_898 g = wittSubspaceDef_898 fun β => f β * g β :=
  (witt_subspace_eq_lem_2274 (fun β β' coeff_ne_zero_of_val_lem => Over.witt_subspace_prop_lem_6 (keep β β' coeff_ne_zero_of_val_lem) (hg β) (hf β'))
    (Finset.nodup_toList _)).symm
def wittSubspaceDef_822 (u : σ → (TensorLiouvilleTellNs M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (TensorLiouvilleTellNs M)ˣ where
  val := wittSubspaceDef_898 fun β => (u β).1
  inv := wittSubspaceDef_898 fun β => (u β)⁻¹.1
  val_inv := by simp only [witt_subspace_eq_lem_100 keep hu fun β => (hu β).core_arithmetic_eq_lem_90, Units.mul_inv, witt_subspace_ne_lem_14]
  inv_val := by simp only [witt_subspace_eq_lem_100 keep (fun β => (hu β).core_arithmetic_eq_lem_90) hu, Units.inv_mul, witt_subspace_ne_lem_14]
end Prod

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
