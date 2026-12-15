module

public import Proofs.ArtinGalois.MatrixLinearNs1798Rep

@[expose] public section

namespace ArtinDedekindLSeries.MatrixLinearNs1798

private theorem matrix_linear_iff_lem_930 {G : Type*} [Group G] (H : Subgroup G) (f : G → ℂ) :
    f ∈ matrixZmodDef_34 H ↔ ∀ h ∈ H, ∀ y, f (h * y) = f y :=
  Iff.rfl

private theorem sum_eq_lem_328 {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Y → Y) :
    LinearMap.trace ℂ (Y → ℂ) (LinearMap.funLeft ℂ ℂ σ) = ∑ y, if σ y = y then 1 else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.funLeft_apply, Pi.single_apply]

private theorem matrix_linear_eq_of_submodule_lem_82 {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (f p : X →ₗ[ℂ] X) (hf : ∀ x ∈ U, f x ∈ U)
    (hp : ∀ x, p x ∈ U) (hpU : ∀ x ∈ U, p x = x) :
    LinearMap.trace ℂ U (f.restrict hf) = LinearMap.trace ℂ X (f ∘ₗ p) := by
  have h1 : f.restrict hf = p.codRestrict U hp ∘ₗ f ∘ₗ U.subtype :=
    LinearMap.ext fun x => Subtype.ext (by simp [hpU _ (hf x x.2)])
  have h2 : f ∘ₗ p = (f ∘ₗ U.subtype) ∘ₗ p.codRestrict U hp :=
    LinearMap.ext fun x => by simp
  rw [h1, h2, LinearMap.trace_comp_comm']

private theorem sum_mem_lem_1882 {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G)
    [Fintype H] [DecidablePred (· ∈ H)] (c : G) :
    (∑ h : H, if (h : G) = c then (1 : ℂ) else 0) = if c ∈ H then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · exact Finset.sum_eq_zero fun h _ => if_neg fun (e : (h : G) = c) => hc (e ▸ h.2)


theorem matrix_linear_eq_lem_4146 {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    IsSubmoduleMemPred12 (matrixZmodDef_34 H) (repDef g) = combinatorics_graph_prop_lem_596 H (fun _ => 1) g := by
  classical
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hR : ∀ (u : G → ℂ) y, repDef g u y = u (y * g) := fun _ _ => rfl
  let p : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * x)
  have h_step_hyp_50512 : ∀ (u : G → ℂ) y, p u y = (Nat.card H : ℂ)⁻¹ * ∑ h : H, u (h * y) := by
    intro u y
    simp [p, LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  have hf : ∀ u ∈ matrixZmodDef_34 H, repDef g u ∈ matrixZmodDef_34 H := by
    intro u hu
    rw [matrix_linear_iff_lem_930] at hu ⊢
    intro h hh y
    rw [hR, hR, mul_assoc]
    exact hu h hh _
  have hp : ∀ u, p u ∈ matrixZmodDef_34 H := by
    intro u
    rw [matrix_linear_iff_lem_930]
    intro h' hh' y
    rw [h_step_hyp_50512, h_step_hyp_50512]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight (⟨h', hh'⟩ : H)) _ _ fun h => by simp [mul_assoc]
  have hpU : ∀ u ∈ matrixZmodDef_34 H, p u = u := by
    intro u hu
    rw [matrix_linear_iff_lem_930] at hu
    funext y
    rw [h_step_hyp_50512, Finset.sum_congr rfl fun (h : H) _ => hu h h.2 y, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hH]
  have hcomp : repDef g ∘ₗ p =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * (x * g)) := by
    refine LinearMap.ext fun u => funext fun y => ?_
    rw [LinearMap.comp_apply, hR, h_step_hyp_50512]
    simp [LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  unfold IsSubmoduleMemPred12
  rw [dif_pos hf, matrix_linear_eq_of_submodule_lem_82 _ _ p hf hp hpU, hcomp, map_smul, map_sum, smul_eq_mul,
    combinatorics_graph_prop_lem_596]
  congr 1
  simp_rw [sum_eq_lem_328]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  have hc : ∀ h : H, ((h : G) * (x * g) = x) ↔ ((h : G) = x * (x * g)⁻¹) :=
    fun h => eq_mul_inv_iff_mul_eq.symm
  have hxc : x * (x * g)⁻¹ = (x * g * x⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
  simp_rw [hc, sum_mem_lem_1882, hxc, H.inv_mem_iff]
  simp

end ArtinDedekindLSeries.MatrixLinearNs1798
