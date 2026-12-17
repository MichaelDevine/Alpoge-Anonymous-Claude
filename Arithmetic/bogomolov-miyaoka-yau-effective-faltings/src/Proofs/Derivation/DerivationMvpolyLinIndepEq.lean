module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule8
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs554
open MvPolynomial

theorem sum_eq_of_lin_indep_lem {k : Type} [Field k] {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) :
    ∃ lam : Fin g → Fin n → k, ∀ i j, ∑ a, e i a * lam a j = if i = j then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc) i
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun a j => g' (Pi.single a 1) j, fun i j => ?_⟩
  have h1 : e i = ∑ a, e i a • (Pi.single a (1 : k) : Fin g → k) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : e i = f (Pi.single i 1) := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have h3 : g' (e i) = Pi.single i 1 := by
    rw [h2, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  have h4 : ∑ a, e i a * g' (Pi.single a 1) j = g' (e i) j := by
    conv_rhs => rw [h1]
    simp [map_sum, map_smul, Finset.sum_apply]
  rw [h4, h3, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ζ : Fin (r + 1) → K}

theorem aeval_sum_eq_of_derivation_lem_9 (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ζ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_step_30632 : ζ b ≠ 0) (d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    (D : Derivation k K K) (l : Fin (r + 1)) :
    D (ζ l / ζ b) = ∑ a, ω.aux_sym_42 a b (fun m => ζ m / ζ b) D * aeval (fun m => ζ m / ζ b) (d a l) := by
  classical
  set ζ' : Fin (r + 1) → K := fun m => ζ m / ζ b with hζ'
  have aux_sym_4595 : ζ' = (ζ b)⁻¹ • ζ := funext fun m => by simp [ζ', div_eq_inv_mul]
  have h_step_715 : ω.auxDef_5983 b ζ' := by
    refine ⟨hb, by simp [ζ', h_step_30632], fun i => ?_⟩
    obtain ⟨e, he⟩ := hρ i
    rw [aux_sym_4595, AuxNs6160.aeval_eq_of_mvpoly_lem_114 he, Φ.aux_sym_9201.2.2 i, mul_zero]
  obtain ⟨P, hP⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ Φ.aux_sym_9201.2.2
    ⟨o, Φ.aux_sym_9201.1, by rw [Φ.aux_sym_9201.2.1]; exact one_ne_zero⟩
  have hP' : P.AuxNs346 ζ' := by
    rw [aux_sym_4595]
    exact hP.smul (inv_ne_zero h_step_30632)
  have aux_sym_1515 : ∀ i a, ω.aux_sym_42 a b ζ' (Φ.D i) = algebraMap k K (Φ.e i a) := fun i a =>
    (AuxNs3590.eq_of_derivation_lem_205 hρ hP' hP h_step_715 Φ.aux_sym_9201 a (Φ.D i)).trans (Φ.aux_sym_2154 i a)
  let W : Fin (r + 1) → K := fun m =>
    (if m = l then 1 else 0) - ∑ a, aeval ζ' (ω.c a b m) * aeval ζ' (d a l)
  have hR : ∀ Δ : Derivation k K K,
      Δ (ζ' l) - ∑ a, ω.aux_sym_42 a b ζ' Δ * aeval ζ' (d a l) = ∑ m, W m * Δ (ζ' m) := by
    intro Δ
    simp only [W, AuxNs3590.aux_sym_42, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_step_21673 : ∀ i, ∑ m, W m * Φ.D i (ζ' m) = 0 := by
    intro i
    rw [← hR, sub_eq_zero]
    simp only [aux_sym_1515]
    exact (hd i l).symm
  have hΔ : ∀ t, D t = ∑ i, Φ.D.repr D i * Φ.D i t := fun t => by
    have h := congrArg (fun D' : Derivation k K K => (D' : K →ₗ[k] K) t) (Φ.D.sum_repr D)
    simp only [Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul] at h
    exact h.symm
  rw [← sub_eq_zero, hR]
  simp only [hΔ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h_step_21673 i
  calc ∑ m, W m * (Φ.D.repr D i * Φ.D i (ζ' m)) = Φ.D.repr D i * ∑ m, W m * Φ.D i (ζ' m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem aeval_sum_eq_of_derivation_lem_6 [CharZero k] (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ζ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_step_30632 : ζ b ≠ 0) (d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {M : Type} [Field M] [Algebra k M] (κ : K →ₐ[k] M) (Δ : Derivation k M M) (l : Fin (r + 1)) :
    Δ (κ (ζ l / ζ b)) = ∑ a, ω.aux_sym_42 a b (fun m => κ (ζ m / ζ b)) Δ * aeval (fun m => κ (ζ m / ζ b)) (d a l) := by
  classical
  letI : Algebra K M := κ.toRingHom.toAlgebra
  haveI : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun c => (κ.commutes c).symm
  obtain ⟨n, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (E := k) (C := K) (K := K) Φ.adjoin
  obtain ⟨bas, aux_sym_2060⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := k) (C := K) (K := K) hy
  have aux_sym_4200 : ∀ m, Δ (κ (ζ m / ζ b)) = ∑ s, Δ (κ (y s)) * κ (bas s (ζ m / ζ b)) := fun m =>
    AuxNs6160.alg_hom_sum_eq_of_derivation_lem_3 (E := k) (L := K) (M := M) hy (fun s => bas s) aux_sym_2060 Δ _
  have hK := fun s => aeval_sum_eq_of_derivation_lem_9 hρ Φ hb h_step_30632 d hd (bas s)
  have hc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      aeval (fun m => κ (ζ m / ζ b)) p = κ (aeval (fun m => ζ m / ζ b) p) := fun p =>
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 κ _ p
  have aux_sym_1515 : ∀ a, ω.aux_sym_42 a b (fun m => κ (ζ m / ζ b)) Δ =
      ∑ s, Δ (κ (y s)) * κ (ω.aux_sym_42 a b (fun m => ζ m / ζ b) (bas s)) := by
    intro a
    simp only [AuxNs3590.aux_sym_42, aux_sym_4200, hc, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by ring
  rw [aux_sym_4200, Finset.sum_congr rfl fun s _ => by rw [hK s l]]
  simp only [aux_sym_1515, hc, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

end AuxNs3019.AuxNs3294.AuxNs554
