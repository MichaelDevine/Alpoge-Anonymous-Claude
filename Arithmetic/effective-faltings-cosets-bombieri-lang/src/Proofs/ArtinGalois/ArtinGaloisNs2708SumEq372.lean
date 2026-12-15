module
public import Proofs.MatrixLinear.ArtinGaloisNs2708SumIff74
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2708
open MvPolynomial

variable (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

theorem sum_eq_lem_372 {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (core_arithmetic_prop_lem_2620 : S.ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (hP : P.ConvexMeasureNs74 ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) :
    S.artinGaloisDef_1510 D P a = ∑ l, aeval ξ (S.ω.c a o l) * D (ξ l) := by
  change S.G.sum_eq_lem_32 S.homogeneous a (D.restrictScalars S.k) P = _
  rw [PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ hP core_arithmetic_prop_lem_2620]
  simp only [PolynomialRingsNs1216.value_2, Derivation.coe_restrictScalars]

theorem zmod_eq_of_lin_indep_lem_2 {g : ℕ} {θ : S.k} {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) :
    ∃ (n : ℕ) (D : Fin n → Derivation S.E Ω Ω) (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g),
      (∀ i j, e i (σ j) = if i = j then 1 else 0) ∧
      (∀ i a, algebraMap S.E Ω (e i a) ∈
        IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => algebraMap S.E Ω (Γ.lam x.1 x.2))) ∧
      (∀ i, S.artinGaloisDef_1510 (D i) P = fun a => algebraMap S.E Ω (e i a)) ∧
      (∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0) ∧
      ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
        D' = ∑ s, S.artinGaloisDef_1510 D' P (σ s) • D s := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let F₀ : IntermediateField ℚ S.E :=
    IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => Γ.lam x.1 x.2)
  let A : Fin Γ.p → Fin S.ω.g → F₀ := fun i b => ⟨Γ.lam i b, IntermediateField.subset_adjoin _ _ ⟨(i, b), rfl⟩⟩
  obtain ⟨m, e₀, σ, hδ, det_exists_lem_30⟩ := sum_iff_lem_74 A
  let e : Fin m → Fin S.ω.g → S.E := fun s a => (e₀ s a : S.E)
  have h_exp_hyp_160 : ∀ i j, e i (σ j) = if i = j then 1 else 0 := fun i j => by
    simp only [e, hδ i j]
    split_ifs <;> rfl
  have val_fld_4140 : ∀ s i, ∑ b, Γ.lam i b * e s b = 0 := by
    intro s i
    have hrep : ∀ b, e s b = ∑ s', e s (σ s') * algebraMap F₀ S.E (e₀ s' b) := fun b => by
      rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [h_exp_hyp_160, if_neg fun h => hs' h.symm, zero_mul])
        (by simp), h_exp_hyp_160, if_pos rfl, one_mul]
      rfl
    exact (det_exists_lem_30 S.E (e s)).2 hrep i
  choose D hD using fun s => (Γ.constant (e s)).1 (val_fld_4140 s)
  have h_step_hyp_36800 : ∀ s j, D s (algebraMap C Ω (Γ.u j)) = 0 := fun s => (Γ.kernel (D s)).2 fun i => by
    rw [hD s]
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, val_fld_4140 s i, map_zero]
  have hmem : ∀ s a, algebraMap S.E Ω (e s a) ∈
      IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => algebraMap S.E Ω (Γ.lam x.1 x.2)) := by
    intro s a
    let φ := IsScalarTower.toAlgHom ℚ S.E Ω
    have h : φ (e s a) ∈ F₀.map φ := (IntermediateField.mem_map F₀).2 ⟨_, (e₀ s a).2, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  refine ⟨m, D, e, σ, h_exp_hyp_160, hmem, hD, h_step_hyp_36800, fun D' hD' => ?_⟩
  have hk := (Γ.kernel D').1 hD'
  letI : Algebra F₀ Ω := ((algebraMap S.E Ω).comp (algebraMap F₀ S.E)).toAlgebra
  have core_arithmetic_eq_lem_15176 := (det_exists_lem_30 Ω (S.artinGaloisDef_1510 D' P)).1 fun i => by
    have h := hk i
    simp only [Algebra.smul_def] at h
    exact h
  have hsum : ∀ (f : Fin m → Derivation S.E Ω Ω) (t : Ω), (∑ i, f i) t = ∑ i, f i t := fun f t => by
    change ((∑ i, f i : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  set v : Fin S.ω.g → Ω := S.artinGaloisDef_1510 D' P with h_step_hyp_52626
  let D'' : Derivation S.E Ω Ω := D' - ∑ s, v (σ s) • D s
  have h_step_hyp_27502 : ∀ x, D'' x = D' x - ∑ s, v (σ s) * D s x := fun x => by
    simp only [D'', Derivation.sub_apply, hsum, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ a, S.ω.value_2 a o ξ (D''.restrictScalars S.k) = 0 := by
    intro a
    simp only [PolynomialRingsNs1216.value_2, Derivation.coe_restrictScalars, h_step_hyp_27502, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ s, ∑ l, aeval ξ (S.ω.c a o l) * (v (σ s) * D s (ξ l)) = v (σ s) * algebraMap S.E Ω (e s a) :=
      fun s => by
        rw [← congrFun (hD s) a, sum_eq_lem_372 S Γ.mvpolyPolyCardDef_18 Γ.convex_measure_prop_lem_1812, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h1]
    rw [← sum_eq_lem_372 S Γ.mvpolyPolyCardDef_18 Γ.convex_measure_prop_lem_1812, sub_eq_zero]
    exact core_arithmetic_eq_lem_15176 a
  have h_ne_zero_hyp_416 := S.spanning Ω o ξ Γ.mvpolyPolyCardDef_18 (D''.restrictScalars S.k) h0
  have hu0 : ∀ j, D'' (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
    rw [h_step_hyp_27502, hD' j, Finset.sum_eq_zero fun s _ => by rw [h_step_hyp_36800 s j, mul_zero], sub_zero]
  have witt_subspace_eq_zero_lem_174 : D'' = 0 := by
    ext x
    rw [Derivation.zero_apply]
    refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D''.restrictScalars ℚ)
      (S := Set.range (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)) ?_
      (Γ.basis.isAlgebraic_field.isAlgebraic x)
    rintro _ ⟨j | t, rfl⟩
    · exact hu0 j
    · exact h_ne_zero_hyp_416 t
  exact sub_eq_zero.1 witt_subspace_eq_zero_lem_174

end Corollaries.LogCotangent.ArtinGaloisNs2708
