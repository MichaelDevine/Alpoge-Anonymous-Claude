import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace CoreArithmeticNs2122

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem core_arithmetic_prop_lem_3774 (Y : ArtinGaloisNs80 k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.artin_galois_eq_lem_7100 b) := by
  classical
  refine isNoetherianRing_of_fg ⟨(Set.finite_range fun i => Y.x i / Y.x b).toFinset, ?_⟩
  simp [ArtinGaloisNs80.artin_galois_eq_lem_7100]

theorem core_arithmetic_mem_of_ideal_lem (Y : ArtinGaloisNs80 k K) (J : ∀ b, Ideal (Y.artin_galois_eq_lem_7100 b)) {b c : Fin (Y.M + 1)}
    {s : Y.artin_galois_eq_lem_7100 b} {e E : ℕ} (he : e ≤ E) {s' : Y.artin_galois_eq_lem_7100 c} (hs' : s' ∈ J c)
    (zmodDef_48 : (s' : K) = s * (Y.x b / Y.x c) ^ e) :
    ∃ y : Y.artin_galois_eq_lem_7100 c, y ∈ J c ∧ (y : K) = s * Y.x b ^ E / Y.x c ^ E := by
  let u : Y.artin_galois_eq_lem_7100 c := ⟨Y.x b / Y.x c, Algebra.subset_adjoin ⟨b, rfl⟩⟩
  refine ⟨s' * u ^ (E - e), Ideal.mul_mem_right _ _ hs', ?_⟩
  have hu : (u : K) = Y.x b / Y.x c := rfl
  rw [mul_div_assoc, ← div_pow]
  push_cast
  rw [zmodDef_48, hu, mul_assoc, ← pow_add, Nat.add_sub_cancel' he]

end CoreArithmeticNs2122

open CoreArithmeticNs2122 in
theorem core_arithmetic_eq_lem_6474 : IdealStruct44 := by
  intro k K _ _ _ Y J matrix_eq_zero_lem_168
  classical
  have hfg : ∀ b, (J b).FG := fun b =>
    haveI := core_arithmetic_prop_lem_3774 Y b
    IsNoetherian.noetherian (J b)
  choose S hS using hfg
  let ι := Σ b : Fin (Y.M + 1), (S b : Set (Y.artin_galois_eq_lem_7100 b))
  have hmem : ∀ i : ι, (i.2 : Y.artin_galois_eq_lem_7100 i.1) ∈ J i.1 := fun i => hS i.1 ▸ Ideal.subset_span i.2.2
  choose e a' ha' zmodDef_48 using fun (i : ι) c => matrix_eq_zero_lem_168 i.1 c i.2 (hmem i)
  let E := Finset.univ.sup fun p : ι × Fin (Y.M + 1) => e p.1 p.2
  have he : ∀ i c, e i c ≤ E := fun i c =>
    Finset.le_sup (f := fun p : ι × Fin (Y.M + 1) => e p.1 p.2) (Finset.mem_univ (i, c))
  let G : ι → K := fun i => ((i.2 : Y.artin_galois_eq_lem_7100 i.1) : K) * Y.x i.1 ^ E
  choose y hy hyv using fun (i : ι) c => core_arithmetic_mem_of_ideal_lem Y J (he i c) (ha' i c) (zmodDef_48 i c)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, E, fun l => G (eqv.symm l), fun c l => y (eqv.symm l) c,
    fun c => ⟨fun l => hyv _ _, le_antisymm ?_ ?_⟩⟩
  · rw [← hS c, Ideal.span_le]
    intro s hs
    have ideal_mem_lem_130 : y ⟨c, ⟨s, hs⟩⟩ c = s := Subtype.ext <| by
      rw [hyv]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Y.x_ne c))
    refine Ideal.subset_span ⟨eqv ⟨c, ⟨s, hs⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ideal_mem_lem_130
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hy _ _

end Arithmetic2.Hyperbolic
