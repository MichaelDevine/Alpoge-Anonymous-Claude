module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyMvpoly

public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem inj_prop_lem_162 {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (mvpolyPolyMvpolyDef_334 T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [mvpolyPolyMvpolyDef_334, hb] at hab
  · by_cases ha : a ∈ T <;> simp [mvpolyPolyMvpolyDef_334, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [mvpolyPolyMvpolyDef_334, ha, hb] at hab <;> simp [hab]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem coeff_eq_of_mvpoly_poly_lem_292 {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem deg_eq_lem_100 {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem coeff_prop_of_mvpoly_poly_lem_66 {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : Bounded2 g V) (β : S →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [coeff_eq_of_mvpoly_poly_lem_292] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [deg_eq_lem_100] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem polynomial_rings_ne_zero_lem_410 : MvpolyPolySuppStruct4 := by
  intro ι _ T W g hW hg
  have coeff_ne_zero_of_val_lem : mvpolyPolyMvpolyDef_108 T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (inj_prop_lem_162 T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [mvpolyPolyMvpolyDef_108] using h
  obtain ⟨β, hβ, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    (mvpolyPolyMvpolyDef_108 T W).support.exists_min_image Finsupp.degree (support_nonempty.2 coeff_ne_zero_of_val_lem)
  exact ⟨β, mem_support_iff.1 hβ,
    coeff_prop_of_mvpoly_poly_lem_66 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (inj_prop_lem_162 T) hg) β, artin_galois_exists_of_submodule_matrix_lem⟩

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
