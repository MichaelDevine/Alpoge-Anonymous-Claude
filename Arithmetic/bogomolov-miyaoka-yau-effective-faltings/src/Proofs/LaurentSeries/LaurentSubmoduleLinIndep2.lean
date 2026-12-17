import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHomNeZero

noncomputable section

open scoped LaurentSeries TensorProduct

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs433.LaurentSubmoduleNs

open aux_sym_5167.aux_sym_7962.AuxNs3968

variable {R : Type} [CommRing R] {g : ℕ}

def auxDef_257 (C : AuxStruct209 R g) (l : {l : ℕ // l ∉ C.aux_sym_7455}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem eq_of_laurent_subalgebra_lem_4 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, laurent_alg_hom_eq_lem_28, HahnSeries.single_zero_mul_eq_smul]

theorem lin_indep_lem_32 {C : AuxStruct209 R g} (hC : C.AuxNs91) : LinearIndependent R (auxDef_257 C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, eq_of_laurent_subalgebra_lem_4, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, auxDef_257] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.aux_sym_8234 i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have aux_sym_8036 : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.aux_sym_8234 j.1 j.2 i.1 i.2]
    simp [aux_sym_8036]

theorem submodule_le_lem_24 {C : AuxStruct209 R g} (hC : C.AuxNs91) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (auxDef_257 C)) := by
  classical
  intro y _
  let S := (AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.coeff_ne_zero_of_laurent_lem_7 y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.aux_sym_7455 then 0 else y.1.coeff (-(l : ℤ)) • auxDef_257 C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (auxDef_257 C)) := fun l => by
    by_cases h : l ∈ C.aux_sym_7455
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.aux_sym_7455
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, eq_of_laurent_subalgebra_lem_4, auxDef_257]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(AuxNs204.AuxNs3344.AuxNs4260.AuxNs174.aux_sym_8543 C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def aux_decl_210 {C : AuxStruct209 R g} (hC : C.AuxNs91) : Module.Basis {l : ℕ // l ∉ C.aux_sym_7455} R C.ring :=
  Module.Basis.mk (lin_indep_lem_32 hC) (submodule_le_lem_24 hC)

theorem aux_eq_lem_239 {C : AuxStruct209 R g} (hC : C.AuxNs91) (l : {l : ℕ // l ∉ C.aux_sym_7455}) :
    aux_decl_210 hC l = auxDef_257 C l := by
  simp [aux_decl_210]

def ringHomDef_94 (C : AuxStruct209 R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((aux_sym_5167.aux_sym_7962.AuxNs3968.BaseChange.aux_sym_367 ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => aux_sym_5167.aux_sym_7962.AuxNs3968.BaseChange.mem_of_laurent_ring_hom_lem_4 ρ y.2

theorem of_ring_hom_lem_88 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g)
    (hC : C.AuxNs91) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { ringHomDef_94 C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [laurent_alg_hom_eq_lem_28, aux_sym_5167.aux_sym_7962.AuxNs3968.BaseChange.eq_of_ring_hom_lem_282, laurent_alg_hom_eq_lem_28] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let aux_sym_1120 := Algebra.TensorProduct.basis L (aux_decl_210 hC)
  have aux_sym_6589 : ∀ i, e₀ (aux_sym_1120 i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, aux_eq_lem_239]
    rfl
  have hli : LinearIndependent L fun i => e₀ (aux_sym_1120 i) := by
    have h := lin_indep_lem_32 (aux_sym_5167.aux_sym_7962.AuxNs3968.BaseChange.of_ring_hom_lem_37 ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.aux_sym_7455} => e₀ (aux_sym_1120 i)) = auxDef_257 (C.map ρ) :=
      funext fun i => by rw [aux_sym_6589]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (aux_sym_1120 i)) ∘ₗ aux_sym_1120.repr.toLinearMap :=
      aux_sym_1120.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (aux_sym_1120 i)) ∘ₗ aux_sym_1120.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (aux_sym_1120 i)) from hli).comp
        aux_sym_1120.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs433.LaurentSubmoduleNs
