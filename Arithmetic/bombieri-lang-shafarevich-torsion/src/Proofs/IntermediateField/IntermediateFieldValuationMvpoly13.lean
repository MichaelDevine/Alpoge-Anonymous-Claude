module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpoly22

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual IsLocalRing Polynomial AuxNs1836 AuxNs1914
open scoped NNReal

namespace AuxNs6152
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 Ω]
  (s : aux_sym_3292) (w : Valuation Ω ℝ≥0) (a : F →ₐ[aux_sym_7787] Ω) (b : E →ₐ[aux_sym_7787] Ω)

theorem aux_lem_24825 {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem aux_lem_29371 {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have h_step_38448 : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset h_step_38448
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem aux_lem_33440 (h_step_26455 : AuxNs4365) (hW : valuationAlgHomNnrealDef s w) (g : ℕ) (T : Fin g → F)
    (hch : valuationNnrealDef_12 s g (aux_sym_6637 w a)) (hG : valuationRingHomAlgHomDef_2 b w (a ∘ T)) : aux_sym_311 s w a b := by
  obtain ⟨aux_sym_3296, h_step_13241⟩ := hch
  have hcF := alg_hom_lem_160 s w a hW
  have h_step_34580 := alg_hom_lem_160 s w b hW
  letI h_step_43354 : Algebra (auxDef_4723 s) (ResidueField (aux_sym_6637 w a).valuationSubring) := auxDef_8247 s (aux_sym_6637 w a) hcF
  letI h_step_34747 : Algebra (auxDef_4723 s) (ResidueField w.valuationSubring) := auxDef_8247 s w hW.1
  letI h_step_38355 : Algebra (ResidueField (aux_sym_6637 w b).valuationSubring) (ResidueField w.valuationSubring) :=
    comapDef_6 w (b : E →+* Ω)
  letI iK : Algebra (auxDef_4723 s) (ResidueField (aux_sym_6637 w b).valuationSubring) := auxDef_8247 s (aux_sym_6637 w b) h_step_34580
  haveI : IsScalarTower (auxDef_4723 s) (ResidueField (aux_sym_6637 w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (auxDef_734 s w hW.1 c) = residue _ (ringHomComapDef_3 w (b : E →+* Ω) (auxDef_734 s (aux_sym_6637 w b) h_step_34580 c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := aux_lem_16381 s
  let a' : ResidueField (aux_sym_6637 w a).valuationSubring →ₐ[auxDef_4723 s] ResidueField w.valuationSubring :=
    { ResidueField.map (ringHomComapDef_3 w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (ringHomComapDef_3 w (a : F →+* Ω) (auxDef_734 s (aux_sym_6637 w a) hcF c)) = residue _ (auxDef_734 s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : aux_sym_6637 w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have h_step_42773 : ∀ i, aux_sym_6637 w a (aux_sym_3296 i) ≤ 1 := h_step_13241.frame.mem
  set aux_sym_6077 := auxDef_11271 (aux_sym_6637 w a) aux_sym_3296 h_step_42773
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (auxDef_4723 s) (Set.range aux_sym_6077))
      (ResidueField (aux_sym_6637 w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := h_step_13241.aux_sym_4098 x hx
    exact aux_lem_33469 s (aux_sym_6637 w a) hcF aux_sym_3296 h_step_42773 h_step_13241.aux_sym_3533 hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin aux_sym_7787 (Set.range aux_sym_3296)).toSubfield).2
        (IntermediateField.subset_adjoin aux_sym_7787 _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have h_step_31216 : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := of_comap_lem_14 w (b : E →+* Ω) (a ∘ T) h_step_31216 hG
  have h_step_3796 : ∀ i, w ((a ∘ aux_sym_3296) i) ≤ 1 := h_step_42773
  have h_step_19713 : AuxNs4021 s.v w (a ∘ aux_sym_3296) := fun P => by
    have h := h_step_13241.aux_sym_3533 P
    change w (a (MvPolynomial.aeval aux_sym_3296 P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : auxDef_11271 w (a ∘ aux_sym_3296) h_step_3796 = a' ∘ aux_sym_6077 := funext fun j => (ha' (aux_sym_3296 j) (h_step_42773 j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (aux_sym_6637 w b).valuationSubring)
      (Set.range (a' ∘ aux_sym_6077))) (auxDef_11271 w (a ∘ T) h_step_31216 i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := h_step_13241.aux_sym_4098 (T i) (h_step_31216 i)
    have aux_sym_446 : Subfield.closure (Set.range aux_sym_3296) ≤
        (IntermediateField.adjoin aux_sym_7787 (Set.range (a ∘ aux_sym_3296))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin aux_sym_7787 _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := aux_lem_33469 s w hW.1 (a ∘ aux_sym_3296) h_step_3796 h_step_19713 (x := a (T i)) (h_step_31216 i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact aux_sym_446 (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact aux_lem_24825 (k := auxDef_4723 s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have h_step_26307 : AlgebraicIndependent (ResidueField (aux_sym_6637 w b).valuationSubring) (a' ∘ aux_sym_6077) :=
    aux_lem_29371 _ _ hind halg
  have hdis := h_step_26455 (auxDef_4723 s) (ResidueField (aux_sym_6637 w a).valuationSubring) (ResidueField (aux_sym_6637 w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g aux_sym_6077 hsep h_step_26307
  refine of_lin_indep_ring_hom_lem_2 s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (auxDef_11271 (aux_sym_6637 w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end AuxNs6152

public theorem aux_lem_33453 : auxDef_11649 := by
  intro _ h_step_26455 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact AuxNs6152.aux_lem_33440 s w a b h_step_26455 hW g T hch hG

end aux_sym_5167.aux_sym_6953.AuxNs4104
