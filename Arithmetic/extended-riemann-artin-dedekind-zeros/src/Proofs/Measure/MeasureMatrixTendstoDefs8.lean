module

public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureTendstoEventuallyDefs5
import Proofs.Topology.TendstoEventuallyNhds15
import Proofs.Submodule.SubmoduleEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R]
structure AuxNs398 {I : Type} (𝒰 : Ultrafilter I) (M : I → aux_sym_3844.{u} R) (N : aux_sym_3844.{u} R) where
  hom : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Hom N.toAuxStruct26
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  fld_2093 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      aux_sym_6360 (M := N) (hom.app ι A) = aux_sym_10758 𝒰 fun i => aux_sym_6360 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).aux_sym_127 ≤ C

private theorem aux_eq_lem_12719 {I ι : Type} {M : I → AuxStruct26.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (AuxStruct26.aux_decl_151 M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = AuxStruct26.submoduleLinearMapComapDef_3 S :=
  AuxStruct26.Sub.ext fun x => by rw [h, AuxStruct26.aux_iff_lem_864]

theorem exists_of_eventually_filter_lem_3 {I : Type} (𝒰 : Ultrafilter I) (M : I → aux_sym_3844.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).aux_sym_127 ≤ C) : ∃ N, Nonempty (AuxNs398 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := AuxNs5059.aux_lem_6750 𝒰 (fun i => (M i).toAuxStruct318)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.toAuxStruct26.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [AuxStruct26.aux_eq_lem_5286, AuxStruct26.aux_eq_lem_5646, AuxStruct26.Hom.aux_eq_lem_15408, AuxStruct26.Hom.aux_sym_7875] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : aux_sym_3844.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, fld_2093 := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [AuxStruct26.aux_eq_lem_5646, AuxStruct26.Hom.aux_sym_7875, ← aux_eq_lem_12719 hA] at key
  exact (aux_eq_lem_6276 ((ENNReal.tendsto_toReal (aux_ne_lem_71 (M := N') _ _)).comp key)).symm

theorem aux_lem_18631 {I : Type} (𝒰 : Ultrafilter I) (M : I → aux_sym_3844.{u} R) (C : ℝ)
    (h : ∀ i, (M i).aux_sym_127 ≤ C) :
    ∃ N, Nonempty (AuxNs398 𝒰 M N) :=
  exists_of_eventually_filter_lem_3 𝒰 M C (Filter.Eventually.of_forall h)

theorem tendsto_nhds_exists_of_i_inter_lem {I : Type} (𝒰 : Ultrafilter I) (M : I → AuxStruct318.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : AuxStruct328.{u} R) (φ : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Hom N.toAuxStruct26),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toAuxStruct26.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 S)) (φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact AuxNs5059.aux_lem_6750 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem tendsto_nhds_iff_of_i_inter_lem {I : Type} (𝒰 : Ultrafilter I) (M : I → AuxStruct318.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : AuxStruct328.{u} R) (φ : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Hom N.toAuxStruct26),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toAuxStruct26.Sub ι) (A B : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := tendsto_nhds_exists_of_i_inter_lem 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => aux_eq_lem_12719 hA ▸ aux_eq_lem_12719 hB ▸ hlim ι S T⟩

namespace AuxNs398
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{u} R} {N : aux_sym_3844.{u} R} (U : AuxNs398 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def aux_sym_205 (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (AuxStruct26.submoduleLinearMapComapDef_3 S)
theorem aux_sym_3656 (S : ∀ i, (M i).Sub ι) : aux_sym_6360 (U.aux_sym_205 S) = aux_sym_10758 𝒰 fun i => aux_sym_6360 (S i) :=
  U.fld_2093 ι S _ fun _ => AuxStruct26.aux_iff_lem_864
theorem aux_surjective_lem_46 : Function.Surjective (U.aux_sym_205 : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨AuxStruct26.auxDef_8670 A, by rw [aux_sym_205, AuxStruct26.aux_eq_lem_7597]⟩
theorem aux_sym_4040 (S T : ∀ i, (M i).Sub ι) : U.aux_sym_205 (S ⊓ T) = U.aux_sym_205 S ⊓ U.aux_sym_205 T := by
  rw [aux_sym_205, AuxStruct26.aux_eq_lem_10084, AuxStruct26.Hom.aux_eq_lem_2067]; rfl
theorem aux_sym_7061 (S T : ∀ i, (M i).Sub ι) : U.aux_sym_205 (S ⊔ T) = U.aux_sym_205 S ⊔ U.aux_sym_205 T := by
  rw [aux_sym_205, AuxStruct26.aux_eq_lem_9237, AuxStruct26.Hom.aux_sym_1511]; rfl
theorem aux_sym_3237 : U.aux_sym_205 (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [aux_sym_205, AuxStruct26.aux_eq_lem_5286, AuxStruct26.Hom.aux_eq_lem_15408]
theorem aux_eq_lem_16212 : U.aux_sym_205 (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [aux_sym_205, AuxStruct26.aux_eq_lem_5646, AuxStruct26.Hom.aux_sym_7875]
theorem aux_sym_2229 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.aux_sym_205 (fun i => (S i).map t) = (U.aux_sym_205 S).map t := by
  rw [aux_sym_205, aux_sym_205, AuxStruct26.eq_of_matrix_lem_442, U.hom.aux_sym_2216]
theorem aux_sym_2951 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.aux_sym_205 (fun i => (S i).aux_sym_254 t) = (U.aux_sym_205 S).aux_sym_254 t := by
  rw [aux_sym_205, aux_sym_205, AuxStruct26.eq_of_matrix_lem_751, U.hom.matrix_fld_24]
theorem aux_eq_lem_14950 (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.aux_sym_205 (fun i => (S i).aux_sym_6126 (T i)) = (U.aux_sym_205 S).aux_sym_6126 (U.aux_sym_205 T) := by
  rw [aux_sym_205, aux_sym_205, aux_sym_205, ← AuxStruct26.Hom.aux_eq_lem_1614]
  exact congrArg _ (AuxStruct26.Sub.ext fun x => by simp only [AuxStruct26.aux_iff_lem_864, AuxStruct26.Sub.aux_iff_lem_1132, forall_and])
theorem aux_lem_21293 (S : ∀ i, (M i).Sub Unit) : U.aux_sym_205 (fun i => (S i).pow ι) = (U.aux_sym_205 S).pow ι := by
  rw [aux_sym_205, aux_sym_205, AuxNs5059.aux_eq_lem_13715, AuxStruct26.Hom.aux_eq_lem_1114]
include U in
theorem aux_lem_31768 (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), aux_sym_4249.aux_sym_127 ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [aux_eq_lem_7075]; gcongr⟩
def auxDef_7650 (ι : Type) [Fintype ι] : aux_sym_7861.AuxNs398 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.aux_sym_205, map_sup' := U.aux_sym_7061, map_inf' := U.aux_sym_4040 }
  surj := U.aux_surjective_lem_46
  fld_534 := fun a => (aux_eq_lem_4150 _).trans (U.aux_sym_3656 a)
  bdd := U.aux_lem_31768 ι
@[simp] theorem aux_eq_lem_15061 (S : ∀ i, (M i).Sub ι) : (U.auxDef_7650 ι).cls S = U.aux_sym_205 S := rfl
theorem aux_lem_19382 : Monotone (U.aux_sym_205 (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (AuxStruct26.aux_iff_lem_490.2 h)
theorem aux_eq_lem_16480 {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.aux_sym_205 S = U.aux_sym_205 T :=
  (U.auxDef_7650 ι).aux_eq_lem_16480 h
include U in
theorem tendsto_nhds_lem_223 : Tendsto (fun i => (M i).aux_sym_127) 𝒰 (𝓝 N.aux_sym_127) := by
  simpa only [aux_sym_10508] using (U.auxDef_7650 Unit).tendsto_nhds_lem_223
end AuxNs398
end aux_sym_3844

end aux_sym_4249
