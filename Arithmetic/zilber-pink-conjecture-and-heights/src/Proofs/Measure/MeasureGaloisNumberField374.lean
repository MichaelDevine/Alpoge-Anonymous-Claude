module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldEq155
public import Proofs.Measure.MeasureZmodNnrealLe14
public import Proofs.Measure.MeasurableMeasureIntegrable151

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem of_list_lem_43 {K : Type} [Field K] {W : AuxStruct53 K} {ι Γ : Type} (Z : aux_sym_1797 → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, aux_sym_34 Z (u i)) : aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (aux_lem_5172 (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (aux_lem_5172 (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem sum_eq_of_zmod_nnreal_lem_4 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, AuxNs5949 n (a i))
    {E : ι → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 (fun o i => E i o)) :
    aux_sym_2804 (aux_sym_4518 s fun i => w.aux_sym_345.aux_decl_194 P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.aux_decl_156 P n (a i) (a i) := by
  have hcone : (fun i => w.aux_sym_345.aux_decl_194 P n (a i) (E i)) =
      fun i => (w.aux_sym_345.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a i) (E i)) := by
    funext i
    unfold aux_sym_9833.AuxNs1686.aux_decl_194
    rw [dif_pos h7]
  rw [hcone, ← Core.eq_of_finset_lem_235 (w.aux_sym_345.core P) s fun i => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a i) (E i), ((w.aux_sym_345.core P).aux_eq_lem_14581 _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.aux_decl_156 P n (a i) (a i)]
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, AuxNs5949 n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, aux_eq_lem_15214]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.aux_sym_345.sys P h7).aux_lem_5543 (AuxNs2909.aux_sym_62 hE i)).2 _
      (Cone.aux_sym_6999 (w.aux_sym_345.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      AuxNs2909.aux_lem_20109 hE fun t h => hi (h ▸ t.2)
    have hfix := of_list_lem_43 (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.aux_sym_345.sys P h7).aux_lem_5543 (AuxNs2909.aux_sym_62 hE j)).2 _
          (Cone.aux_sym_6999 (w.aux_sym_345.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [aux_eq_zero_lem_338 hind hN.1 hN.2 hfix, ← aux_sym_2604,
      Cone.aux_eq_lem_13245 (w.aux_sym_345.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (AuxNs2909.aux_sym_62 hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251
