module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq20
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleLe2
public import Proofs.IntermediateField.IntermediateFieldPolyNeZero
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem exp_sum_le_lem_15 [IsAlgClosed k] [aux_sym_6047 k L] {aux_sym_1352 aux_sym_1288 : Type} [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
    [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] {R : AuxNs353 k L aux_sym_1352 aux_sym_1288} (hP : R.AuxNs456 x) {t : L} (ht : R.AuxNs4300 t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ valuationSubalgebraDef k t) (hb : ∀ i, b i ∈ valuationSubalgebraDef k t)
    (h_step_24638 : ∀ i, a i ∈ R.W) (h_step_55926 : ∀ i, b i ∈ R.W) {Q : aux_sym_360 aux_sym_1352 aux_sym_1288} (hQ : Q.1 (R.aux_sym_269 t) ≤ 1) :
    Q.1 (R.aux_sym_269 (∑ i, a i * aux_sym_1376 k x (b i))) ≤ WithZero.exp (aux_sym_10661 aux_sym_1352 (R.aux_sym_269 x) Q) := by
  rw [sum_eq_of_finset_lem_95 fun i _ => mul_mem (h_step_24638 i) (hP.fld_69 _ (h_step_55926 i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [aux_eq_lem_5377 (h_step_24638 i) (hP.fld_69 _ (h_step_55926 i)), hP.fld_2805 _ (h_step_55926 i), map_mul]
  exact mul_le_of_le_one_of_le (ht.aux_mem_lem_2701 (ha i) Q hQ)
    (exp_le_lem_204 hP.fld_1760 (ht.aux_mem_lem_2701 (hb i) Q hQ))

theorem finset_eq_of_submodule_lem_2 [IsAlgClosed k] [aux_sym_6047 k L] (hx : auxDef_12956 k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (aux_sym_1352 aux_sym_1288 : Type) [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]
      (R : AuxNs353 k L aux_sym_1352 aux_sym_1288), R.AuxNs564 x y → (∀ a ∈ T, a ∈ R.algHomComapDef_15) → R.AuxNs456 x →
        aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288 := by
  classical
  let e := Module.finBasis k (aux_sym_2217 (aux_sym_10661 k x))
  let u : Fin (finrank k (aux_sym_2217 (aux_sym_10661 k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (aux_sym_2217 (aux_sym_10661 k x)).ker_subtype
  have hmem : ∀ i, u i ∈ aux_sym_2217 (aux_sym_10661 k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => sum_eq_lem_381 hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => sum_eq_lem_381 hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := finset_mem_of_submodule_lin_indep_lem hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := finset_mem_of_submodule_lem hy s
  refine ⟨T₁ ∪ T₂, fun aux_sym_1352 aux_sym_1288 _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.fld_2138.aux_le_lem_6016⟩
  have hO := hT₁ aux_sym_1352 aux_sym_1288 R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ aux_sym_1352 aux_sym_1288 R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have h_step_52889 : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have aux_sym_6739 : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (h_step_52889 i (Finset.mem_union_left _ (Finset.mem_union_left _ (aux_sym_6739 j)))),
      fun j => hW _ (h_step_52889 i (Finset.mem_union_left _ (Finset.mem_union_right _ (aux_sym_6739 j)))),
      fun j => hW _ (h_step_52889 i (Finset.mem_union_right _ (Finset.mem_union_left _ (aux_sym_6739 j)))),
      fun j => hW _ (h_step_52889 i (Finset.mem_union_right _ (Finset.mem_union_right _ (aux_sym_6739 j))))⟩
  have hres : ∀ i, R.aux_sym_269 (u i) ∈ aux_sym_2217 (aux_sym_10661 aux_sym_1352 (R.aux_sym_269 x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.aux_sym_269 x) ≤ 1
    · rw [hab i]
      exact exp_sum_le_lem_15 hP hF.fld_2138 (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.aux_sym_269 x⁻¹) ≤ 1 := by
        rw [aux_eq_lem_14107, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact exp_sum_le_lem_15 hP hF.fld_2138.aux_decl_130 (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent aux_sym_1352 fun i => (⟨R.aux_sym_269 (u i), hres i⟩ : aux_sym_2217 (aux_sym_10661 aux_sym_1352 (R.aux_sym_269 x))) :=
    LinearIndependent.of_comp (aux_sym_2217 (aux_sym_10661 aux_sym_1352 (R.aux_sym_269 x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (aux_eq_lem_6994 hx).2
  have h2 := (aux_eq_lem_6994 hP.fld_1760).2
  unfold aux_sym_284 at h1 h2
  omega

end AuxNs353

end aux_sym_5167.aux_sym_3096
