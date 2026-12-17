module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

variable {ι : Type} {x : L} {y : ι → L}

theorem of_lin_indep_lem_6 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j)) :
    R.AuxNs5679 fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := aux_lem_4973 (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent aux_sym_1352 fun i : ℕ => AdjoinSimple.gen aux_sym_1352 (R.aux_sym_269 x) ^ i := by
    refine LinearIndependent.of_comp (aux_sym_1352⟮R.aux_sym_269 x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [aux_eq_lem_15916]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [aux_eq_lem_5377 (hxo.mem q.1) (hy q.2), aux_eq_lem_15916, Algebra.smul_def]

private theorem finset_coeff_eq_of_poly_lem_11 (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem poly_lt_of_finset_lem (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem alg_hom_coeff_le_of_poly_lem_3 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.valuationDef (algebraMap k L ((c j).coeff i)) ≤ R.valuationDef (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := poly_lt_of_finset_lem s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [finset_coeff_eq_of_poly_lem_11 s c hN]
    exact (of_lin_indep_lem_6 hx hy hli).alg_hom_sum_le_lem _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem alg_hom_coeff_eq_of_poly_lem_7 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.valuationDef (∑ j ∈ s, aeval x (c j) * y j) = R.valuationDef (algebraMap k L ((c j).coeff i)) := by
  rw [finset_coeff_eq_of_poly_lem_11 s c (poly_lt_of_finset_lem s c)]
  obtain ⟨q, hq, e⟩ := (of_lin_indep_lem_6 hx hy hli).alg_hom_sum_eq_of_finset_lem_3
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem eq_zero_of_poly_lin_indep_lem_2 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := alg_hom_coeff_le_of_poly_lem_3 hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem aeval_ne_zero_lem_29 {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem lin_indep_lem_4 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => aeval_ne_zero_lem_29 (x := x) (g l).2
  have hQ : ∏ l ∈ s, aeval x (q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  have key : ∀ l ∈ s, (g l : L) * ∏ m ∈ s, aeval x (q m) = aeval x (r l * ∏ m ∈ s.erase l, q m) := by
    intro l hl
    rw [← Finset.mul_prod_erase s _ hl, ← mul_assoc, hrq l, map_mul, map_prod]
  have hg' : ∑ l ∈ s, (g l : L) * y l = 0 := by simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hsum : ∑ l ∈ s, aeval x (r l * ∏ m ∈ s.erase l, q m) * y l = 0 := by
    calc _ = ∑ l ∈ s, ((g l : L) * ∏ m ∈ s, aeval x (q m)) * y l :=
          Finset.sum_congr rfl fun l hl => by rw [← key l hl]
      _ = (∏ m ∈ s, aeval x (q m)) * ∑ l ∈ s, (g l : L) * y l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hg', mul_zero]
  have h0 : (g j : L) * ∏ m ∈ s, aeval x (q m) = 0 := by
    rw [key j hj, eq_zero_of_poly_lin_indep_lem_2 hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem finrank_le_lem_9 [aux_sym_6047 k L] (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) :
    finrank aux_sym_1352⟮R.aux_sym_269 x⟯ aux_sym_1288 ≤ finrank k⟮x⟯ L := by
  have := aux_lem_9664 (aux_lem_4948 (R := R) hx)
  let b := Basis.ofVectorSpace aux_sym_1352⟮R.aux_sym_269 x⟯ aux_sym_1288
  choose y hy hyr using fun j => aux_eq_lem_5833 (R := R) (b j)
  have hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j => R.aux_sym_269 (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := lin_indep_lem_4 hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex aux_sym_1352⟮R.aux_sym_269 x⟯ aux_sym_1288)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem AuxNs564.aux_lem_33136 (h : R.AuxNs564 x y) : R.AuxNs5679 fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  of_lin_indep_lem_6 h.fld_2138.transcendental h.mem h.linearIndependent

theorem AuxNs564.lin_indep_lem_4 (h : R.AuxNs564 x y) : LinearIndependent k⟮x⟯ y :=
  AuxNs353.lin_indep_lem_4 h.fld_2138.transcendental h.mem h.linearIndependent

theorem AuxNs564.aux_lem_200 [aux_sym_6047 k L] (h : R.AuxNs564 x y) : Finite ι := by
  have := aux_lem_9664 (aux_lem_4948 (R := R) h.fld_2138.transcendental)
  exact h.lin_indep_lem_4.finite

theorem AuxNs564.aux_lem_335 [Fintype ι] (h : R.AuxNs564 x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.fld_2138.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem AuxNs564.submodule_eq_lem_31 [aux_sym_6047 k L] (h : R.AuxNs564 x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := aux_lem_9664 (aux_lem_4948 (R := R) h.fld_2138.transcendental)
  have := h.aux_lem_200
  cases nonempty_fintype ι
  exact h.lin_indep_lem_4.span_eq_top_of_card_eq_finrank' h.aux_lem_335

theorem AuxNs564.alg_hom_sum_le_lem [Fintype ι] (h : R.AuxNs564 x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.valuationDef (algebraMap k L ((c j).coeff i)) ≤ R.valuationDef (∑ j, aeval x (c j) * y j) :=
  alg_hom_coeff_le_of_poly_lem_3 h.fld_2138.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem AuxNs564.alg_hom_coeff_eq_of_poly_lem_9 [Fintype ι] [Nonempty ι] (h : R.AuxNs564 x y) (c : ι → k[X]) :
    ∃ j i, R.valuationDef (∑ j, aeval x (c j) * y j) = R.valuationDef (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := alg_hom_coeff_eq_of_poly_lem_7 h.fld_2138.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem alg_hom_coeff_le_of_poly_lem (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) (p : k[X]) :
    (∀ i, R.valuationDef (algebraMap k L (p.coeff i)) ≤ R.valuationDef (aeval x p)) ∧
      ∃ i, R.valuationDef (aeval x p) = R.valuationDef (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun _ : Unit => R.aux_sym_269 (1 : L) := by
    simp only [aux_eq_lem_7411]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact alg_hom_coeff_le_of_poly_lem_3 (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := alg_hom_coeff_eq_of_poly_lem_7 (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end AuxNs353

end aux_sym_5167.aux_sym_3096
