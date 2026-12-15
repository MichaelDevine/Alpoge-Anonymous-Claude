module
public import Proofs.MatrixLinear.CurveReductionSumLe1332

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

variable {ι : Type} {x : L} {y : ι → L}

theorem matrix_linear_eq_of_lin_indep_lem_48 (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j)) :
    R.MatrixLinearNs2368 fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := matrix_linear_eq_lem_2108 (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent coreArithmeticDef_352 fun i : ℕ => AdjoinSimple.gen coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x) ^ i := by
    refine LinearIndependent.of_comp (coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [abs_ne_zero_lem_310]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [polynomial_rings_eq_lem_2366 (hxo.mem q.1) (hy q.2), abs_ne_zero_lem_310, Algebra.smul_def]

private theorem coeff_sum_mem_of_nat_deg_lem_10 (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem nat_deg_lt_lem_44 (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem coeff_sum_le_of_lin_indep_lem (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.artinGaloisDef_2 (algebraMap k L ((c j).coeff i)) ≤ R.artinGaloisDef_2 (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := nat_deg_lt_lem_44 s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [coeff_sum_mem_of_nat_deg_lem_10 s c hN]
    exact (matrix_linear_eq_of_lin_indep_lem_48 hx hy hli).sum_le_lem_1324 _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem coeff_sum_exists_of_lin_indep_lem (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.artinGaloisDef_2 (∑ j ∈ s, aeval x (c j) * y j) = R.artinGaloisDef_2 (algebraMap k L ((c j).coeff i)) := by
  rw [coeff_sum_mem_of_nat_deg_lem_10 s c (nat_deg_lt_lem_44 s c)]
  obtain ⟨q, hq, e⟩ := (matrix_linear_eq_of_lin_indep_lem_48 hx hy hli).sum_exists_lem_220
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem matrix_linear_eq_zero_of_lin_indep_sum_lem_4 (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := coeff_sum_le_of_lin_indep_lem hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem mvpoly_poly_exists_lem_278 {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem lin_indep_prop_lem_4 (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => mvpoly_poly_exists_lem_278 (x := x) (g l).2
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
    rw [key j hj, matrix_linear_eq_zero_of_lin_indep_sum_lem_4 hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem finrank_le_lem_32 [CoreArithmeticNs2252 k L] (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) :
    finrank coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ MatrixLinearNs380 ≤ finrank k⟮x⟯ L := by
  have := separable_exists_lem_6 (matrix_linear_eq_lem_2086 (R := R) hx)
  let b := Basis.ofVectorSpace coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ MatrixLinearNs380
  choose y hy hyr using fun j => artin_galois_exists_lem_348 (R := R) (b j)
  have hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j => R.combinatoricsGraphDef_30 (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := lin_indep_prop_lem_4 hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ MatrixLinearNs380)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem IsFrame.lin_indep_eq_lem_102 (h : R.IsFrame x y) : R.MatrixLinearNs2368 fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  matrix_linear_eq_of_lin_indep_lem_48 h.val_fld_4866.transcendental h.mem h.linearIndependent

theorem IsFrame.lin_indep_prop_lem_4 (h : R.IsFrame x y) : LinearIndependent k⟮x⟯ y :=
  MatrixLinearNs112.lin_indep_prop_lem_4 h.val_fld_4866.transcendental h.mem h.linearIndependent

theorem IsFrame.convex_measure_eq_of_measurable_lem [CoreArithmeticNs2252 k L] (h : R.IsFrame x y) : Finite ι := by
  have := separable_exists_lem_6 (matrix_linear_eq_lem_2086 (R := R) h.val_fld_4866.transcendental)
  exact h.lin_indep_prop_lem_4.finite

theorem IsFrame.card_eq_lem_10 [Fintype ι] (h : R.IsFrame x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.val_fld_4866.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem IsFrame.submodule_eq_lem_234 [CoreArithmeticNs2252 k L] (h : R.IsFrame x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := separable_exists_lem_6 (matrix_linear_eq_lem_2086 (R := R) h.val_fld_4866.transcendental)
  have := h.convex_measure_eq_of_measurable_lem
  cases nonempty_fintype ι
  exact h.lin_indep_prop_lem_4.span_eq_top_of_card_eq_finrank' h.card_eq_lem_10

theorem IsFrame.sum_le_lem_1324 [Fintype ι] (h : R.IsFrame x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.artinGaloisDef_2 (algebraMap k L ((c j).coeff i)) ≤ R.artinGaloisDef_2 (∑ j, aeval x (c j) * y j) :=
  coeff_sum_le_of_lin_indep_lem h.val_fld_4866.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem IsFrame.coeff_sum_exists_lem_16 [Fintype ι] [Nonempty ι] (h : R.IsFrame x y) (c : ι → k[X]) :
    ∃ j i, R.artinGaloisDef_2 (∑ j, aeval x (c j) * y j) = R.artinGaloisDef_2 (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := coeff_sum_exists_of_lin_indep_lem h.val_fld_4866.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem coeff_exists_lem_12 (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) (p : k[X]) :
    (∀ i, R.artinGaloisDef_2 (algebraMap k L (p.coeff i)) ≤ R.artinGaloisDef_2 (aeval x p)) ∧
      ∃ i, R.artinGaloisDef_2 (aeval x p) = R.artinGaloisDef_2 (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun _ : Unit => R.combinatoricsGraphDef_30 (1 : L) := by
    simp only [val_le_lem_132]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact coeff_sum_le_of_lin_indep_lem (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := coeff_sum_exists_of_lin_indep_lem (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
