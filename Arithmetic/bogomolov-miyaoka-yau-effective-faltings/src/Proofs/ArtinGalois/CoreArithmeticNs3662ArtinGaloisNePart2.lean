import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem artin_galois_ne_zero_lem_660 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (P : Place k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.nat_deg_exists_lem u = m) (hw : P.suppSumProdDef (m + 1) w) :
    u + w ≠ 0 ∧ P.nat_deg_exists_lem (u + w) = m := by
  have key : ¬ P.suppSumProdDef (m + 1) (u + w) := by
    intro h
    have h2 : P.suppSumProdDef (m + 1) (u + w - w) := P.matrix_linear_eq_lem_4472 hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have coeff_ne_zero_of_val_lem : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  have IsSumExistsPred28 : P.suppSumProdDef m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.sum_mem_lem_1812 (by omega) hw)
  have h1 := (P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mp IsSumExistsPred28
  have h3 : ¬ (m + 1 ≤ P.nat_deg_exists_lem (u + w)) := fun h => key (Or.inr h)
  omega

private theorem artin_galois_prop_lem_1450 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k F) {t : F}
    (ht : P.suppSumProdDef 0 t) (n : ℕ) : P.suppSumProdDef 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.artin_galois_eq_lem_1500 hC 1
  | succ n ih => simpa [pow_succ] using P.matrix_linear_le_lem_176 hM ih ht

private theorem artin_galois_prop_lem_2222 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (P : Place k F) {x : F}
    (hx : P.suppSumProdDef 0 x) (q : k[X]) : P.suppSumProdDef 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (artin_galois_prop_lem_1450 hM hC P hx n)

omit [MatrixLinearNs232 k F] in
private theorem coeff_eq_lem_944 (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem artin_galois_prop_of_sum_lem (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → Place k F) (a : ι → ℕ) (N : Place k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).suppSumProdDef (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_step_hyp_30152 : ∀ i, (pl i).nat_deg_exists_lem (e i) = a i)
    (h_step_hyp_4914 : ∀ i j, pl j ≠ pl i → (pl i).suppSumProdDef (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra matrix_linear_eq_zero_lem_1390
  obtain ⟨i, hi, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [matrix_linear_eq_zero_lem_1390]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨h_step_hyp_46448, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.suppSumProdDef 0 x := P.sum_mem_lem_1812 (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.suppSumProdDef 0 (aeval x q) := artin_galois_prop_lem_2222 hM hA hC P hx0
  have h_prod_mem_hyp_4 : ∀ j ∈ Finset.univ.erase i, P.suppSumProdDef (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases matrix_linear_eq_lem_8968 : pl j = P
    · have h_step_hyp_62094 : P.suppSumProdDef 0 (e j) := by
        rw [← matrix_linear_eq_lem_8968]; exact Or.inr (by rw [h_step_hyp_30152 j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.suppSumProdDef (N P) (aeval x (p j)) := by
          rw [coeff_eq_lem_944, hcj, map_zero, zero_add]
          simpa using P.matrix_linear_le_lem_176 hM (hx i) (hreg (p j).divX)
        have h' : P.suppSumProdDef (N P) (aeval x (p j) * e j) := by simpa using P.matrix_linear_le_lem_176 hM hxq h_step_hyp_62094
        exact P.sum_mem_lem_1812 (by omega) h'
      · have hle : a i ≤ a j := artin_galois_exists_of_submodule_matrix_lem j ⟨matrix_linear_eq_lem_8968.trans h_step_hyp_46448, hcj⟩
        have coeff_ne_zero_of_val_lem : a j ≠ a i := fun h => hji (hinj i j matrix_linear_eq_lem_8968 h)
        have h_eq_hyp_2296 : P.suppSumProdDef (a j) (e j) := by rw [← matrix_linear_eq_lem_8968]; exact Or.inr (h_step_hyp_30152 j).ge
        have h' : P.suppSumProdDef (a j) (aeval x (p j) * e j) := by simpa using P.matrix_linear_le_lem_176 hM (hreg (p j)) h_eq_hyp_2296
        exact P.sum_mem_lem_1812 (by omega) h'
    · have h' : P.suppSumProdDef (N P) (aeval x (p j) * e j) := by
        simpa using P.matrix_linear_le_lem_176 hM (hreg (p j)) (h_step_hyp_4914 i j matrix_linear_eq_lem_8968)
      exact P.sum_mem_lem_1812 (by omega) h'
  have hsum := P.sum_mem_lem_1008 hA (Finset.univ.erase i) (m + 1) _ h_prod_mem_hyp_4
  have h_step_hyp_16150 : P.suppSumProdDef (N P) (x * aeval x (p i).divX) := by
    simpa using P.matrix_linear_le_lem_176 hM (hx i) (hreg (p i).divX)
  have hx1 : P.suppSumProdDef 1 (x * aeval x (p i).divX) := P.sum_mem_lem_1812 (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) h_step_hyp_16150
  obtain ⟨polynomial_rings_eq_lem_1442, h_step_hyp_44232⟩ := artin_galois_ne_zero_lem_660 hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← coeff_eq_lem_944] at polynomial_rings_eq_lem_1442 h_step_hyp_44232
  have h_abs_hyp_36 : P.nat_deg_exists_lem (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ polynomial_rings_eq_lem_1442 (he i), h_step_hyp_44232, h_step_hyp_30152 i, zero_add]
  obtain ⟨coeff_ne_zero_of_val_lem, -⟩ := artin_galois_ne_zero_lem_660 hM hA P (mul_ne_zero polynomial_rings_eq_lem_1442 (he i)) h_abs_hyp_36 hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact coeff_ne_zero_of_val_lem (hsplit.trans hp)

private theorem witt_subspace_eq_zero_lem_10 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → Place k F) (a : ι → ℕ) (N : Place k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).suppSumProdDef (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_step_hyp_30152 : ∀ i, (pl i).nat_deg_exists_lem (e i) = a i)
    (h_step_hyp_4914 : ∀ i j, pl j ≠ pl i → (pl i).suppSumProdDef (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact artin_galois_prop_of_sum_lem hM hA hC pl a N e hx ha he h_step_hyp_30152 h_step_hyp_4914 hinj
  | succ n ih =>
    intro p hp i
    have h0 := artin_galois_prop_of_sum_lem hM hA hC pl a N e hx ha he h_step_hyp_30152 h_step_hyp_4914 hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [coeff_eq_lem_944, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem lin_indep_prop_lem_4 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → Place k F) (a : ι → ℕ) (N : Place k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).suppSumProdDef (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_step_hyp_30152 : ∀ i, (pl i).nat_deg_exists_lem (e i) = a i)
    (h_step_hyp_4914 : ∀ i j, pl j ≠ pl i → (pl i).suppSumProdDef (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrep : ∀ y : IntermediateField.adjoin k ({x} : Set F),
      ∃ r s : k[X], aeval x s ≠ 0 ∧ (y : F) = aeval x r / aeval x s := by
    intro y
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).mp y.2
    by_cases hs : aeval x s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  have hD : ∏ j, aeval x (s (g j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs (g j)
  have key : ∀ j, (g j : F) * ∏ l, aeval x (s (g l)) =
      aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) := by
    intro j
    rw [map_mul, map_prod, hrs (g j),
      ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s (g l))) (Finset.mem_univ j)]
    have := hs (g j)
    field_simp
  have hsum : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j = 0 := by
    have h : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j =
        (∑ j, g j • e j) * ∏ l, aeval x (s (g l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key j, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [h, hg, zero_mul]
  have witt_subspace_eq_zero_lem_174 : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using witt_subspace_eq_zero_lem_10 hM hA hC hx0 pl a N e hx ha he h_step_hyp_30152 h_step_hyp_4914 hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, witt_subspace_eq_zero_lem_174, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem artin_galois_ne_zero_lem_448 (hW : ArtinGaloisStruct22) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (T : Finset (Place k F)) (P : Place k F) (hP : P ∈ T) (N : Place k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.nat_deg_exists_lem f = P.nat_deg_exists_lem u ∧ ∀ Q ∈ T, Q ≠ P → Q.suppSumProdDef (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.nat_deg_exists_lem u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_30152⟩ := artin_galois_ne_zero_lem_660 hM hA P hu rfl hfP
  rw [add_sub_cancel] at coeff_ne_zero_of_val_lem h_step_hyp_30152
  refine ⟨f, coeff_ne_zero_of_val_lem, h_step_hyp_30152, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem artin_galois_ne_zero_lem_400 : IsArtinGaloisEqPred2036 := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.nat_deg_exists_lem x
  have hT : ∀ P ∈ T, 0 < P.nat_deg_exists_lem x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.nat_deg_exists_lem st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.nat_deg_exists_lem st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.suppSumProdDef (Q.nat_deg_exists_lem x) st.1 ∧ Q.suppSumProdDef (Q.nat_deg_exists_lem x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, h_le_hyp_532⟩ :=
      artin_galois_ne_zero_lem_448 hW hM hA T P.1 P.2 (fun Q => Q.nat_deg_exists_lem x) (one_ne_zero (α := F))
    obtain ⟨t, matrix_linear_exists_lem_1318, htP, h_step_hyp_22374⟩ :=
      artin_galois_ne_zero_lem_448 hW hM hA T P.1 P.2 (fun Q => Q.nat_deg_exists_lem x) (P.1.matrix_linear_ne_zero_lem_230 hP)
    refine ⟨(s, t), hs0, ?_, matrix_linear_exists_lem_1318, ?_, fun Q hQ hQP => ⟨h_le_hyp_532 Q hQ hQP, h_step_hyp_22374 Q hQ hQP⟩⟩
    · rw [hsP, P.1.artin_galois_eq_zero_lem_10 hM]
    · rw [htP, P.1.matrix_linear_exists_lem_1188 hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.nat_deg_exists_lem x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine lin_indep_prop_lem_4 hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.nat_deg_exists_lem x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j matrix_linear_eq_lem_8968 ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.nat_deg_exists_lem (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.artin_galois_eq_lem_18 hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have matrix_linear_exists_lem_1318 : i.1.1.suppSumProdDef 0 (st j.1).2 := i.1.1.sum_mem_lem_1812 (hT _ i.1.2).le ht
      simpa using i.1.1.matrix_linear_le_lem_176 hM hs (artin_galois_prop_lem_1450 hM hC i.1.1 matrix_linear_exists_lem_1318 (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at matrix_linear_eq_lem_8968 ha
      subst matrix_linear_eq_lem_8968
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have h_card_le_hyp_66 : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.nat_deg_exists_lem x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.nat_deg_exists_lem x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← h_card_le_hyp_66]
  exact_mod_cast hcard

end Arithmetic2.CoreArithmeticNs3662
