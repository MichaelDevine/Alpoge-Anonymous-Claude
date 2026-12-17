import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_ne_zero_lem_902 (hM : auxDef_6758) (hA : auxDef_4433) (P : aux_sym_9762 k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.aux_sym_61 u = m) (hw : P.aux_decl_218 (m + 1) w) :
    u + w ≠ 0 ∧ P.aux_sym_61 (u + w) = m := by
  have key : ¬ P.aux_decl_218 (m + 1) (u + w) := by
    intro h
    have h2 : P.aux_decl_218 (m + 1) (u + w - w) := P.aux_sym_3675 hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have aux_sym_8036 : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨aux_sym_8036, ?_⟩
  have aux_sym_1561 : P.aux_decl_218 m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.aux_lem_27824 (by omega) hw)
  have h1 := (P.aux_iff_lem_967 aux_sym_8036).mp aux_sym_1561
  have h3 : ¬ (m + 1 ≤ P.aux_sym_61 (u + w)) := fun h => key (Or.inr h)
  omega

private theorem aux_lem_14900 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k F) {t : F}
    (ht : P.aux_decl_218 0 t) (n : ℕ) : P.aux_decl_218 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.aux_sym_1816 hC 1
  | succ n ih => simpa [pow_succ] using P.aux_sym_1014 hM ih ht

private theorem aeval_of_poly_lem_13 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (P : aux_sym_9762 k F) {x : F}
    (hx : P.aux_decl_218 0 x) (q : k[X]) : P.aux_decl_218 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (aux_lem_14900 hM hC P hx n)

omit [AuxNs699 k F] in
private theorem alg_hom_coeff_eq_of_poly_lem_8 (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem coeff_eq_zero_of_poly_aeval_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → aux_sym_9762 k F) (a : ι → ℕ) (N : aux_sym_9762 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).aux_decl_218 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_step_26621 : ∀ i, (pl i).aux_sym_61 (e i) = a i)
    (h_step_4318 : ∀ i j, pl j ≠ pl i → (pl i).aux_decl_218 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra aux_sym_8999
  obtain ⟨i, hi, aux_sym_2099⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [aux_sym_8999]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi aux_sym_2099
  obtain ⟨h_step_41023, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.aux_decl_218 0 x := P.aux_lem_27824 (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.aux_decl_218 0 (aeval x q) := aeval_of_poly_lem_13 hM hA hC P hx0
  have h_step_12352 : ∀ j ∈ Finset.univ.erase i, P.aux_decl_218 (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases aux_sym_7039 : pl j = P
    · have h_step_54970 : P.aux_decl_218 0 (e j) := by
        rw [← aux_sym_7039]; exact Or.inr (by rw [h_step_26621 j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.aux_decl_218 (N P) (aeval x (p j)) := by
          rw [alg_hom_coeff_eq_of_poly_lem_8, hcj, map_zero, zero_add]
          simpa using P.aux_sym_1014 hM (hx i) (hreg (p j).divX)
        have h' : P.aux_decl_218 (N P) (aeval x (p j) * e j) := by simpa using P.aux_sym_1014 hM hxq h_step_54970
        exact P.aux_lem_27824 (by omega) h'
      · have hle : a i ≤ a j := aux_sym_2099 j ⟨aux_sym_7039.trans h_step_41023, hcj⟩
        have aux_sym_8036 : a j ≠ a i := fun h => hji (hinj i j aux_sym_7039 h)
        have h_step_13185 : P.aux_decl_218 (a j) (e j) := by rw [← aux_sym_7039]; exact Or.inr (h_step_26621 j).ge
        have h' : P.aux_decl_218 (a j) (aeval x (p j) * e j) := by simpa using P.aux_sym_1014 hM (hreg (p j)) h_step_13185
        exact P.aux_lem_27824 (by omega) h'
    · have h' : P.aux_decl_218 (N P) (aeval x (p j) * e j) := by
        simpa using P.aux_sym_1014 hM (hreg (p j)) (h_step_4318 i j aux_sym_7039)
      exact P.aux_lem_27824 (by omega) h'
  have hsum := P.sum_mem_of_finset_lem_38 hA (Finset.univ.erase i) (m + 1) _ h_step_12352
  have h_step_14239 : P.aux_decl_218 (N P) (x * aeval x (p i).divX) := by
    simpa using P.aux_sym_1014 hM (hx i) (hreg (p i).divX)
  have hx1 : P.aux_decl_218 1 (x * aeval x (p i).divX) := P.aux_lem_27824 (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) h_step_14239
  obtain ⟨aux_sym_2439, h_step_39075⟩ := aux_ne_zero_lem_902 hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← alg_hom_coeff_eq_of_poly_lem_8] at aux_sym_2439 h_step_39075
  have h_step_12338 : P.aux_sym_61 (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ aux_sym_2439 (he i), h_step_39075, h_step_26621 i, zero_add]
  obtain ⟨aux_sym_8036, -⟩ := aux_ne_zero_lem_902 hM hA P (mul_ne_zero aux_sym_2439 (he i)) h_step_12338 hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact aux_sym_8036 (hsplit.trans hp)

private theorem aux_eq_zero_lem_20 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → aux_sym_9762 k F) (a : ι → ℕ) (N : aux_sym_9762 k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).aux_decl_218 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_step_26621 : ∀ i, (pl i).aux_sym_61 (e i) = a i)
    (h_step_4318 : ∀ i j, pl j ≠ pl i → (pl i).aux_decl_218 (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact coeff_eq_zero_of_poly_aeval_lem hM hA hC pl a N e hx ha he h_step_26621 h_step_4318 hinj
  | succ n ih =>
    intro p hp i
    have h0 := coeff_eq_zero_of_poly_aeval_lem hM hA hC pl a N e hx ha he h_step_26621 h_step_4318 hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [alg_hom_coeff_eq_of_poly_lem_8, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem lin_indep_lem_4 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → aux_sym_9762 k F) (a : ι → ℕ) (N : aux_sym_9762 k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).aux_decl_218 (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (h_step_26621 : ∀ i, (pl i).aux_sym_61 (e i) = a i)
    (h_step_4318 : ∀ i j, pl j ≠ pl i → (pl i).aux_decl_218 (N (pl i)) (e j))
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
  have aux_sym_6647 : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using aux_eq_zero_lem_20 hM hA hC hx0 pl a N e hx ha he h_step_26621 h_step_4318 hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, aux_sym_6647, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem ne_zero_of_finset_lem_12 (hW : finsetDef_17) (hM : auxDef_6758) (hA : auxDef_4433)
    (T : Finset (aux_sym_9762 k F)) (P : aux_sym_9762 k F) (hP : P ∈ T) (N : aux_sym_9762 k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.aux_sym_61 f = P.aux_sym_61 u ∧ ∀ Q ∈ T, Q ≠ P → Q.aux_decl_218 (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.aux_sym_61 u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨aux_sym_8036, h_step_26621⟩ := aux_ne_zero_lem_902 hM hA P hu rfl hfP
  rw [add_sub_cancel] at aux_sym_8036 h_step_26621
  refine ⟨f, aux_sym_8036, h_step_26621, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem aux_lem_15619 : auxDef_12865 := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.aux_sym_61 x
  have hT : ∀ P ∈ T, 0 < P.aux_sym_61 x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.aux_sym_61 st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.aux_sym_61 st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.aux_decl_218 (Q.aux_sym_61 x) st.1 ∧ Q.aux_decl_218 (Q.aux_sym_61 x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, h_step_1917⟩ :=
      ne_zero_of_finset_lem_12 hW hM hA T P.1 P.2 (fun Q => Q.aux_sym_61 x) (one_ne_zero (α := F))
    obtain ⟨t, aux_sym_9449, htP, h_step_19783⟩ :=
      ne_zero_of_finset_lem_12 hW hM hA T P.1 P.2 (fun Q => Q.aux_sym_61 x) (P.1.aux_ne_zero_lem_266 hP)
    refine ⟨(s, t), hs0, ?_, aux_sym_9449, ?_, fun Q hQ hQP => ⟨h_step_1917 Q hQ hQP, h_step_19783 Q hQ hQP⟩⟩
    · rw [hsP, P.1.aux_lem_603 hM]
    · rw [htP, P.1.aux_eq_lem_12895 hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.aux_sym_61 x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine lin_indep_lem_4 hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.aux_sym_61 x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j aux_sym_7039 ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.aux_sym_61 (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.aux_lem_108 hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have aux_sym_9449 : i.1.1.aux_decl_218 0 (st j.1).2 := i.1.1.aux_lem_27824 (hT _ i.1.2).le ht
      simpa using i.1.1.aux_sym_1014 hM hs (aux_lem_14900 hM hC i.1.1 aux_sym_9449 (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at aux_sym_7039 ha
      subst aux_sym_7039
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have h_step_10088 : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.aux_sym_61 x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.aux_sym_61 x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← h_step_10088]
  exact_mod_cast hcard

end aux_sym_5167.AuxNs6291
