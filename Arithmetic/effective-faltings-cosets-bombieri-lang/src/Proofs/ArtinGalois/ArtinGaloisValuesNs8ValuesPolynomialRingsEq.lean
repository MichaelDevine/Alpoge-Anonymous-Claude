module

public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting.ArtinGaloisValuesNs8

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm

section Values

variable {R : Type} [CommRing R]

lemma polynomial_rings_eq_zero_lem_332 (x : ℕ → R) : SearchProcedure.val x [] = 0 := by simp [SearchProcedure.val]

lemma polynomial_rings_eq_lem_862 (x : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    SearchProcedure.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + SearchProcedure.val x p := by
  simp [SearchProcedure.val]

lemma matrix_linear_eq_lem_12576 (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p ++ q) = SearchProcedure.val x p + SearchProcedure.val x q := by
  simp [SearchProcedure.val]

lemma matrix_linear_eq_lem_32 {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : SearchProcedure) : f (SearchProcedure.val x p) = SearchProcedure.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [polynomial_rings_eq_zero_lem_332]
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma combinatorics_graph_eq_lem_1748 {x x' : ℕ → R} {p : SearchProcedure} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    SearchProcedure.val x p = SearchProcedure.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma mvpoly_poly_eq_lem_1990 (x : ℕ → R) (p : SearchProcedure) :
    SearchProcedure.val x p = aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [matrix_linear_eq_lem_32]
  simp

lemma witt_subspace_eq_of_mvpoly_poly_lem_350 (hL : IsMvpolyPolyDerivIffPred) (p q : SearchProcedure) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.core_arithmetic_prop_lem_12 q) = SearchProcedure.val X p - SearchProcedure.val X q ∧
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = SearchProcedure.val X p * SearchProcedure.val X q ∧
    (∀ l, SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.tendsto_exists_lem l) = pderiv l (SearchProcedure.val X p)) ∧
    (p.polynomialRingsDef_22 = true ↔ SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma artin_galois_mem_lem_14 (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p.core_arithmetic_prop_lem_12 q) = SearchProcedure.val x p - SearchProcedure.val x q := by
  rw [mvpoly_poly_eq_lem_1990, (witt_subspace_eq_of_mvpoly_poly_lem_350 hL p q).1, map_sub, ← mvpoly_poly_eq_lem_1990, ← mvpoly_poly_eq_lem_1990]

lemma artin_galois_mem_lem_24 (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p.mul q) = SearchProcedure.val x p * SearchProcedure.val x q := by
  rw [mvpoly_poly_eq_lem_1990, (witt_subspace_eq_of_mvpoly_poly_lem_350 hL p q).2.1, map_mul, ← mvpoly_poly_eq_lem_1990, ← mvpoly_poly_eq_lem_1990]

lemma mvpoly_poly_deriv_eq_lem_174 (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) (p : SearchProcedure) (l : ℕ) :
    SearchProcedure.val x (p.tendsto_exists_lem l) = aeval x (pderiv l (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [mvpoly_poly_eq_lem_1990, (witt_subspace_eq_of_mvpoly_poly_lem_350 hL p p).2.2.1]

lemma artin_galois_eq_zero_lem_378 (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) {p : SearchProcedure}
    (h : p.polynomialRingsDef_22 = true) : SearchProcedure.val x p = 0 := by
  rw [mvpoly_poly_eq_lem_1990, (witt_subspace_eq_of_mvpoly_poly_lem_350 hL p p).2.2.2.1 h, map_zero]

lemma mvpoly_poly_ne_zero_lem_290 (hL : IsMvpolyPolyDerivIffPred) {p : SearchProcedure} (h : p.polynomialRingsDef_22 = false) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (witt_subspace_eq_of_mvpoly_poly_lem_350 hL p p).2.2.2] at h0
  simp [h0] at h

lemma artin_galois_eq_of_abs_sum_lem (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) : ∀ p q : List SearchProcedure,
    SearchProcedure.val x (SearchProcedure.sum_eq_lem_42 p q) =
      ∑ l ∈ Finset.range p.length, SearchProcedure.val x (p.getD l []) * SearchProcedure.val x (q.getD l [])
  | [], q => by simp [SearchProcedure.sum_eq_lem_42, polynomial_rings_eq_zero_lem_332]
  | a :: p, [] => by simp [SearchProcedure.sum_eq_lem_42, polynomial_rings_eq_zero_lem_332]
  | a :: p, b :: q => by
    rw [show SearchProcedure.sum_eq_lem_42 (a :: p) (b :: q) = a.mul b ++ SearchProcedure.sum_eq_lem_42 p q by simp [SearchProcedure.sum_eq_lem_42],
      matrix_linear_eq_lem_12576, artin_galois_mem_lem_24 hL, artin_galois_eq_of_abs_sum_lem hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma abs_eq_zero_lem_104 {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma artin_galois_eq_zero_lem_108 (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) (p q : List SearchProcedure)
    (hq : ∀ b ∈ q, SearchProcedure.val x b = 0) : SearchProcedure.val x (SearchProcedure.sum_eq_lem_42 p q) = 0 := by
  rw [artin_galois_eq_of_abs_sum_lem hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases abs_eq_zero_lem_104 q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, polynomial_rings_eq_zero_lem_332, mul_zero]

lemma artin_galois_eq_lem_9428 (hL : IsMvpolyPolyDerivIffPred) (x : ℕ → R) (l : List PolynomialRingsNs1712) :
    SearchProcedure.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => SearchProcedure.val x P.1).prod := by
  induction l with
  | nil => simp [SearchProcedure.val]
  | cons P l ih => rw [List.foldr_cons, artin_galois_mem_lem_24 hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def IsMvpolyPolyExistsPred226 {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma artin_galois_eq_lem_2026 {ι : Type} (e : ι → ℕ) (p : SearchProcedure)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p) = SearchProcedure.val X p := by
  rw [matrix_linear_eq_lem_32]
  exact combinatorics_graph_eq_lem_1748 fun m hm i hi => by
    rw [IsMvpolyPolyExistsPred226, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma artin_galois_eq_lem_5172 {ι R : Type} [CommRing R] (e : ι → ℕ) (p : SearchProcedure)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p) = SearchProcedure.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, artin_galois_eq_lem_2026 e p hp,
    ← mvpoly_poly_eq_lem_1990]

section ConvexMeasureNs2232

variable {σ : Type}

def mvpolyPolySuppDef_70 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma coeff_sum_mem_of_mvpoly_poly_lem_12 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    mvpolyPolySuppDef_70 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma artin_galois_le_of_mvpoly_poly_lem_70 (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_70 (P + Q) ≤ mvpolyPolySuppDef_70 P + mvpolyPolySuppDef_70 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_12 (s := P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_12 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_12 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma supp_eq_of_mvpoly_poly_lem_4 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_70 (-P) = mvpolyPolySuppDef_70 P := by
  simp [mvpolyPolySuppDef_70, support_neg]

lemma mvpoly_poly_supp_eq_zero_lem_16 (d : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_70 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [mvpolyPolySuppDef_70, hc]
  · simp [mvpolyPolySuppDef_70, support_monomial, hc]

lemma sum_le_of_mvpoly_poly_lem_16 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_70 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_70 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_70]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (artin_galois_le_of_mvpoly_poly_lem_70 _ _).trans (by omega)

lemma artin_galois_le_of_mvpoly_poly_lem_16 (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_70 (P * Q) ≤ mvpolyPolySuppDef_70 P * mvpolyPolySuppDef_70 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (sum_le_of_mvpoly_poly_lem_16 _ _).trans ?_
  calc ∑ a ∈ P.support, mvpolyPolySuppDef_70 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_16 _ _).trans
          (by simp [mvpoly_poly_supp_eq_zero_lem_16, Int.natAbs_mul])
    _ = mvpolyPolySuppDef_70 P * mvpolyPolySuppDef_70 Q := by rw [mvpolyPolySuppDef_70, mvpolyPolySuppDef_70, Finset.sum_mul_sum]

lemma mvpoly_poly_prod_le_lem_4 : mvpolyPolySuppDef_70 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', mvpoly_poly_supp_eq_zero_lem_16]
  rfl

lemma prod_le_of_mvpoly_poly_lem_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_70 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_70 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_prod_le_lem_4]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (artin_galois_le_of_mvpoly_poly_lem_16 _ _).trans (Nat.mul_le_mul_left _ ih)

lemma det_nat_deg_le_of_matrix_lem {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, mvpolyPolySuppDef_70 (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ mvpolyPolySuppDef_70 M.det ≤ s.factorial * B ^ s := by
  have h_step_hyp_63322 : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        mvpolyPolySuppDef_70 (Equiv.Perm.sign σ' • Q) = mvpolyPolySuppDef_70 Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, supp_eq_of_mvpoly_poly_lem_4]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(h_step_hyp_63322 σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (sum_le_of_mvpoly_poly_lem_16 _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), mvpolyPolySuppDef_70 (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ h_step_hyp_41796 : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(h_step_hyp_63322 σ' _).2]
          refine (prod_le_of_mvpoly_poly_lem_4 _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma tot_deg_le_lem_140 (e : σ → ℕ) (L : List ℕ) :
    ((L.map (IsMvpolyPolyExistsPred226 e)).prod).totalDegree ≤ L.length ∧
      mvpolyPolySuppDef_70 (L.map (IsMvpolyPolyExistsPred226 e)).prod ≤ 1 := by
  induction L with
  | nil => simp [mvpoly_poly_prod_le_lem_4]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (IsMvpolyPolyExistsPred226 e i).totalDegree ≤ 1 ∧ mvpolyPolySuppDef_70 (IsMvpolyPolyExistsPred226 e i) ≤ 1 := by
      unfold IsMvpolyPolyExistsPred226
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, mvpoly_poly_supp_eq_zero_lem_16]; rfl⟩
      · simp [mvpolyPolySuppDef_70]
    refine ⟨(totalDegree_mul _ _).trans ?_, (artin_galois_le_of_mvpoly_poly_lem_16 _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma artin_galois_eq_of_tot_deg_abs_lem (e : σ → ℕ) (E : ℕ) : ∀ p : SearchProcedure, (∀ m ∈ p, m.2.length ≤ E) →
    (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p).totalDegree ≤ E ∧ mvpolyPolySuppDef_70 (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p) ≤ p.length
  | [], _ => by simp [polynomial_rings_eq_zero_lem_332, mvpolyPolySuppDef_70]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := tot_deg_le_lem_140 e m.2
    obtain ⟨h3, h4⟩ := artin_galois_eq_of_tot_deg_abs_lem e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (IsMvpolyPolyExistsPred226 e)).prod).totalDegree ≤ E ∧
        mvpolyPolySuppDef_70 ((if m.1 then -1 else 1) * (m.2.map (IsMvpolyPolyExistsPred226 e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, supp_eq_of_mvpoly_poly_lem_4]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [polynomial_rings_eq_lem_862]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (artin_galois_le_of_mvpoly_poly_lem_70 _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end ConvexMeasureNs2232

lemma artin_galois_le_of_abs_lem_6 {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (artin_galois_le_of_abs_lem_6 h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma artin_galois_le_lem_2532 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma artin_galois_le_lem_1780 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma tot_deg_le_lem_4 {σ : Type} (e : σ → ℕ) {p : SearchProcedure} {E : ℕ} (h : encode p ≤ E) :
    (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p).totalDegree ≤ E ∧ mvpolyPolySuppDef_70 (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := artin_galois_eq_of_tot_deg_abs_lem e E p fun m hm =>
    (length_le_encode _).trans ((artin_galois_le_lem_1780 m).trans ((artin_galois_le_of_abs_lem_6 hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma artin_galois_prop_lem_1846 {σ : Type} (e : σ → ℕ) {p : SearchProcedure} {E : ℕ} (h : encode p ≤ E) :
    Bounded2 E (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p) :=
  ⟨(tot_deg_le_lem_4 e h).1, (tot_deg_le_lem_4 e h).2.trans Nat.lt_two_pow_self.le⟩

def IsArtinGaloisLePred28 (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma artin_galois_le_lem_68 (E : ℕ) : E ≤ IsArtinGaloisLePred28 E := by
  unfold IsArtinGaloisLePred28
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma artin_galois_le_lem_3426 {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ IsArtinGaloisLePred28 E ∧ s.factorial * E ^ s ≤ 2 ^ IsArtinGaloisLePred28 E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold IsArtinGaloisLePred28; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold IsArtinGaloisLePred28; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma core_arithmetic_le_lem_5596 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, witt_subspace_prop_of_mvpoly_poly_lem_190 h hp, witt_subspace_prop_of_mvpoly_poly_lem_190 h hq, h1, h2⟩

lemma artin_galois_iff_lem_470 {a : ℕ} {L : List ℕ} {p : SearchProcedure} :
    p.IsAbsLtPred28 a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [SearchProcedure.IsAbsLtPred28]

lemma artin_galois_lt_lem_288 {a : ℕ} {p : SearchProcedure} (h : p.IsAbsLtPred28 a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using artin_galois_iff_lem_470.1 h m hm i hi

lemma artin_galois_iff_lem_826 {a : ℕ} {p : SearchProcedure} :
    p.polynomialRingsDef_24 a = true ↔ p.IsAbsLtPred28 a [] = true ∧ p.polynomialRingsDef_22 = false := by
  simp [SearchProcedure.polynomialRingsDef_24]

lemma polynomial_rings_ne_zero_lem_4 (hL : IsMvpolyPolyDerivIffPred) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : SearchProcedure}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.polynomialRingsDef_22 = false) : SearchProcedure.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : SearchProcedure.val (IsMvpolyPolyExistsPred226 (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    mvpoly_poly_ne_zero_lem_290 hL hz (by rw [← artin_galois_eq_lem_2026 _ p hr, h, map_zero])
  rw [← artin_galois_eq_lem_5172 _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (SearchProcedure.val (IsMvpolyPolyExistsPred226 (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma artin_galois_mem_lem_720 {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : SearchProcedure}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : SearchProcedure.val x p ∈ S := by
  induction p with
  | nil => rw [polynomial_rings_eq_zero_lem_332]; exact zero_mem S
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma card_prod_le_lem {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma val_lt_lem_94 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, h_lt_hyp_788⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (card_prod_le_lem O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, h_lt_hyp_788⟩

lemma val_eq_of_abs_lem {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : SearchProcedure, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (SearchProcedure.val x p) < 1
  | [], _ => by simp [polynomial_rings_eq_zero_lem_332]
  | m :: p, h => by
    rw [polynomial_rings_eq_lem_862]
    refine Valuation.map_add_lt _ ?_
      (val_eq_of_abs_lem O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact val_lt_lem_94 O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma val_lt_lem_232 {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma artin_galois_eq_of_abs_lem_12 {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := artin_galois_eq_of_abs_lem_12 B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma artin_galois_exists_lem_410 {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma artin_galois_mem_lem_406 {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma artin_galois_eq_lem_4602 {K : Type} [Field K] (C : PolynomialRingsNs1598) {x' : ℕ → K}
    (polynomial_rings_eq_lem_148 : ∀ q ∈ C.polynomialRingsDef_1160, SearchProcedure.val x' q = 0) {t : ℕ} (ht : t ∈ C.complex_analytic_eq_lem_98) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.polynomialRingsDef_1160 := by
    simp only [PolynomialRingsNs1598.polynomialRingsDef_1160, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := polynomial_rings_eq_lem_148 _ hm
  simp [SearchProcedure.val] at h
  linear_combination h

end Arithmetic2.V.SchemeSetting.ArtinGaloisValuesNs8
