module
public import Proofs.Polynomial.PolyRingHomFinset10
public import Proofs.Polynomial.PolyCoeffSum
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89
public import Proofs.NumberField.NumberFieldPolySubmodule3
public import Proofs.Polynomial.PolyRingHomFinset5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace AuxStruct2

private theorem coeff_eq_of_poly_lem_34 {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem poly_le_of_coeff_lem_8 {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : AuxStruct2 R) {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem le_of_coeff_lem_8 (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.aux_sym_3472.size u ≤ G^[i + 2] b := by
  refine ν.le_of_poly_coeff_lem_8 hG (poly_le_of_coeff_lem_8 fun l hl => ?_) (fun l => poly_le_of_coeff_lem_8 fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem le_of_coeff_lem_13 (hu : ν.aux_sym_3472.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.poly_le_lem_3 hG (ν.aux_decl_80.aux_le_lem_10105 hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.aux_decl_80.poly_le_lem_3 hG hu)) (by omega)⟩

private theorem coeff_le_lem_20 (hu : ν.aux_sym_3472.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.aux_le_lem_10105 hG (ν.aux_decl_80.aux_le_lem_10105 hG hu l) k

theorem aux_le_lem_13 (hu : ν.aux_sym_3472.size u ≤ G^[i] b) : ν.aux_sym_3472.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.le_of_coeff_lem_8 hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [coeff_eq_of_poly_lem_34] at h
    obtain ⟨h1, h2⟩ := ν.le_of_coeff_lem_13 hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [coeff_eq_of_poly_lem_34]
    exact ν.coeff_le_lem_20 hG hu l k

theorem aux_le_lem_1209 (hu : ν.aux_sym_3472.size u ≤ G^[i] b) : ν.aux_sym_3472.size (aux_decl_624 u) ≤ G^[i + 16] b := by
  unfold aux_decl_624
  exact hG.up (ν.aux_le_lem_13 hG (ν.aux_decl_80.aux_sym_3250 hG (ν.aux_le_lem_13 hG hu))) (by omega)

theorem aux_le_lem_4925 (hq : ν.aux_sym_3472.size q ≤ G^[i] b) (hu : ν.aux_sym_3472.size u ≤ G^[i] b) :
    ν.aux_sym_3472.size (aux_decl_499 q u) ≤ G^[i + 18] b := by
  unfold aux_decl_499
  exact hG.up (ν.aux_sym_3472.aux_lem_490 hG
    (ν.aux_sym_3472.aux_sym_351 hG (hG.up (ν.aux_decl_80.aux_sym_3250 hG hq) (by omega)) (ν.aux_le_lem_1209 hG hu))
    (ν.aux_sym_3472.aux_sym_351 hG (ν.aux_le_lem_1209 hG hq) (hG.up (ν.aux_decl_80.aux_sym_3250 hG hu) (by omega)))) (by omega)

theorem aux_le_lem_3561 (hq : ν.aux_sym_3472.size q ≤ G^[i] b) (hu : ν.aux_sym_3472.size u ≤ G^[i] b)
    (aux_sym_6589 : ν.aux_sym_3472.size v ≤ G^[i] b) : ν.aux_sym_3472.size (aux_decl_533 q u v) ≤ G^[i + 20] b := by
  unfold aux_decl_533
  exact hG.up (ν.aux_sym_3472.aux_lem_490 hG
    (ν.aux_sym_3472.aux_sym_351 hG (hG.up hu (by omega)) (ν.aux_le_lem_4925 hG hq aux_sym_6589))
    (ν.aux_sym_3472.aux_sym_351 hG (hG.up aux_sym_6589 (by omega)) (ν.aux_le_lem_4925 hG hq hu))) (by omega)

omit ν in
theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8606.card_le_lem_87 (hd : d ≤ G^[i] b) : Nat.card (auxDef_43 d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (auxDef_43 d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.aux_le_lem_7996 (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem aux_le_lem_9397 {A : auxDef_43 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.aux_sym_3472.size (aux_decl_762 A) ≤ G^[i + 4] b := by
  unfold aux_decl_762
  have hc : (Finset.univ : Finset (auxDef_43 d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.card_le_lem_87 hd
  refine hG.up (ν.aux_sym_3472.aux_lem_504 hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.aux_decl_80.aux_sym_8920 hG (hG.up h2 (by omega)) (ν.aux_sym_8920 hG h1 (hA t))

theorem aux_le_lem_1474 {A : auxDef_43 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.aux_sym_3472.size (aux_decl_641 A) ≤ G^[i + 5] b := by
  unfold aux_decl_641
  have h1 := ν.aux_le_lem_9397 hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.aux_le_lem_6902 hG (hA t) (ν.aux_le_lem_111 hG))
  have h2 := ν.aux_sym_3472.aux_sym_32 hG (ν.aux_decl_80.aux_le_lem_6656 hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.aux_sym_3472.aux_sym_266 hG h2 h1

theorem aux_le_lem_9052 (hu : ν.aux_sym_3472.size u ≤ G^[i] b) (t : auxDef_43 d) :
    ν.size (polyCoeffDef_55 d u t) ≤ G^[i + 2] b := by
  unfold polyCoeffDef_55
  exact ν.coeff_le_lem_20 hG hu _ _

theorem aux_le_lem_9010 {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.aux_sym_3472.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.aux_decl_80.aux_sym_8920 hG (hG.up hl (by omega)) (ν.aux_sym_8920 hG hk (ν.aux_sym_95 hG))

theorem aux_le_lem_9665 (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.aux_sym_3472.size (aux_decl_703 R n a) ≤ G^[i + 2] b := by
  unfold aux_decl_703
  exact ν.aux_le_lem_9010 hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem le_of_alg_hom_lem_67 {S : Type} [CommRing S] [Algebra R S] (μ : AuxStruct2 S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.aux_sym_3472.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (aux_decl_932 d q x y z) ≤ G^[i + 8] b := by
  unfold aux_decl_932
  have aux_sym_1538 : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.aux_le_lem_7996 (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.aux_lem_504 hG (i := i + 7) ?_ fun j hj => μ.aux_lem_504 hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up aux_sym_1538 (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans aux_sym_1538) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have h_step_4516 : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have aux_sym_5302 : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have h_step_43703 : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.coeff_le_lem_20 hG hq k j)
    have hy' := μ.aux_sym_32 hG (hG.up hy (show i ≤ i + 2 by omega)) aux_sym_5302
    have hz' := μ.aux_sym_32 hG (hG.up hz (show i ≤ i + 2 by omega)) h_step_4516
    have hx' := μ.aux_sym_32 hG (hG.up hx (show i ≤ i + 2 by omega)) h_step_43703
    have h1 := μ.aux_sym_351 hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.aux_sym_351 hG h1 (hG.up hz' (by omega))
    exact μ.aux_sym_351 hG h2 (hG.up hx' (by omega))

theorem aux_le_lem_2558 (hd : d ≤ G^[i] b) (hq : ν.aux_sym_3472.size q ≤ G^[i] b) (hw : ν.aux_sym_3472.size w ≤ G^[i] b)
    (hu : ν.aux_sym_3472.size u ≤ G^[i] b) (aux_sym_6589 : ν.aux_sym_3472.size v ≤ G^[i] b) :
    ν.aux_sym_3472.size (aux_decl_932 d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.aux_sym_3472.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.aux_decl_80.aux_le_lem_7162 _).trans (ν.aux_le_lem_7162 r)
  exact ν.le_of_alg_hom_lem_67 hG ν.aux_sym_3472 hμ hd hq hw hu aux_sym_6589

theorem le_of_card_lem_11 {ι : Type} [Fintype ι] [DecidableEq ι] {r : aux_sym_5642 ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : auxDef_58 ι) : ν.aux_decl_80.size (polyDef_109 r a) ≤ G^[i + 5] b := by
  simp only [polyDef_109, AuxNs150.auxDef_8968]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.aux_decl_80.aux_le_lem_9 hG hc fun l _ => ?_) (by omega)
  unfold AuxNs150.polyFinsetDef_3
  refine ν.aux_decl_80.aux_le_lem_6902 hG ?_ ?_
  · exact hG.up (ν.aux_decl_80.aux_lem_490 hG (ν.aux_le_lem_6656 hG (i := i)) (hG.up (ν.aux_sym_7420 hG (hr _)) (by omega))) (by omega)
  · exact ν.aux_decl_80.aux_lem_490 hG (ν.aux_decl_80.aux_sym_95 hG)
      (ν.aux_decl_80.aux_sym_351 hG (hG.up (ν.aux_sym_7420 hG (hr _)) (show i ≤ i + 1 by omega)) (ν.aux_le_lem_6656 hG (i := i)))

theorem le_of_coeff_lem_10 (hu : AuxNs5989 d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.aux_sym_3472.size u ≤ G^[i + 2] b := by
  refine ν.le_of_coeff_lem_8 hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end AuxStruct2

end aux_sym_5167.aux_sym_3096
