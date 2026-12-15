module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm

namespace WittSubspaceNs218

def mvpolyPolySuppDef_64 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mvpolyPolySuppDef_64 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) _ support_add, coeff_sum_mem_of_mvpoly_poly_lem_74 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_74 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_poly_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_64]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_eq_zero_lem_20 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyPolySuppDef_64]
  · simp [mvpolyPolySuppDef_64, support_monomial, hc]

theorem mvpoly_poly_supp_eq_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (-P) = mvpolyPolySuppDef_64 P := by
  simp [mvpolyPolySuppDef_64, support_neg]

theorem coeff_le_of_mvpoly_poly_lem_60 {σ : Type} (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : (P.coeff a).natAbs ≤ mvpolyPolySuppDef_64 P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.mp ha]

theorem abelian_heights_le_of_mvpoly_poly_lem_26 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (rename e P) ≤ mvpolyPolySuppDef_64 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_20]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    mvpolyPolySuppDef_64 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_64 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans ?_
  rw [mvpolyPolySuppDef_64, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, mvpoly_poly_supp_eq_zero_lem_20, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))


theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) :
    Bounded2 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (abelian_heights_le_of_mvpoly_poly_lem_26 e P).trans h.2⟩

theorem deriv_prop_of_mvpoly_poly_lem_30 {σ : Type} {g : ℕ} (i : σ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) :
    Bounded2 (3 * g) (pderiv i P) := by
  refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 P i).trans (h.1.trans (by omega)), (deriv_tot_deg_le_of_mvpoly_poly_lem_42 P i).trans ?_⟩
  calc P.totalDegree * mvpolyPolySuppDef_64 P ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (mvpoly_poly_supp_eq_lem_42 P).le.trans h.2⟩


theorem card_supp_le_of_mvpoly_poly_lem_30 {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ n := by
  classical
  let f : (Fin n →₀ ℕ) → Fin n → Fin (D + 1) := fun a i => ⟨min (a i) D, by omega⟩
  have hf : Set.InjOn f H.support := by
    intro a ha b hb hab
    have ha' i : a i ≤ D := ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree H i)).trans hD
    have hb' i : b i ≤ D := ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree H i)).trans hD
    ext i
    have := congrArg (fun u => (u i : ℕ)) hab
    simp only [f, min_eq_left (ha' i), min_eq_left (hb' i)] at this
    exact this
  calc H.support.card ≤ (Finset.univ : Finset (Fin n → Fin (D + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf
    _ = (D + 1) ^ n := by simp

theorem abelian_heights_prop_of_mvpoly_poly_lem_2 {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (IsPolyCoeffNatDegLePred6 : H.totalDegree ≤ D)
    (hcoeff : ∀ a, (H.coeff a).natAbs ≤ D) : mvpolyPolySuppDef_64 H ≤ (D + 1) ^ (n + 1) := by
  calc mvpolyPolySuppDef_64 H ≤ H.support.card • D := Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := by rw [smul_eq_mul]; exact Nat.mul_le_mul (card_supp_le_of_mvpoly_poly_lem_30 H IsPolyCoeffNatDegLePred6) (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm

theorem witt_subspace_eq_lem_644 {ι : Type} (β : ι → Unit) (m : ι →₀ ℕ) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : Unit → ℕ)) m = fun _ => Finsupp.weight 1 m := by
  funext u
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Subsingleton.elim (β l) u]

theorem weighted_homog_iff_of_mvpoly_poly_lem {ι : Type} (β : ι → Unit) (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : Unit → ℕ)) k ↔ P.IsHomogeneous (k ()) := by
  constructor
  · intro h m hm
    have := congrFun ((witt_subspace_eq_lem_644 β m).symm.trans (h hm)) ()
    simpa using this
  · intro h m hm
    rw [witt_subspace_eq_lem_644]
    funext u
    exact (h hm).trans (by rw [Subsingleton.elim u ()])

theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

theorem combinatorics_graph_le_lem_1434 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : x ≤ G x :=
  le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG x)

theorem witt_subspace_le_lem_534 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 2 ^ x ≤ G x :=
  (Nat.pow_le_pow_left (by omega) x).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x))

theorem witt_subspace_le_lem_294 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => combinatorics_graph_le_lem_1434 hG x) j _

theorem abelian_heights_le_lem_322 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G^[99] (g + d) := by
  set b := g + d with hb
  set y := G (G b) with hy
  have h1 : 2 ^ g + d ≤ G b := by
    have h2g : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    calc 2 ^ g + d ≤ 2 ^ g * (d + 1) := by nlinarith
      _ ≤ 2 ^ g * 2 ^ d := Nat.mul_le_mul_left _ hd
      _ = 2 ^ b := by rw [hb, pow_add]
      _ ≤ G b := witt_subspace_le_lem_534 hG b
  have h2 : 3 * g ≤ G b := le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG b)
  have hy1 : G (2 ^ g + d) ≤ y := hG.1 h1
  have hy2 : G (3 * g) ≤ y := hG.1 h2
  have hyb : 2 * b + 2 ≤ y :=
    (le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG b)).trans (combinatorics_graph_le_lem_1434 hG (G b))
  have hdb : d ≤ b := by omega
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * y + 2 * y * b := by gcongr
    _ = y * (2 * b + 2) := by ring
    _ ≤ y * y := Nat.mul_le_mul_left _ hyb
    _ ≤ G y := le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG y)
    _ = G^[3] b := rfl
    _ ≤ G^[99] b := witt_subspace_le_lem_294 hG (by norm_num) b

theorem witt_subspace_le_lem_1326 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g n : ℕ} (hn : n + 1 ≤ g) :
    G (2 ^ g) ≤ G^[99] g ∧ (G (2 ^ g) + 1) ^ (n + 1) ≤ 2 ^ G^[99] g := by
  set z := G (G g) with hz
  have hD : G (2 ^ g) ≤ z := hG.1 (witt_subspace_le_lem_534 hG g)
  have h_ne_zero_hyp_186 : g ≤ z := (combinatorics_graph_le_lem_1434 hG g).trans (combinatorics_graph_le_lem_1434 hG (G g))
  have hz3 : z * z ≤ G^[99] g :=
    calc z * z ≤ G z := le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG z)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := witt_subspace_le_lem_294 hG (by norm_num) g
  refine ⟨hD.trans (le_trans (by nlinarith) hz3), ?_⟩
  calc (G (2 ^ g) + 1) ^ (n + 1) ≤ (2 ^ G (2 ^ g)) ^ g :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hn)
    _ = 2 ^ (G (2 ^ g) * g) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ G^[99] g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul hD h_ne_zero_hyp_186).trans hz3)

def matrixDef_10 {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (s : Fin n) : Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

def matrixDef_68 {n : ℕ} (j : Fin n) (t : Fin n) : Fin n ⊕ Unit := if t = j then .inr () else .inl t

theorem matrix_det_eq_lem_138 {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (j : Fin n) :
    (Matrix.of fun s t => matrixDef_10 w s (matrixDef_68 j t)).det = w j := by
  have : (Matrix.of fun s t => matrixDef_10 w s (matrixDef_68 j t)) = (1 : Matrix (Fin n) (Fin n) F).updateCol j w := by
    ext s t
    by_cases ht : t = j
    · subst ht; simp [matrixDef_10, matrixDef_68]
    · simp [matrixDef_10, matrixDef_68, ht, Matrix.one_apply]
  rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem matrix_det_eq_lem_128 {F : Type} [Field F] {n : ℕ} (w : Fin n → F) :
    (Matrix.of fun s t => matrixDef_10 w s (.inl t)).det = 1 := by
  have : (Matrix.of fun s t => matrixDef_10 w s (.inl t)) = 1 := by
    ext s t; simp [matrixDef_10, Matrix.one_apply]
  rw [this, Matrix.det_one]

end WittSubspaceNs218

open WittSubspaceNs218 in
theorem witt_subspace_eq_lem_1542 : AbelianHeightsNs486 := by
  intro G G' hL h_eq_hyp_862 h_step_hyp_13586 g n N Φ hN hhom supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_33510 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (h_step_hyp_33510 (fun _ => 1) (by simp)) none)
  have h_ne_zero_hyp_1574 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans supp_coeff_le_of_mvpoly_poly_lem_80.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have diff_deriv_eq_lem_12 : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have h_step_hyp_47216 : WittSubspaceNs424.ConvexMeasurePermNs β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homog_iff_of_mvpoly_poly_lem β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (supp_coeff_le_of_mvpoly_poly_lem_80.1.trans hg2.le),
      fun α => (coeff_le_of_mvpoly_poly_lem_60 _ α).trans ((abelian_heights_le_of_mvpoly_poly_lem_26 e Φ).trans supp_coeff_le_of_mvpoly_poly_lem_80.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have witt_subspace_eq_zero_lem_174 : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (diff_deriv_eq_lem_12 none).trans_ne hx0
  have hv1 : ∀ s t, matrixDef_10 w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have matrix_linear_eq_lem_4296 : ∀ s (i : Unit), ∑ l, matrixDef_10 w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [matrixDef_10, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [diff_deriv_eq_lem_12, diff_deriv_eq_lem_12, ← hc]
    simp only [w]
    field_simp
    ring
  rcases h_step_hyp_13586 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => h_step_hyp_47216) F x' (matrixDef_10 w)
    witt_subspace_eq_zero_lem_174 diff_det_eq_of_matrix_lem_6 hv1 matrix_linear_eq_lem_4296 with ⟨H, h_ne_zero_hyp_280, ⟨⟨k, hk⟩, IsPolyCoeffNatDegLePred6, hcoeff⟩, h_step_hyp_45232⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := witt_subspace_le_lem_1326 hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), h_ne_zero_hyp_280, (weighted_homog_iff_of_mvpoly_poly_lem _ H k).1 hk,
      ⟨IsPolyCoeffNatDegLePred6.trans (h1.trans (hL.2 g)), ?_⟩, h_step_hyp_45232⟩
    calc mvpolyPolySuppDef_64 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := abelian_heights_prop_of_mvpoly_poly_lem_2 H IsPolyCoeffNatDegLePred6 hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    have val_fld_5668 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨matrixDef_68 j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => matrixDef_10 w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => matrixDef_10 w s (matrixDef_68 j t)).det
        rw [diff_deriv_eq_lem_12, matrix_det_eq_lem_138]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => matrixDef_10 w s (.inl t)).det
        rw [map_neg, diff_deriv_eq_lem_12, matrix_det_eq_lem_128, ← hc, mul_one]
    have h_eq_hyp_3116 : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded2 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, deriv_prop_of_mvpoly_poly_lem_30 _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 e supp_coeff_le_of_mvpoly_poly_lem_80)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, mvpoly_poly_tot_deg_eq_lem_20 (deriv_prop_of_mvpoly_poly_lem_30 _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 e supp_coeff_le_of_mvpoly_poly_lem_80))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := h_step_hyp_33510 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have h_step_hyp_44314 := h_eq_hyp_862 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f h_eq_hyp_3116 hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at h_step_hyp_44314
    have h_eq_zero_hyp_102 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => matrixDef_10 w s (I.1 t)).det
    have h_step_hyp_9594 : ∀ b, WittSubspaceNs424.logHeightDef β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have h_step_hyp_44948 : ∑ s : Fin n, WittSubspaceNs424.logHeightDef β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => h_step_hyp_9594 _
        _ = n * logHeight x' := by simp
    have h_eq_hyp_1790 : ∑ b : Unit, WittSubspaceNs424.logHeightDef β x' b ≤ logHeight x' := by simpa using h_step_hyp_9594 ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_step_hyp_51730 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, WittSubspaceNs424.logHeightDef β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left h_eq_hyp_1790 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have h_le_hyp_12796 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have log_height_abs_le_lem := (abelian_heights_le_lem_322 hG g (finrank ℚ F)).trans (hL.2 (g + finrank ℚ F))
    have h_eq_hyp_6764 : 2 * (G (2 ^ g + finrank ℚ F) : ℝ) + 2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) ≤
        (G' (g + finrank ℚ F) : ℝ) := by exact_mod_cast log_height_abs_le_lem
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    simp only [wittSubspaceDef_390] at hP ⊢
    have h_eq_hyp_1326 : logHeight x' ≤ 2 * (G (2 ^ g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by
      linarith
    have hB : 0 ≤ (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
