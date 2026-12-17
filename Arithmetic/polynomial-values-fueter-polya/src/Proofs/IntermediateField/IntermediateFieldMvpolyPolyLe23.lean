module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero9
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.WittVector.WittMvpolySubmodule18

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial Module aux_sym_5167.V.AuxNs6735
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_131 prod_le_of_mvpoly_finset_lem_3 sum_le_of_mvpoly_finset_lem_16 aux_lem_10125 mvpoly_eq_lem_190)
open Fintype (card)

namespace AuxNs1354

theorem aux_le_lem_7424 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem aux_le_lem_5165 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aux_le_lem_7424 hG (by omega))

theorem aux_le_lem_2773 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_7424 hG h

theorem aux_le_lem_9758 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_5165 hG ha hc

theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : aux_sym_388 a P) : aux_sym_388 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, aux_sym_6714 h hb, he⟩

theorem aux_sym_413 {σ : Type} (k : ℕ) : aux_sym_388 k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [mvpoly_eq_lem_190]
  exact Nat.one_le_two_pow

theorem mvpoly_lem_83 {σ : Type} (k : ℕ) : aux_sym_388 k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem aux_lem_8754 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem prod_of_mvpoly_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, aux_sym_388 k (f i)) :
    aux_sym_388 (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (prod_le_of_mvpoly_finset_lem_3 s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem mvpoly_le_lem_128 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (pderiv i P) ≤ P.totalDegree * mvpolyCoeffSumDef_18 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  rw [show mvpolyCoeffSumDef_18 P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, aux_lem_10125, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_lem_311 m i).trans (le_totalDegree hm))

theorem mvpoly_lem_307 {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 k P) (i : σ) :
    aux_sym_388 (2 * k) (pderiv i P) := by
  refine ⟨(aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs702.aux_sym_6705 i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (mvpoly_le_lem_128 i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem le_of_mvpoly_lem_15 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (rename f P) ≤ mvpolyCoeffSumDef_18 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, aux_lem_10125]


theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : AuxNs4315 a p) :
    AuxNs4315 b p :=
  ⟨hp.1.trans h, fun k => aux_sym_6714 h (hp.2 k)⟩

theorem aux_sym_9346 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    mvpolyPolyEvalDef_14 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, aeval_eq_of_mvpoly_lem_60]
  rfl

theorem finset_sum_mem_of_mvpoly_lem_6 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, aux_sym_388 b (a.coeff k)) :
    aux_sym_388 (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, mvpolyCoeffSumDef_18 (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (le_of_mvpoly_lem_131 _ _).trans (by
          rw [X_pow_eq_monomial, aux_lem_10125, Int.natAbs_one, mul_one]
          exact (le_of_mvpoly_lem_15 _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem poly_coeff_of_mvpoly_lem_9 {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : AuxNs4315 b W)
    (k : ℕ) : aux_sym_388 (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact mvpoly_lem_83 _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : aux_sym_388 b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show mvpolyCoeffSumDef_18 (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, aux_lem_10125, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact aux_lem_8754 (hW.2 (k + 1)) hQ

theorem aux_lem_20031 {g g' : ℕ} {X : AuxStruct16} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : AuxNs302 g X y c w) : AuxNs302 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => aux_sym_10705 h (hS.size.1 j),
    fun l => aux_sym_10705 h (hS.size.2.1 l), fun i => aux_sym_10705 h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem aeval_of_mvpoly_lem_28 (aux_sym_8186 : AuxNs32.AuxNs263 G) (E : AuxNs1828) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, aux_sym_9536 k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : aux_sym_388 k P) : aux_sym_9536 (G k) E.y (aeval w P) :=
  (aux_sym_8186.2.1 E k ι).1 w _ hw ⟨P, 1, hP, aux_sym_413 k, by simp, by simp⟩

theorem aux_lem_23656 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (deriv : derivationDef_91 G) {g : ℕ} {X : AuxStruct16} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : AuxNs302 g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, aux_sym_9536 g y (u i)) :
    aux_sym_9536 (G^[4] g) y (aux_sym_7846 X.D u) := by
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := aux_le_lem_7424 hG (by omega)
  have aux_sym_4786 : aux_sym_9536 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_9536 (G g) y (m : X.K) := fun m hm =>
    (aux_sym_8186.1 E g _ _ aux_sym_4786 aux_sym_4786).2.2.2.2.2 m hm
  have h0 : aux_sym_9536 (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : aux_sym_9536 (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, aux_sym_9536 (G g) y x → aux_sym_9536 (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (aux_lem_20031 hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := aux_le_lem_7424 hG (by omega)
  have hentry : ∀ a i, aux_sym_9536 (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (aux_sym_8186.1 E _ _ _ (hD a _ (aux_sym_10705 hg (hu i)))
      (aux_sym_10705 hgg (aux_sym_8186.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := aux_le_lem_7424 hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (aux_sym_8186.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end AuxNs1354

open AuxNs1354 in
theorem aux_lem_10259 : AuxNs1354 := by
  intro free cover identities tree G G' hL aux_sym_8186 deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_step_55180 hξ
  classical
  have hG := hL.1
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => aux_le_lem_5421 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → aux_sym_9536 (G^[i] g) y x → aux_sym_9536 (G^[j] g) y x :=
    fun h hx => aux_sym_10705 (lv _ _ h) hx
  have aux_sym_8093 : ∀ {j : ℕ} {x : X.K}, aux_sym_9536 g y x → aux_sym_9536 (G^[j] g) y x :=
    fun hx => aux_sym_10705 (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_step_9361 : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, h_step_1308, aux_sym_5102, hT, hη, hrk, aux_sym_5024, h_step_30771⟩ := tree X hs B ξ hξ
  have h_step_50033 : ∀ β i, aux_sym_9536 g y (η β i) := fun β i => by
    rcases h_step_1308 β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact h_step_55180 β' i'
  have aux_sym_4786 : aux_sym_9536 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have aux_sym_3753 : aux_sym_9536 (G^[1] g) y (1 : X.K) := by
    simpa using (aux_sym_8186.1 E g _ _ aux_sym_4786 aux_sym_4786).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, h_step_7856, h_step_39649, h_step_52881, hW, hW', aux_sym_2099, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), aux_sym_388 (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      aux_sym_9536 (G^[3] g) y n ∧ aux_sym_9536 (G^[3] g) y m ∧ (β ≠ root →
      aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      aux_sym_7846 X.D (η (par β)) * η (par β) (pos β) * n = -(aux_sym_7846 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, mvpoly_lem_83 _, one_ne_zero, one_ne_zero, up (by norm_num) aux_sym_3753, up (by norm_num) aux_sym_3753,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨h_step_50033 β i, h_step_50033 (par β) i⟩) (hη β).1 (hη (par β)).1 (aux_sym_5024 β h).2
      have aux_sym_1515 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, aux_sym_388 (G^[2] g) Q → aux_sym_9536 (G^[3] g) y
          (aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [aeval_eq_of_mvpoly_lem_60]
        refine aeval_of_mvpoly_lem_28 aux_sym_8186 E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact aux_sym_8093 (j := 2) (hS.size.1 j)
        · exact aux_sym_8093 (j := 2) (h_step_50033 _ _)
        · exact aux_sym_8093 (j := 2) (h_step_50033 _ _)
      have hd : ∀ i, aux_sym_388 (G^[2] g) (pderiv i P) := fun i =>
        aux_sym_6714 (aux_le_lem_2773 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (mvpoly_lem_307 hPb i)
      exact ⟨P, _, _, hPb, h1, h2, aux_sym_1515 _ (hd _), aux_sym_1515 _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du h_step_3897 hPb h_step_27959 h_step_31662 h_step_42573 h_step_47164 hP using hex
  have hlj : ∀ β, aux_sym_9536 (G^[4] g) y (aux_sym_7846 X.D (η β)) := fun β =>
    aux_lem_23656 hG aux_sym_8186 deriv hS hs (η β) (h_step_50033 β)
  have h_step_40459 : aux_sym_9536 (G^[2] g) y ϑ := up (i := 1) (by norm_num) h_step_7856
  obtain ⟨a₀, h_step_29319, ha₀, ha₀', hsub, h_step_31350, h_step_29468⟩ : ∃ a₀ h_step_29319 : X.K, a₀ ≠ 0 ∧ h_step_29319 ≠ 0 ∧ a₀ - h_step_29319 = ϑ ∧
      aux_sym_9536 (G^[3] g) y a₀ ∧ aux_sym_9536 (G^[3] g) y h_step_29319 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) aux_sym_3753, up (by norm_num) aux_sym_3753⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (aux_sym_8186.1 E _ _ _ h_step_40459 h_step_40459).1, up (by norm_num) h_step_40459⟩
  have h_step_6062 : aux_sym_9536 (G^[3] g) y (mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [aux_sym_9346 c X.T ϑ _ hn]
    refine aeval_of_mvpoly_lem_28 aux_sym_8186 E _ (fun o => ?_)
      (aux_sym_6714 ?_ (finset_sum_mem_of_mvpoly_lem_6 _ _ _ (poly_coeff_of_mvpoly_lem_9 h_step_39649)))
    · rcases o with _ | j | i
      · exact h_step_40459
      · exact aux_sym_8093 (j := 2) (hS.size.1 j)
      · exact aux_sym_8093 (j := 2) (hS.size.2.2 i)
    · have := h_step_39649.1
      exact aux_le_lem_2773 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let aux_sym_991 : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => aux_sym_7846 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image h_step_3897 ∪
      {mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W), a₀, h_step_29319}
  have h_step_47734 : ∀ x ∈ aux_sym_991, x ≠ 0 ∧ aux_sym_9536 (G^[4] g) y x := by
    intro x hx
    simp only [aux_sym_991, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, aux_sym_8093 (h_step_50033 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨h_step_27959 β, up (by norm_num) (h_step_42573 β)⟩
    · exact ⟨h_step_31662 β, up (by norm_num) (h_step_47164 β)⟩
    · exact ⟨hW', up (by norm_num) h_step_6062⟩
    · exact ⟨ha₀, up (by norm_num) h_step_31350⟩
    · exact ⟨ha₀', up (by norm_num) h_step_29468⟩
  let F₀ : Finset X.K := aux_sym_991 ∪ aux_sym_991.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ aux_sym_9536 (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_step_47734 x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (h_step_47734 x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_step_47734 z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (aux_sym_8186.1 E _ _ _ (h_step_47734 z hz).2 (h_step_47734 z hz).2).2.2.2.1
  have h_step_2536 : ∀ x ∈ aux_sym_991, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have h_step_30058 : ∀ β i, η β i ∈ F₀ := fun β i => h_step_2536 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_step_45520 : ∀ β, (aux_sym_7846 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_2536 _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have h_step_12453 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_2536 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have h_step_21513 : ∀ β, (h_step_3897 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_2536 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have h_step_2507 : (mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_step_2536 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have h_step_40296 : a₀ ∈ F₀ :=
    h_step_2536 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_step_14041 : h_step_29319 ∈ F₀ := h_step_2536 _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have h_step_19327 : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := aux_le_lem_2773 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := aux_le_lem_2773 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := aux_le_lem_9758 hG h1 h2
    exact hcard.trans (aux_le_lem_2773 hG (k := 2) (b := g) (by omega))
  have h_step_10473 : aux_sym_991.card ≤ G^[5] g := by
    have h_step_49251 : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := aux_le_lem_9758 hG h_step_19327 h_step_49251
    have aux_sym_4030 := lv 3 4 (by norm_num)
    have hc : aux_sym_991.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (aux_le_lem_2773 hG (k := 4) (b := g) (by omega))
  have h_step_16341 : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ aux_sym_991.card + aux_sym_991.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (aux_le_lem_2773 hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), aux_sym_388 (G^[6] g) q ∧ AuxNs4315 (G^[6] g) a ∧
        aux_sym_636 c X.T q ≠ 0 ∧ aux_sym_636 c X.T q * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb h_step_6718 hq hnum using hrep
  have h_step_41146 : ∀ p r, mvpolyPolyEvalDef_14 c X.T ϑ (p * Polynomial.C r) = mvpolyPolyEvalDef_14 c X.T ϑ p * aux_sym_636 c X.T r := fun p r => by
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have h_step_41074 : F₀.card * G^[6] g ≤ G^[7] g := aux_le_lem_9758 hG h_step_16341 le_rfl
  obtain ⟨dl, h_step_29124, h_step_27451, h_step_3626⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, aux_sym_388 (G^[7] g) dl ∧
      aux_sym_636 c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, AuxNs4315 (G^[8] g) p ∧
        aux_sym_636 c X.T dl * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine aux_sym_6714 ?_ (prod_of_mvpoly_lem_2 Finset.univ q fun i _ => hqb i)
      simpa using h_step_41074
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans h_step_41074
      have h_step_40069 := lv 6 7 (by norm_num)
      have h_step_21241 : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        aux_le_lem_2773 hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((h_step_6718 f).1.trans (h_step_40069.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact aux_sym_6714 h_step_21241 (aux_lem_8754 ((h_step_6718 f).2 k) (prod_of_mvpoly_lem_2 _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_step_41146, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {aux_sym_636 c X.T dl, (aux_sym_636 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = aux_sym_636 c X.T dl ∨ x = (aux_sym_636 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, h_step_32963, h_step_14022, h_step_5725, hF0, h_step_29100, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (aux_sym_636 c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = aux_sym_636 c X.T dl ∨ x = (aux_sym_636 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {aux_sym_636 c X.T dl, (aux_sym_636 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact h_step_27451
      · exact inv_ne_zero h_step_27451
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_step_45376 := lv 7 8 (by norm_num)
  have h_step_16731 : ∀ f : {x // x ∈ F}, ∃ p, AuxNs4315 (G^[8] g) p ∧ aux_sym_636 c X.T dl * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ p := by
    intro f
    rcases h_step_5725 f.1 f.2 with h | h | h
    · exact h_step_3626 ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact aux_sym_6714 (aux_le_lem_2773 hG (k := 7) (b := g) (by omega)) (aux_lem_8754 h_step_29124 h_step_29124)
        · exact mvpoly_lem_83 _
      · rw [h]
        show _ = Polynomial.eval₂ (aux_sym_636 c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact aux_sym_413 _
        · exact mvpoly_lem_83 _
      · rw [h, mul_inv_cancel₀ h_step_27451]
        simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_one]
  choose el h_step_26954 h_step_16731 using h_step_16731
  have h_step_22914 : aux_sym_9536 (G^[8] g) y (aux_sym_636 c X.T dl) := by
    rw [aeval_eq_of_mvpoly_lem_60]
    refine aeval_of_mvpoly_lem_28 aux_sym_8186 E _ (fun l => ?_) h_step_29124
    rcases l with j | i
    · exact aux_sym_8093 (j := 7) (hS.size.1 j)
    · exact aux_sym_8093 (j := 7) (hS.size.2.2 i)
  have h_step_36600 : aux_sym_9536 (G^[9] g) y (aux_sym_636 c X.T dl)⁻¹ := (aux_sym_8186.1 E _ _ _ h_step_22914 h_step_22914).2.2.2.1
  have h_step_34892 : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, aux_sym_9536 (G' g) y x := by
    intro x hx
    refine aux_sym_10705 h_step_34892 ?_
    rcases h_step_5725 x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) h_step_22914
    · exact h_step_36600
  let 𝓜 : AuxNs400 γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_step_29100 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_step_32963 _ (h_step_30058 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_step_32963 _ (h_step_12453 β)⟩
      u' := fun β => ⟨(h_step_3897 β)⁻¹, h_step_32963 _ (h_step_21513 β)⟩
      aux_sym_4184 := fun β => ⟨(aux_sym_7846 X.D (η β))⁻¹, h_step_32963 _ (h_step_45520 β)⟩
      monic := ⟨h_step_52881, fun _ => Polynomial.monic_X⟩
      aux_sym_8621 := fun β => (hη β).2.2
      aux_sym_10494 := hrk
      step := fun β h => ⟨(aux_sym_5024 β h).1, fun i hi => Subtype.ext ((aux_sym_5024 β h).2 i hi)⟩ }
  have hmb : AuxNs4843 (G' g) 𝓜 := by
    have h_step_36220 := lv 1 8 (by norm_num)
    have h_step_163 := lv 8 9 (by norm_num)
    refine ⟨?_, aux_sym_6714 (h_step_45376.trans (h_step_163.trans h_step_34892)) h_step_29124,
      of_mvpoly_poly_lem_7 ((show G g ≤ G^[8] g from h_step_36220).trans (h_step_163.trans h_step_34892)) h_step_39649,
      fun f => of_mvpoly_poly_lem_7 (h_step_163.trans h_step_34892) (h_step_26954 f),
      fun β => aux_sym_6714 ((show G g ≤ G^[8] g from h_step_36220).trans (h_step_163.trans h_step_34892)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have h_step_40458 := lv 0 6 (by norm_num)
    have h_step_48463 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := aux_le_lem_2773 hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at h_step_40458
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans h_step_34892)
  let e : {x // x ∈ F} := ⟨_, h_step_32963 _ h_step_2507⟩
  have aux_sym_8526 : AuxNs145 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun aux_sym_5102 i, ?_, ?_⟩
    · show (aux_sym_7846 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [aux_sym_5102]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, aux_eq_lem_555 (hη β).1 (hη (par β)).1 (h_step_27959 β) (h_step_31662 β) h3⟩
      · show (du β)⁻¹ * aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_step_27959 β)
      · show (h_step_3897 β)⁻¹ * aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_step_31662 β)
  have h_step_15435 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      AuxNs1139 (aux_decl_31 c) c' → IsUnit (aux_sym_636 c' T' 𝓜.dl) → mvpolyPolyEvalDef_14 c' T' Θ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c' T' 𝓜.dl * v' f = mvpolyPolyEvalDef_14 c' T' Θ (𝓜.el f)) →
      AuxNs1139 (aux_decl_31 (optionDef_25 c X.T ϑ Subtype.val)) (optionDef_25 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_step_52881 aux_sym_2099 hW h_step_16731 (free X.K X.κ γ (Fin X.s) c X.T h_step_15435 X.basis.1 S c' T' hc') hunit hΘ hv'
  let aux_sym_6198 : {x // x ∈ F} := ⟨a₀, h_step_32963 _ h_step_40296⟩
  let sa' : {x // x ∈ F} := ⟨h_step_29319, h_step_32963 _ h_step_14041⟩
  let aux_sym_6682 : {x // x ∈ F} := ⟨(aux_sym_636 c X.T dl)⁻¹, h_step_14022⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    aux_sym_10705 ((lv 1 9 (by norm_num)).trans h_step_34892) h_step_7856, fun f => hFs f.1 f.2, ?_, ?_, h_step_27451, hW, h_step_16731, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') aux_sym_8526
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨aux_sym_6198, sa', aux_sym_6682, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_step_32556 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_step_32556 (MvPolynomial.X (Sum.inr (some aux_sym_6198)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [aux_decl_31, RingHom.mem_ker, map_sub, aeval_X, optionDef_25, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_step_32556 (MvPolynomial.X (Sum.inr (some aux_sym_6682)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [aux_decl_31, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, optionDef_25,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← aeval_eq_of_mvpoly_lem_60]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_27451))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, optionDef_25, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← aeval_eq_of_mvpoly_lem_60] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_step_32556 aux_sym_8526).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_step_30771 β
    exact ⟨β', π, h⟩

end aux_sym_5167.V.aux_sym_7037.Field
