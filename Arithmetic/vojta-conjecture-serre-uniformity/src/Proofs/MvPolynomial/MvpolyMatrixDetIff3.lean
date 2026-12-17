import Proofs.NumberField.NumberFieldMvpolySubfield
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly41
import Proofs.MvPolynomial.MvpolyFinsetCoeff19
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890.aux_sym_7242
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4 (eq_of_mvpoly_lem_133 le_of_mvpoly_lem_32 sum_le_of_mvpoly_finset_lem_16 le_of_mvpoly_lem_131 prod_le_of_mvpoly_finset_lem_3
  aux_lem_10125)
open Fintype (card)

namespace AuxNs1829

theorem aux_iff_lem_499 {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    aux_sym_9536 (size L) y x ↔ AuxNs302 2 L y x := Iff.rfl

theorem aux_lem_2953 {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : aux_sym_388 g P) :
    aux_sym_270 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem aux_lem_15177 {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : aux_sym_9536 g y x) : AuxNs302 2 L y x :=
  aux_iff_lem_499.1 (aux_sym_10705 hg h)

theorem aux_sym_7953 (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem aux_le_lem_6860 {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [AuxNs2816.aux_eq_lem_10884]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem aux_lem_8729 (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, aux_le_lem_131 g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, aux_le_lem_6860 fun k hk => Nat.find_min ex hk⟩

theorem aux_le_lem_10443 {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ aux_sym_1741 a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [aux_sym_7953, aux_sym_1741]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem aux_lem_13267 {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : AuxNs302 2 (L + c) y x) :
    aux_sym_9536 (aux_sym_1741 a g) y x :=
  aux_sym_10705 (aux_le_lem_10443 hL hc) (aux_iff_lem_499.2 h)

theorem aux_eq_lem_9656 (a : ℕ) : aux_sym_4185 (a + 3) 1 = 1000 * (a + 4) := by
  unfold aux_sym_4185
  ring

theorem aux_le_lem_5969 (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem aux_le_lem_1316 {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (aux_le_lem_5969 a))

theorem mvpoly_eq_lem_168 {ι : Type} (i : ι) : mvpolyCoeffSumDef_18 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, aux_lem_10125]
  rfl

theorem eq_of_mvpoly_lem_23 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem aux_lem_349 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    mvpolyCoeffSumDef_18 (u • P) = mvpolyCoeffSumDef_18 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, eq_of_mvpoly_lem_133, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem mvpoly_det_le_of_matrix_lem_8 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, mvpolyCoeffSumDef_18 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    mvpolyCoeffSumDef_18 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, mvpolyCoeffSumDef_18 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(aux_lem_349 _ _).1]
          exact (prod_le_of_mvpoly_finset_lem_3 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(aux_lem_349 _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem aux_lem_5654 {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : AuxNs302 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (aux_le_lem_3984 L))
  · rw [sub_eq_add_neg]
    refine (le_of_mvpoly_lem_32 _ _).trans ?_
    rw [eq_of_mvpoly_lem_133, mvpoly_eq_lem_168, mvpoly_eq_lem_168]
    exact (Nat.pow_le_pow_right (by norm_num) (aux_le_lem_3984 L)).trans' (by norm_num)

theorem aux_lem_9013 {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : AuxNs302 2 L y v) :
    AuxNs302 2 (L + 1) y v⁻¹ := by
  refine aux_iff_lem_499.1 (aux_sym_10705 ?_ (AuxNs32.AuxNs2829.aux_lem_26811 y (size L) v (aux_iff_lem_499.2 h)))
  rw [AuxNs2816.aux_eq_lem_10884]
  exact Nat.mul_le_mul_right _ (aux_le_lem_3984 L)

theorem of_mvpoly_card_lem_19 (hS : cardAevalDef) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (h_step_4123 : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, AuxNs302 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : aux_sym_270 2 (size L) A) (hB : aux_sym_270 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    AuxNs302 2 (L + 2 * aux_sym_4185 a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs h_step_4123 le_rfl hι hw
  have hu := law.1 A hA
  have aux_sym_6589 := aux_lem_9013 (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, AuxNs302 2 (L + aux_sym_4185 a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact AuxNs2816.aux_lem_20031 (by norm_num) (by omega) hu
    · exact aux_sym_6589
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have aux_sym_11000 := hS a 2 (L + aux_sym_4185 a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have aux_sym_4595 : aux_sym_270 2 (size (L + aux_sym_4185 a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact aux_le_lem_3984 _
    · refine (le_of_mvpoly_lem_131 _ _).trans ?_
      rw [mvpoly_eq_lem_168, mvpoly_eq_lem_168]
      exact Nat.one_le_two_pow
  have h := aux_sym_11000.1 _ aux_sym_4595
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact AuxNs2816.aux_lem_20031 (by norm_num) (by omega) h

end AuxNs1829

open AuxNs1829 in
theorem aux_lem_19195 : AuxNs5494.AuxNs1829 := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨h_step_43083, hg, h_step_14704⟩ := aux_lem_8729 g
    have h_step_54951 : g ≤ size (h_step_43083 + (a + 3)) := hg.trans (aux_sym_7553 (by omega))
    have h := of_mvpoly_card_lem_19 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_step_43083 + (a + 3))
      (aux_le_lem_1316 hι) (fun l => aux_lem_15177 h_step_54951 (hw l)) (aux_lem_2953 h_step_54951 hA)
      (aux_lem_2953 h_step_54951 hB) hB0 hx
    rw [aux_eq_lem_9656, show h_step_43083 + (a + 3) + 2 * (1000 * (a + 4)) + 1 = h_step_43083 + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact aux_lem_13267 h_step_14704 (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨h_step_43083, hg, h_step_14704⟩ := aux_lem_8729 g
    have h_step_54951 : g ≤ size (h_step_43083 + (a + 3)) := hg.trans (aux_sym_7553 (by omega))
    have hc := AuxNs5993.aux_lem_451 hz hy
    have law := hS (a + 3) 2 (h_step_43083 + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (aux_le_lem_1316 (by nlinarith)) (fun l => aux_lem_15177 h_step_54951 (hyg l))
    have h := law.2 x (aux_lem_15177 h_step_54951 hx) hy halg
    rw [aux_eq_lem_9656, show h_step_43083 + (a + 3) + 1000 * (a + 4) = h_step_43083 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact aux_lem_13267 h_step_14704 (by omega) h
  ·
    intro g M hM
    obtain ⟨h_step_43083, hg, h_step_14704⟩ := aux_lem_8729 g
    have h_step_54951 : g ≤ size (h_step_43083 + (a + 3)) := hg.trans (aux_sym_7553 (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := mvpoly_det_le_of_matrix_lem_8 P fun i j => by simp only [P, Matrix.of_apply, mvpoly_eq_lem_168, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (h_step_43083 + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (aux_le_lem_131 n) (aux_le_lem_131 n)
        _ = size (n + 1) := (AuxNs2816.aux_eq_lem_10884 n).symm
        _ ≤ size (h_step_43083 + (a + 3)) := aux_sym_7553 (by omega)
    have aux_sym_4595 : aux_sym_270 2 (size (h_step_43083 + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((aux_le_lem_131 n).trans (aux_sym_7553 (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (h_step_43083 + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact aux_le_lem_1316 ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (h_step_43083 + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => aux_lem_15177 h_step_54951 (hM p.1 p.2))
    have h := law.1 _ aux_sym_4595
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, aux_eq_lem_9656, show h_step_43083 + (a + 3) + 1000 * (a + 4) = h_step_43083 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact aux_lem_13267 h_step_14704 (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨h_step_43083, hg, h_step_14704⟩ := aux_lem_8729 g
    have h_step_54951 : g ≤ size (h_step_43083 + (a + 3)) := hg.trans (aux_sym_7553 (by omega))
    obtain ⟨Q, hQ, h_step_17208, h_step_8187⟩ := AuxNs2816.aux_sym_1058 hz.1 (le_refl 2) (aux_lem_15177 h_step_54951 hx)
    set S := size (h_step_43083 + (a + 3) + 1) with h_step_38171
    have hS2 : 2 ≤ S := aux_le_lem_3984 _
    have hnS : n ≤ S := (by omega : n ≤ h_step_43083 + (a + 3) + 1).trans (aux_le_lem_131 _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ mvpolyCoeffSumDef_18 (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using AuxNs2816.mvpoly_lem_287 o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have h_step_33724 : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := AuxNs2816.aeval_eq_of_derivation_lem_3 D (fun o : Option (Fin n) => o.elim x z) Q
    rw [h_step_17208, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [h_step_33724, huB]
      linear_combination -hchain
    have hw : ∀ j, AuxNs302 2 (h_step_43083 + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact aux_lem_15177 (h_step_54951.trans (aux_sym_7553 (by omega))) hx
      · exact aux_lem_5654 z i
      · exact aux_lem_15177 (h_step_54951.trans (aux_sym_7553 (by omega))) (hDz i)
    have hBs : aux_sym_270 2 (size (h_step_43083 + (a + 3) + 1 + 1)) B := by
      refine AuxNs2816.of_mvpoly_lem_327 ⟨(hR none).1.trans (aux_sym_7553 (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using AuxNs2816.aux_le_lem_7569 (L := h_step_43083 + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : aux_sym_270 2 (size (h_step_43083 + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, AuxNs2816.aux_eq_lem_10884 (h_step_43083 + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [eq_of_mvpoly_lem_133]
        refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
        calc ∑ i, mvpolyCoeffSumDef_18 (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (le_of_mvpoly_lem_131 _ _).trans (by
                rw [mvpoly_eq_lem_168, mul_one, eq_of_mvpoly_lem_23 Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (h_step_43083 + (a + 3) + 1 + 1) := AuxNs2816.aux_le_lem_7569 (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact aux_le_lem_1316 (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact h_step_8187
    have h := of_mvpoly_card_lem_19 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_step_43083 + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [aux_eq_lem_9656, show h_step_43083 + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = h_step_43083 + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact aux_lem_13267 h_step_14704 (by omega) h

end aux_sym_5167.AuxNs5494
