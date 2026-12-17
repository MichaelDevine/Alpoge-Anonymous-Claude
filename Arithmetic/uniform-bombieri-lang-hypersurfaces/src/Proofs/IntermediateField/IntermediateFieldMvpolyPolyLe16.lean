module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero9
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial aux_sym_5167.V.AuxNs6735
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18 aux_lem_28497 sum_le_of_mvpoly_finset_lem_16 prod_le_of_mvpoly_finset_lem_3 le_of_mvpoly_lem_131
  aux_lem_10125 mvpoly_sum_le_lem_13)
open Fintype (card)

private theorem aux_le_lem_9836 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_le_lem_4494 (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem aux_le_lem_7658 {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem aux_le_lem_3737 {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem aux_le_lem_10422 {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem aux_lem_16527 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b => by
    have := aux_le_lem_9836 h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le aux_sym_8526 hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 a P)
    (hab : a ≤ b) : aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 a q) (hab : a ≤ b) : AuxNs4315 b q :=
  ⟨h.1.trans hab, fun k => aux_sym_6714 (h.2 k) hab⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : aux_sym_9536 a y x) (hab : a ≤ b) : aux_sym_9536 b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, aux_sym_6714 hH hab, hx⟩

private theorem AuxNs302.mono {g g' : ℕ} {X : AuxStruct16} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : AuxNs302 g X y c w)
    (hg : g ≤ g') : AuxNs302 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_sym_10705 (h.size.1 j) hg,
    fun l => aux_sym_10705 (h.size.2.1 l) hg, fun i => aux_sym_10705 (h.size.2.2 i) hg⟩

private theorem mvpoly_lem_83 {σ : Type} (b : ℕ) : aux_sym_388 b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem mvpoly_lem_66 {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    aux_sym_388 b (C m : MvPolynomial σ ℤ) := by
  change aux_sym_270 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, aux_lem_10125]
  exact h

private theorem aux_sym_413 {σ : Type} (b : ℕ) : aux_sym_388 b (1 : MvPolynomial σ ℤ) := by
  have h := mvpoly_lem_66 (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem prod_of_mvpoly_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, aux_sym_388 b (f i)) : aux_sym_388 (s.card * b) (∏ i ∈ s, f i) := by
  change aux_sym_270 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, mvpolyCoeffSumDef_18 (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem poly_of_mvpoly_lem_7 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : AuxNs4315 a p) (hr : aux_sym_388 b r) :
    AuxNs4315 (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (aux_lem_28497 σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem poly_lem_107 {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : aux_sym_388 b r) :
    AuxNs4315 b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, mvpoly_lem_83 b]⟩

private theorem poly_of_mvpoly_lem {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 b q) : AuxNs4315 (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact mvpoly_lem_83 _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (aux_lem_28497 σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (mvpoly_lem_66 ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem aux_sym_9346 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = aux_sym_636 c x := by
    ext i <;> simp [aux_sym_636, v]
  rw [hc] at h
  simpa [mvpolyPolyEvalDef_14, v] using h.symm

private theorem mvpoly_option_of_poly_lem_2 {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 b a) :
    aux_sym_388 (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, aux_sym_270 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, aux_lem_10125]; norm_num⟩
  have h_step_12338 : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        mvpolyCoeffSumDef_18 ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : aux_sym_270 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (aux_lem_28497 σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (le_of_mvpoly_lem_131 _ _).trans ?_⟩
    · have hm := mvpoly_sum_le_lem_13 (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [aux_lem_10125]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change aux_sym_270 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (h_step_12338 k hk).1),
    (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, mvpolyCoeffSumDef_18 ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (h_step_12338 k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, aux_sym_9536 b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : aux_sym_388 b P) : aux_sym_9536 (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, aux_sym_413 b, by simp, by simp⟩

theorem aux_lem_10259 : AuxNs1354 := by
  intro free cover identities tree G G' hlift aux_sym_8186 deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB h_step_56110 hξ
  classical
  obtain ⟨h_step_22263, h_step_50180, -⟩ := aux_sym_8186
  obtain ⟨L, h_step_14704, h_step_3799, h_step_50627, aux_sym_6765⟩ := aux_lem_16527 hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [h_step_3799]
    exact aux_le_lem_9836 hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have h_step_54951 : ∀ k, g ≤ L k := fun k => h_step_14704 ▸ h_step_50627 (Nat.zero_le k)
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, aux_sym_9536 (G (L k)) y x → aux_sym_9536 (L (k + 1)) y x := fun h => by
    rwa [h_step_3799]
  have mono : ∀ {i j x}, aux_sym_9536 (L i) y x → i ≤ j → aux_sym_9536 (L j) y x := fun h hij =>
    aux_sym_10705 h (h_step_50627 hij)
  have base : ∀ {k x}, aux_sym_9536 g y x → aux_sym_9536 (L k) y x := fun h => aux_sym_10705 h (h_step_54951 _)
  have aux_sym_1264 : ∀ {k a b}, aux_sym_9536 (L k) y a → aux_sym_9536 (L k) y b →
      aux_sym_9536 (L (k + 1)) y (a + b) := fun ha hb => up (h_step_22263 E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, aux_sym_9536 (L k) y a → aux_sym_9536 (L k) y b →
      aux_sym_9536 (L (k + 1)) y (a * b) := fun ha hb => up (h_step_22263 E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, aux_sym_9536 (L k) y a → aux_sym_9536 (L (k + 1)) y a⁻¹ :=
    fun ha => up (h_step_22263 E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_9536 (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (h_step_22263 E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [h_step_3799, h_step_14704]
  have aux_sym_6647 : ∀ {k}, 1 ≤ k → aux_sym_9536 (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have aux_sym_3753 : ∀ {k}, 1 ≤ k → aux_sym_9536 (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, aux_sym_9536 (L k) y (v l)) → aux_sym_388 (L k) P → aux_sym_9536 (L (k + 1)) y (aeval v P) :=
    fun aux_sym_6589 hP => up (aeval_of_mvpoly_lem_77 h_step_50180 E aux_sym_6589 hP)
  have aux_sym_10764 : ∀ k, G (L k) = L (k + 1) := fun k => (h_step_3799 k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, aux_sym_5102, hT, hη, hrk, aux_sym_5024, h_step_30771⟩ :=
    tree X hs B ξ hξ
  have h_step_22329 : ∀ β i, aux_sym_9536 g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, h_step_56110 β' i']
  obtain ⟨ϑ, W, aux_sym_4395, h_step_39649, h_step_52881, hW, hW', aux_sym_2099, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← h_step_14704, aux_sym_10764, zero_add] at aux_sym_4395 h_step_39649
  have hD : ∀ a β i, aux_sym_9536 (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, aux_sym_9536 (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact aux_sym_6647 le_rfl
    have aux_sym_9572 : ∀ i, aux_sym_9536 (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [aux_sym_3753 le_rfl, aux_sym_6647 le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (h_step_54951 1)) hc0 aux_sym_9572 _ (base (h_step_22329 β i)))
  have aux_sym_5417 : ∀ β, aux_sym_9536 (L 5) y (aux_sym_7846 X.D (η β)) := fun β =>
    up ((h_step_50180 E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (h_step_54951 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (h_step_22329 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), aux_sym_388 (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ aux_sym_9536 (L 3) y n ∧ aux_sym_9536 (L 3) y m ∧ (β ≠ root →
        aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        aux_sym_7846 X.D (η (par β)) * η (par β) (pos β) * n =
          -(aux_sym_7846 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, mvpoly_lem_83 _, one_ne_zero, one_ne_zero, aux_sym_3753 (by norm_num),
        aux_sym_3753 (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨h_step_22329 β i, h_step_22329 (par β) i⟩) (hη β).1 (hη (par β)).1 (aux_sym_5024 β h).2
      rw [← h_step_14704, aux_sym_10764, zero_add] at hPb
      have h_step_21392 : ∀ l, aux_sym_9536 (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (h_step_22329 _ _), base (h_step_22329 _ _)]
      have hd : ∀ i, aux_sym_388 (L 2) (pderiv i P) := fun i => by
        refine aux_sym_6714 ((aux_lem_28497 _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (aux_le_lem_4494 _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [aeval_eq_of_mvpoly_lem_60] <;> exact heval h_step_21392 (hd _)
  choose P du h_step_3897 hPb h_step_27959 h_step_31662 h_step_42573 h_step_47164 hP using hex
  have h_step_6062 : aux_sym_9536 (L 3) y (mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W)) := by
    rw [aux_sym_9346]
    refine heval (fun o => ?_) (aux_sym_6714 (mvpoly_option_of_poly_lem_2 (poly_of_mvpoly_lem h_step_39649))
      (by rw [← mul_assoc]; exact (aux_le_lem_4494 _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono aux_sym_4395 (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, h_step_29319, ha₀, ha₀', hsub, h_step_31350, h_step_29468⟩ : ∃ a₀ h_step_29319 : X.K, a₀ ≠ 0 ∧ h_step_29319 ≠ 0 ∧
      a₀ - h_step_29319 = ϑ ∧ aux_sym_9536 (L 2) y a₀ ∧ aux_sym_9536 (L 2) y h_step_29319 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], aux_sym_3753 (by norm_num),
        aux_sym_3753 (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, aux_sym_1264 aux_sym_4395 aux_sym_4395, mono aux_sym_4395 (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => aux_sym_7846 X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image h_step_3897 ∪ {mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W), a₀, h_step_29319}
  have h_step_35869 : ∀ x ∈ E₀, x ≠ 0 ∧ aux_sym_9536 (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (h_step_22329 _ _)⟩, ⟨(hη β).1, aux_sym_5417 β⟩,
      ⟨h_step_27959 β, mono (h_step_42573 β) (by norm_num)⟩, ⟨h_step_31662 β, mono (h_step_47164 β) (by norm_num)⟩,
      ⟨hW', mono h_step_6062 (by norm_num)⟩, ⟨ha₀, mono h_step_31350 (by norm_num)⟩,
      ⟨ha₀', mono h_step_29468 (by norm_num)⟩]
  have h_step_52597 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [h_step_14704] at h0
    exact hcard.trans ((aux_le_lem_3737 hsg hB).trans h0)
  have h_step_21467 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (h_step_54951 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (aux_le_lem_7658 h_step_52597 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ aux_sym_9536 (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_step_35869 x h).1, mono (h_step_35869 x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_step_35869 z hz).1, hinv (h_step_35869 z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have h_step_22174 : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (aux_le_lem_4494 (L 2)).trans (hsq 2)
      omega)
  have h_step_22952 : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, aux_sym_388 (L 7) q ∧ AuxNs4315 (L 7) a ∧ aux_sym_636 c X.T q ≠ 0 ∧
      aux_sym_636 c X.T q * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ a := fun f => by
    rw [← aux_sym_10764]
    exact hgen (L 6) (h_step_54951 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb h_step_6718 hq hnum using hrep
  have h_step_32217 : F₀.card ≤ L 7 := h_step_22174.trans (h_step_50627 (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have h_step_29124 : aux_sym_388 (L 8) dl := by
    refine aux_sym_6714 (prod_of_mvpoly_lem_2 _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (aux_le_lem_10422 h_step_32217).trans (hsq 7)
    omega
  have h_step_27451 : aux_sym_636 c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have h_step_41146 : ∀ p r, mvpolyPolyEvalDef_14 c X.T ϑ (p * Polynomial.C r) =
      mvpolyPolyEvalDef_14 c X.T ϑ p * aux_sym_636 c X.T r := fun p r => by
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have h_step_3626 : ∀ f : F₀, ∃ p, AuxNs4315 (L 8) p ∧
      aux_sym_636 c X.T dl * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), of_mvpoly_poly_lem_7
      (poly_of_mvpoly_lem_7 (h_step_6718 f) (prod_of_mvpoly_lem_2 _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact h_step_32217)
      exact (aux_le_lem_10422 this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_step_41146, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {aux_sym_636 c X.T dl, (aux_sym_636 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = aux_sym_636 c X.T dl ∨ x = (aux_sym_636 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have h_step_22914 : aux_sym_9536 (L 9) y (aux_sym_636 c X.T dl) := by
    rw [aeval_eq_of_mvpoly_lem_60]
    refine heval (fun l => ?_) h_step_29124
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, h_step_32963, h_step_14022, h_step_5725, hF0, h_step_29100, h_step_9216⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (aux_sym_636 c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = aux_sym_636 c X.T dl ∨ x = (aux_sym_636 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {aux_sym_636 c X.T dl, (aux_sym_636 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, h_step_27451, inv_ne_zero h_step_27451]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, aux_sym_9536 (L 10) y x := fun x hx => by
    rcases h_step_5725 x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono h_step_22914 (by norm_num), hinv h_step_22914]
  have h_step_16731 : ∀ f : F, ∃ p, AuxNs4315 (L 9) p ∧ aux_sym_636 c X.T dl * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ p := by
    intro f
    rcases h_step_5725 f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := h_step_3626 ⟨f.1, h⟩
      exact ⟨p, of_mvpoly_poly_lem_7 hpb (h_step_50627 (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), poly_lem_107 (aux_sym_6714
        ((aux_lem_28497 _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 h_step_29124 h_step_29124) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (aux_le_lem_4494 (L 8)).trans (hsq 8)
        omega
      · rw [h, mvpolyPolyEvalDef_14, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, poly_lem_107 (aux_sym_413 _), ?_⟩
      rw [h, mul_inv_cancel₀ h_step_27451, mvpolyPolyEvalDef_14, Polynomial.eval₂_C, map_one]
  choose el h_step_26954 h_step_16731 using h_step_16731
  have h_step_2721 : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, aux_sym_7846 X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, h_step_3897 β = x) → x ∈ F₀ := by
    intro x hx
    refine h_step_22952 _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have h_step_30058 : ∀ β i, η β i ∈ F₀ := fun β i => h_step_2721 _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have h_step_45520 : ∀ β, (aux_sym_7846 X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (h_step_2721 _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have h_step_12453 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_2721 _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have h_step_21513 : ∀ β, (h_step_3897 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_2721 _ (Or.inr ⟨β, rfl⟩))).2.2
  have h_step_2507 : (mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_step_22952 _ (by simp [E₀]))).2.2
  have h_step_40296 : a₀ ∈ F₀ := h_step_22952 _ (by simp [E₀])
  have h_step_14041 : h_step_29319 ∈ F₀ := h_step_22952 _ (by simp [E₀])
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
  let e : {x // x ∈ F} := ⟨_, h_step_32963 _ h_step_2507⟩
  have aux_sym_8526 : AuxNs145 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun aux_sym_5102 i, ?_, ?_⟩
    · change (aux_sym_7846 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [aux_sym_5102]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, aux_eq_lem_555 (hη β).1 (hη (par β)).1 (h_step_27959 β) (h_step_31662 β) h3⟩
      · change (du β)⁻¹ * aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_step_27959 β)
      · change (h_step_3897 β)⁻¹ * aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_step_31662 β)
  have h_step_15435 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), AuxNs1139 (aux_decl_31 c) c' → IsUnit (aux_sym_636 c' T' 𝓜.dl) →
      mvpolyPolyEvalDef_14 c' T' Θ 𝓜.W = 0 → (∀ f, aux_sym_636 c' T' 𝓜.dl * v' f = mvpolyPolyEvalDef_14 c' T' Θ (𝓜.el f)) →
      AuxNs1139 (aux_decl_31 (optionDef_25 c X.T ϑ Subtype.val)) (optionDef_25 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' h_step_52881 aux_sym_2099 hW h_step_16731
      (free X.K X.κ γ (Fin X.s) c X.T h_step_15435 X.basis.1 S c' T' hc') hunit hΘ hv'
  let aux_sym_6198 : {x // x ∈ F} := ⟨a₀, h_step_32963 _ h_step_40296⟩
  let sa' : {x // x ∈ F} := ⟨h_step_29319, h_step_32963 _ h_step_14041⟩
  let aux_sym_6682 : {x // x ∈ F} := ⟨(aux_sym_636 c X.T dl)⁻¹, h_step_14022⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (h_step_50627 hk).trans aux_sym_6765
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, aux_sym_6714 h_step_29124 (hG' (by norm_num)), of_mvpoly_poly_lem_7 h_step_39649 (hG' (by norm_num)),
      fun f => of_mvpoly_poly_lem_7 (h_step_26954 f) (hG' (by norm_num)),
      fun β => aux_sym_6714 (hPb β) (hG' (by norm_num))⟩,
    aux_sym_10705 aux_sym_4395 (hG' (by norm_num)), fun f => aux_sym_10705 (hFs f.1 f.2) aux_sym_6765,
    ?_, ?_, h_step_27451, hW, h_step_16731, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := h_step_50627 (by norm_num)
    have h1 : L 1 ≤ L 9 := h_step_50627 (by norm_num)
    have hg : g ≤ L 9 := h_step_54951 9
    have : 6 * L 9 ≤ L 10 := (aux_le_lem_4494 (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') aux_sym_8526
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨aux_sym_6198, sa', aux_sym_6682, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_step_32556 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_step_32556 (MvPolynomial.X (Sum.inr (some aux_sym_6198)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [aux_decl_31, RingHom.mem_ker, map_sub, aeval_X, optionDef_25, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_step_32556 (MvPolynomial.X (Sum.inr (some aux_sym_6682)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [aux_decl_31, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        optionDef_25, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← aeval_eq_of_mvpoly_lem_60]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_27451))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, optionDef_25, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← aeval_eq_of_mvpoly_lem_60] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_step_32556 aux_sym_8526).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_step_30771 β
    exact ⟨β', π, h⟩

end aux_sym_5167.V.aux_sym_7037.Field
