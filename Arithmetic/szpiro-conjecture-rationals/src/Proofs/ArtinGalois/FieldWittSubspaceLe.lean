module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.ArtinGalois.ArtinGaloisNs3096ArtinGaloisNe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48 polynomial_rings_lt_lem_240 sum_le_of_mvpoly_poly_lem_54 prod_le_of_mvpoly_poly_lem_6 mvpoly_poly_le_lem_272
  mvpoly_poly_supp_eq_zero_lem_6 tot_deg_le_lem_126)
open Fintype (card)

private theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem abs_le_lem_1014 (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem artin_galois_le_lem_2720 {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem artin_galois_le_lem_1302 {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem mono_exists_lem_16 {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem tensor_liouville_exists_lem_56 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => by
    have := witt_subspace_le_lem_1242 h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le coreArithmeticDef_2274 hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P)
    (hab : a ≤ b) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : PolynomialRingsNs1488 a q) (hab : a ≤ b) : PolynomialRingsNs1488 b q :=
  ⟨h.1.trans hab, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hab⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : AlgOfSize a y x) (hab : a ≤ b) : AlgOfSize b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hH hab, hx⟩

private theorem Sized2.mono {g g' : ℕ} {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : Sized2 g X y c w)
    (hg : g ≤ g') : Sized2 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩

private theorem mvpoly_poly_le_lem_90 {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem mvpoly_poly_tot_deg_le_lem_60 {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    Bounded2 b (C m : MvPolynomial σ ℤ) := by
  change ConvexMeasurePermNs 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
  exact h

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  have h := mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem prod_mem_of_mvpoly_poly_lem_12 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, Bounded2 b (f i)) : Bounded2 (s.card * b) (∏ i ∈ s, f i) := by
  change ConvexMeasurePermNs 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, mvpolyPolySuppDef_48 (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem poly_prop_of_mvpoly_lem_10 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : PolynomialRingsNs1488 a p) (hr : Bounded2 b r) :
    PolynomialRingsNs1488 (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (polynomial_rings_lt_lem_240 σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem mvpoly_poly_coeff_le_lem_94 {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : Bounded2 b r) :
    PolynomialRingsNs1488 b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, mvpoly_poly_le_lem_90 b]⟩

private theorem poly_deriv_prop_of_mvpoly_lem {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : PolynomialRingsNs1488 b q) : PolynomialRingsNs1488 (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact mvpoly_poly_le_lem_90 _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (polynomial_rings_lt_lem_240 σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (mvpoly_poly_tot_deg_le_lem_60 ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem matrix_linear_eq_of_mvpoly_poly_lem_506 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = abelianHeightsDef_36 c x := by
    ext i <;> simp [abelianHeightsDef_36, v]
  rw [hc] at h
  simpa [mvpolyPolyDef_1352, v] using h.symm

private theorem mvpoly_poly_prop_lem_20 {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : PolynomialRingsNs1488 b a) :
    Bounded2 (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, ConvexMeasurePermNs 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, mvpoly_poly_supp_eq_zero_lem_6]; norm_num⟩
  have h_abs_hyp_36 : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        mvpolyPolySuppDef_48 ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : ConvexMeasurePermNs 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (polynomial_rings_lt_lem_240 σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (mvpoly_poly_le_lem_272 _ _).trans ?_⟩
    · have hm := tot_deg_le_lem_126 (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [mvpoly_poly_supp_eq_zero_lem_6]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change ConvexMeasurePermNs 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (h_abs_hyp_36 k hk).1),
    (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, mvpolyPolySuppDef_48 ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (h_abs_hyp_36 k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, AlgOfSize b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : Bounded2 b P) : AlgOfSize (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, mvpoly_poly_eq_lem_34 b, by simp, by simp⟩

theorem deriv_eq_lem_318 : ArtinGaloisNs532 := by
  intro free cover identities tree G G' hlift witt_subspace_eq_of_mvpoly_poly_lem_350 deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB h_step_hyp_63358 hξ
  classical
  obtain ⟨h_step_hyp_25158, h_step_hyp_56674, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨L, h_le_hyp_4022, h_le_hyp_1048, h_step_hyp_57192, val_fld_4048⟩ := tensor_liouville_exists_lem_56 hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [h_le_hyp_1048]
    exact witt_subspace_le_lem_1242 hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have h_ideal_mem_hyp_64 : ∀ k, g ≤ L k := fun k => h_le_hyp_4022 ▸ h_step_hyp_57192 (Nat.zero_le k)
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, AlgOfSize (G (L k)) y x → AlgOfSize (L (k + 1)) y x := fun h => by
    rwa [h_le_hyp_1048]
  have mono : ∀ {i j x}, AlgOfSize (L i) y x → i ≤ j → AlgOfSize (L j) y x := fun h hij =>
    artin_galois_prop_lem_3028 h (h_step_hyp_57192 hij)
  have base : ∀ {k x}, AlgOfSize g y x → AlgOfSize (L k) y x := fun h => artin_galois_prop_lem_3028 h (h_ideal_mem_hyp_64 _)
  have matrix_linear_le_lem_250 : ∀ {k a b}, AlgOfSize (L k) y a → AlgOfSize (L k) y b →
      AlgOfSize (L (k + 1)) y (a + b) := fun ha hb => up (h_step_hyp_25158 E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, AlgOfSize (L k) y a → AlgOfSize (L k) y b →
      AlgOfSize (L (k + 1)) y (a * b) := fun ha hb => up (h_step_hyp_25158 E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, AlgOfSize (L k) y a → AlgOfSize (L (k + 1)) y a⁻¹ :=
    fun ha => up (h_step_hyp_25158 E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (h_step_hyp_25158 E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [h_le_hyp_1048, h_le_hyp_4022]
  have witt_subspace_eq_zero_lem_174 : ∀ {k}, 1 ≤ k → AlgOfSize (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have matrix_linear_le_lem_796 : ∀ {k}, 1 ≤ k → AlgOfSize (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, AlgOfSize (L k) y (v l)) → Bounded2 (L k) P → AlgOfSize (L (k + 1)) y (aeval v P) :=
    fun core_arithmetic_eq_lem_15176 hP => up (artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_56674 E core_arithmetic_eq_lem_15176 hP)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k, G (L k) = L (k + 1) := fun k => (h_le_hyp_1048 k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, witt_subspace_prop_of_mvpoly_poly_lem_138, hT, hη, hrk, core_arithmetic_exists_lem_630, h_step_hyp_34904⟩ :=
    tree X hs B ξ hξ
  have h_step_hyp_25232 : ∀ β i, AlgOfSize g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, h_step_hyp_63358 β' i']
  obtain ⟨ϑ, W, val_fld_2606, h_step_hyp_44912, h_step_hyp_59764, hW, hW', artin_galois_exists_of_submodule_matrix_lem, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← h_le_hyp_4022, mvpoly_poly_ideal_exists_lem_42, zero_add] at val_fld_2606 h_step_hyp_44912
  have hD : ∀ a β i, AlgOfSize (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, AlgOfSize (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact witt_subspace_eq_zero_lem_174 le_rfl
    have val_fld_5822 : ∀ i, AlgOfSize (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [matrix_linear_le_lem_796 le_rfl, witt_subspace_eq_zero_lem_174 le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (h_ideal_mem_hyp_64 1)) hc0 val_fld_5822 _ (base (h_step_hyp_25232 β i)))
  have diff_on_diff_exists_lem_8 : ∀ β, AlgOfSize (L 5) y (abelianHeightsDef_608 X.D (η β)) := fun β =>
    up ((h_step_hyp_56674 E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (h_ideal_mem_hyp_64 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (h_step_hyp_25232 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded2 (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ AlgOfSize (L 3) y n ∧ AlgOfSize (L 3) y m ∧ (β ≠ root →
        abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        abelianHeightsDef_608 X.D (η (par β)) * η (par β) (pos β) * n =
          -(abelianHeightsDef_608 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, mvpoly_poly_le_lem_90 _, one_ne_zero, one_ne_zero, matrix_linear_le_lem_796 (by norm_num),
        matrix_linear_le_lem_796 (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨h_step_hyp_25232 β i, h_step_hyp_25232 (par β) i⟩) (hη β).1 (hη (par β)).1 (core_arithmetic_exists_lem_630 β h).2
      rw [← h_le_hyp_4022, mvpoly_poly_ideal_exists_lem_42, zero_add] at hPb
      have h_step_hyp_24144 : ∀ l, AlgOfSize (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (h_step_hyp_25232 _ _), base (h_step_hyp_25232 _ _)]
      have hd : ∀ i, Bounded2 (L 2) (pderiv i P) := fun i => by
        refine witt_subspace_prop_of_mvpoly_poly_lem_190 ((polynomial_rings_lt_lem_240 _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (abs_le_lem_1014 _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_400] <;> exact heval h_step_hyp_24144 (hd _)
  choose P du h_step_hyp_4438 hPb h_step_hyp_31706 h_step_hyp_35884 h_step_hyp_48124 h_step_hyp_53268 hP using hex
  have h_subset_hyp_32 : AlgOfSize (L 3) y (mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W)) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_506]
    refine heval (fun o => ?_) (witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_prop_lem_20 (poly_deriv_prop_of_mvpoly_lem h_step_hyp_44912))
      (by rw [← mul_assoc]; exact (abs_le_lem_1014 _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono val_fld_2606 (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, h_ne_zero_hyp_1068, ha₀, ha₀', hsub, h_step_hyp_35556, h_step_hyp_33470⟩ : ∃ a₀ h_ne_zero_hyp_1068 : X.K, a₀ ≠ 0 ∧ h_ne_zero_hyp_1068 ≠ 0 ∧
      a₀ - h_ne_zero_hyp_1068 = ϑ ∧ AlgOfSize (L 2) y a₀ ∧ AlgOfSize (L 2) y h_ne_zero_hyp_1068 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], matrix_linear_le_lem_796 (by norm_num),
        matrix_linear_le_lem_796 (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, matrix_linear_le_lem_250 val_fld_2606 val_fld_2606, mono val_fld_2606 (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => abelianHeightsDef_608 X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image h_step_hyp_4438 ∪ {mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W), a₀, h_ne_zero_hyp_1068}
  have h_step_hyp_40588 : ∀ x ∈ E₀, x ≠ 0 ∧ AlgOfSize (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (h_step_hyp_25232 _ _)⟩, ⟨(hη β).1, diff_on_diff_exists_lem_8 β⟩,
      ⟨h_step_hyp_31706 β, mono (h_step_hyp_48124 β) (by norm_num)⟩, ⟨h_step_hyp_35884 β, mono (h_step_hyp_53268 β) (by norm_num)⟩,
      ⟨hW', mono h_subset_hyp_32 (by norm_num)⟩, ⟨ha₀, mono h_step_hyp_35556 (by norm_num)⟩,
      ⟨ha₀', mono h_step_hyp_33470 (by norm_num)⟩]
  have h_le_hyp_14536 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [h_le_hyp_4022] at h0
    exact hcard.trans ((artin_galois_le_lem_1302 hsg hB).trans h0)
  have h_card_le_hyp_162 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (h_ideal_mem_hyp_64 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (artin_galois_le_lem_2720 h_le_hyp_14536 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ AlgOfSize (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_step_hyp_40588 x h).1, mono (h_step_hyp_40588 x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_step_hyp_40588 z hz).1, hinv (h_step_hyp_40588 z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have h_card_le_hyp_170 : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (abs_le_lem_1014 (L 2)).trans (hsq 2)
      omega)
  have h_mem_hyp_1818 : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, Bounded2 (L 7) q ∧ PolynomialRingsNs1488 (L 7) a ∧ abelianHeightsDef_36 c X.T q ≠ 0 ∧
      abelianHeightsDef_36 c X.T q * f.1 = mvpolyPolyDef_1352 c X.T ϑ a := fun f => by
    rw [← mvpoly_poly_ideal_exists_lem_42]
    exact hgen (L 6) (h_ideal_mem_hyp_64 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb h_step_hyp_7644 hq hnum using hrep
  have h_card_le_hyp_264 : F₀.card ≤ L 7 := h_card_le_hyp_170.trans (h_step_hyp_57192 (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have h_step_hyp_33048 : Bounded2 (L 8) dl := by
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (mono_exists_lem_16 h_card_le_hyp_264).trans (hsq 7)
    omega
  have h_step_hyp_31108 : abelianHeightsDef_36 c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have h_step_hyp_46576 : ∀ p r, mvpolyPolyDef_1352 c X.T ϑ (p * Polynomial.C r) =
      mvpolyPolyDef_1352 c X.T ϑ p * abelianHeightsDef_36 c X.T r := fun p r => by
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have h_step_hyp_4116 : ∀ f : F₀, ∃ p, PolynomialRingsNs1488 (L 8) p ∧
      abelianHeightsDef_36 c X.T dl * f.1 = mvpolyPolyDef_1352 c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), witt_subspace_prop_of_mvpoly_poly_lem_18
      (poly_prop_of_mvpoly_lem_10 (h_step_hyp_7644 f) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact h_card_le_hyp_264)
      exact (mono_exists_lem_16 this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_step_hyp_46576, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {abelianHeightsDef_36 c X.T dl, (abelianHeightsDef_36 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = abelianHeightsDef_36 c X.T dl ∨ x = (abelianHeightsDef_36 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have h_step_hyp_25918 : AlgOfSize (L 9) y (abelianHeightsDef_36 c X.T dl) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_400]
    refine heval (fun l => ?_) h_step_hyp_33048
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, h_mem_hyp_2550, h_step_hyp_15900, h_mem_hyp_482, hF0, h_cont_hyp_136, h_card_le_hyp_56⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (abelianHeightsDef_36 c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = abelianHeightsDef_36 c X.T dl ∨ x = (abelianHeightsDef_36 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {abelianHeightsDef_36 c X.T dl, (abelianHeightsDef_36 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, h_step_hyp_31108, inv_ne_zero h_step_hyp_31108]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, AlgOfSize (L 10) y x := fun x hx => by
    rcases h_mem_hyp_482 x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono h_step_hyp_25918 (by norm_num), hinv h_step_hyp_25918]
  have h_le_hyp_4608 : ∀ f : F, ∃ p, PolynomialRingsNs1488 (L 9) p ∧ abelianHeightsDef_36 c X.T dl * f.1 = mvpolyPolyDef_1352 c X.T ϑ p := by
    intro f
    rcases h_mem_hyp_482 f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := h_step_hyp_4116 ⟨f.1, h⟩
      exact ⟨p, witt_subspace_prop_of_mvpoly_poly_lem_18 hpb (h_step_hyp_57192 (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), mvpoly_poly_coeff_le_lem_94 (witt_subspace_prop_of_mvpoly_poly_lem_190
        ((polynomial_rings_lt_lem_240 _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 h_step_hyp_33048 h_step_hyp_33048) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (abs_le_lem_1014 (L 8)).trans (hsq 8)
        omega
      · rw [h, mvpolyPolyDef_1352, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, mvpoly_poly_coeff_le_lem_94 (mvpoly_poly_eq_lem_34 _), ?_⟩
      rw [h, mul_inv_cancel₀ h_step_hyp_31108, mvpolyPolyDef_1352, Polynomial.eval₂_C, map_one]
  choose el h_step_hyp_30542 h_le_hyp_4608 using h_le_hyp_4608
  have h_step_hyp_3148 : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, abelianHeightsDef_608 X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, h_step_hyp_4438 β = x) → x ∈ F₀ := by
    intro x hx
    refine h_mem_hyp_1818 _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have h_mem_hyp_2312 : ∀ β i, η β i ∈ F₀ := fun β i => h_step_hyp_3148 _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have h_step_hyp_51392 : ∀ β, (abelianHeightsDef_608 X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (h_step_hyp_3148 _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have h_step_hyp_14126 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_hyp_3148 _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have h_step_hyp_24282 : ∀ β, (h_step_hyp_4438 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_step_hyp_3148 _ (Or.inr ⟨β, rfl⟩))).2.2
  have h_poly_deriv_mem_hyp : (mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_mem_hyp_1818 _ (by simp [E₀]))).2.2
  have h_mem_hyp_3114 : a₀ ∈ F₀ := h_mem_hyp_1818 _ (by simp [E₀])
  have h_mem_hyp_1122 : h_ne_zero_hyp_1068 ∈ F₀ := h_mem_hyp_1818 _ (by simp [E₀])
  let 𝓜 : ArtinGaloisNs80 γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_hyp_136 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_mem_hyp_2550 _ (h_mem_hyp_2312 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_mem_hyp_2550 _ (h_step_hyp_14126 β)⟩
      u' := fun β => ⟨(h_step_hyp_4438 β)⁻¹, h_mem_hyp_2550 _ (h_step_hyp_24282 β)⟩
      absDef_232 := fun β => ⟨(abelianHeightsDef_608 X.D (η β))⁻¹, h_mem_hyp_2550 _ (h_step_hyp_51392 β)⟩
      monic := ⟨h_step_hyp_59764, fun _ => Polynomial.monic_X⟩
      finrank_le_lem_280 := fun β => (hη β).2.2
      nat_deg_prop_of_poly_coeff_lem_2 := hrk
      step := fun β h => ⟨(core_arithmetic_exists_lem_630 β h).1, fun i hi => Subtype.ext ((core_arithmetic_exists_lem_630 β h).2 i hi)⟩ }
  let e : {x // x ∈ F} := ⟨_, h_mem_hyp_2550 _ h_poly_deriv_mem_hyp⟩
  have coreArithmeticDef_2274 : ArtinGaloisHelpersNs 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun witt_subspace_prop_of_mvpoly_poly_lem_138 i, ?_, ?_⟩
    · change (abelianHeightsDef_608 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, artin_galois_eq_lem_280 (hη β).1 (hη (par β)).1 (h_step_hyp_31706 β) (h_step_hyp_35884 β) h3⟩
      · change (du β)⁻¹ * abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_step_hyp_31706 β)
      · change (h_step_hyp_4438 β)⁻¹ * abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_step_hyp_35884 β)
  have h_mem_hyp_1262 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), MatrixLinearNs402 (primePrimeDef c) c' → IsUnit (abelianHeightsDef_36 c' T' 𝓜.dl) →
      mvpolyPolyDef_1352 c' T' Θ 𝓜.W = 0 → (∀ f, abelianHeightsDef_36 c' T' 𝓜.dl * v' f = mvpolyPolyDef_1352 c' T' Θ (𝓜.el f)) →
      MatrixLinearNs402 (primePrimeDef (mvpolyPolyDef_278 c X.T ϑ Subtype.val)) (mvpolyPolyDef_278 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' h_step_hyp_59764 artin_galois_exists_of_submodule_matrix_lem hW h_le_hyp_4608
      (free X.K X.κ γ (Fin X.s) c X.T h_mem_hyp_1262 X.basis.1 S c' T' hc') hunit hΘ hv'
  let polynomialRingsDef_692 : {x // x ∈ F} := ⟨a₀, h_mem_hyp_2550 _ h_mem_hyp_3114⟩
  let sa' : {x // x ∈ F} := ⟨h_ne_zero_hyp_1068, h_mem_hyp_2550 _ h_mem_hyp_1122⟩
  let artin_galois_le_lem_2234 : {x // x ∈ F} := ⟨(abelianHeightsDef_36 c X.T dl)⁻¹, h_step_hyp_15900⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (h_step_hyp_57192 hk).trans val_fld_4048
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_33048 (hG' (by norm_num)), witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_44912 (hG' (by norm_num)),
      fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (h_step_hyp_30542 f) (hG' (by norm_num)),
      fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 (hPb β) (hG' (by norm_num))⟩,
    artin_galois_prop_lem_3028 val_fld_2606 (hG' (by norm_num)), fun f => artin_galois_prop_lem_3028 (hFs f.1 f.2) val_fld_4048,
    ?_, ?_, h_step_hyp_31108, hW, h_le_hyp_4608, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := h_step_hyp_57192 (by norm_num)
    have h1 : L 1 ≤ L 9 := h_step_hyp_57192 (by norm_num)
    have hg : g ≤ L 9 := h_ideal_mem_hyp_64 9
    have : 6 * L 9 ≤ L 10 := (abs_le_lem_1014 (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') coreArithmeticDef_2274
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨polynomialRingsDef_692, sa', artin_galois_le_lem_2234, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_exists_hyp_278 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_exists_hyp_278 (MvPolynomial.X (Sum.inr (some polynomialRingsDef_692)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [primePrimeDef, RingHom.mem_ker, map_sub, aeval_X, mvpolyPolyDef_278, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_exists_hyp_278 (MvPolynomial.X (Sum.inr (some artin_galois_le_lem_2234)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [primePrimeDef, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        mvpolyPolyDef_278, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_hyp_31108))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, mvpolyPolyDef_278, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← polynomial_rings_eq_of_mvpoly_poly_lem_400] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_exists_hyp_278 coreArithmeticDef_2274).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_step_hyp_34904 β
    exact ⟨β', π, h⟩

end Arithmetic2.V.EffectiveForm.Field
