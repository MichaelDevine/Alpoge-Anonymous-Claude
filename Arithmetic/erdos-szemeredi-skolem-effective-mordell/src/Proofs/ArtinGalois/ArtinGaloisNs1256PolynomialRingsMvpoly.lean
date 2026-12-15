module
public import Proofs.PolynomialRings.ArtinGaloisNs1256CardLePred52
public import Proofs.ArtinGalois.ArtinGaloisNs1256MvpolyPolyDeg
public import Proofs.ArtinGalois.ArtinGaloisNs1256ArtinGaloisMem
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm

section ConvexMeasureNs2232
variable {σ : Type}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 h hP

theorem mvpoly_poly_eq_lem_2534 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m hm

theorem matrix_linear_prop_of_mvpoly_poly_lem_318 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem matrix_linear_prop_of_mvpoly_poly_lem_24 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem card_sum_mem_of_mvpoly_poly_lem_18 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem artin_galois_prop_of_mvpoly_poly_lem_438 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => polynomial_rings_prop_of_mvpoly_poly_lem_220 h (hq.2 k)⟩

end ConvexMeasureNs2232

theorem ArtinGaloisNs758.ConvexMeasureNs1988.mono' {E : ArtinGaloisNs758} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.ConvexMeasureNs1988 g w) (h : g ≤ g') : E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (hw.2.2 l)⟩

theorem mvpoly_poly_exists_of_card_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hInt : PolynomialRingsNs10.Integral G)
    (h_step_hyp_23118 : PolynomialRingsNs10.Quot G) (E : ArtinGaloisNs758) (s r : ℕ) (u : Fin r → E.K) (hu : E.ConvexMeasureNs1988 s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, AlgOfSize s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ PolynomialRingsNs1488 (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.ConvexMeasureNs1988 s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W h_step_hyp_59764 h_nat_deg_eq_hyp h_cont_hyp_88 hWr using hW
  have hs1 : s ≤ G s := (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    polynomial_rings_ne_zero_lem_498 (h_step_hyp_23118 E (G s) Empty Empty.elim _ (hc _ hs1)
      ((h_cont_hyp_88 t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose matrix_linear_prop_lem_860 artin_galois_exists_lem_488 h_step_hyp_63238 h_step_hyp_15948 hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ IsCardLePred52 r (G s)) with hS
  obtain ⟨N, val_fld_4070, h_abs_le_hyp_192, h_step_hyp_62912⟩ := card_exists_of_log_height_lem S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) matrix_linear_prop_lem_860 artin_galois_exists_lem_488 (G (G s))
    (fun t _ => h_step_hyp_63238 t) (fun t _ => h_step_hyp_15948 t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact h_step_hyp_62912 _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h_nat_deg_eq_hyp l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (supp_subset_of_mvpoly_poly_lem_18 (h_cont_hyp_88 l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => mvpoly_poly_nat_deg_eq_lem_12 u (W l) (h_step_hyp_59764 l) (x l) (hWr l) N (G s) B h_abs_le_hyp_192
    (h_nat_deg_eq_hyp l) (fun k => (h_cont_hyp_88 l k).1) (hz l)
  choose P h_step_hyp_1450 h_step_hyp_55212 hPb h_prod_le_hyp_18 using hP
  have core_arithmetic_eq_lem_7168 : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := CoreArithmeticNs3170.witt_subspace_le_lem_236 hG s; omega
  have h_le_hyp_7712 : G s + 1 ≤ G^[2] s := CoreArithmeticNs3170.log_le_lem_14 hG (i := 1) le_rfl core_arithmetic_eq_lem_7168
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := CoreArithmeticNs3170.artin_galois_le_of_nat_deg_lem hG h_le_hyp_7712 (hr.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 2 s))
    have matrix_linear_eq_lem_9940 : (G s + 1) * (IsCardLePred52 r (G s)).card ≤ G^[4] s :=
      CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (CoreArithmeticNs3170.up hG h_le_hyp_7712 (by norm_num)) ((mvpoly_poly_card_le_lem_64 r (G s)).trans e2)
    have matrix_linear_eq_lem_662 : Fintype.card κ * ((G s + 1) * (IsCardLePred52 r (G s)).card) ≤ G^[5] s :=
      CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (hκ.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 4 s)) matrix_linear_eq_lem_9940
    simpa [S, Finset.card_product] using matrix_linear_eq_lem_662
  have val_fld_2448 : B ≤ G^[6] s := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (i := 2) (by norm_num) le_rfl) hcard
  have val_fld_5110 : 2 ^ B ≤ G^[7] s := CoreArithmeticNs3170.core_arithmetic_le_lem_770 hG val_fld_2448
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := CoreArithmeticNs3170.log_le_lem_14 hG (hr.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 6 s)) val_fld_2448
    have e2 : r + B + 1 ≤ G^[8] s := CoreArithmeticNs3170.log_le_lem_14 hG e1 ((Nat.one_le_two_pow).trans val_fld_5110)
    have matrix_linear_eq_lem_9940 : G s + 1 ≤ G^[8] s := CoreArithmeticNs3170.up hG h_le_hyp_7712 (by norm_num)
    exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG e2 matrix_linear_eq_lem_9940
  refine ⟨N, P, val_fld_4070, (h_abs_le_hyp_192.trans val_fld_5110).trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl), fun l =>
    ⟨h_step_hyp_1450 l, artin_galois_prop_of_mvpoly_poly_lem_438 supp_coeff_le_of_mvpoly_poly_lem_80 (hPb l), h_prod_le_hyp_18 l⟩⟩

theorem convex_measure_eq_of_zmod_lem_86 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_60506 : PolynomialRingsNs10.Span G) (h_step_hyp_23118 : PolynomialRingsNs10.Quot G)
    (E : ArtinGaloisNs758) (s m : ℕ) (θ x : E.K) (hθ : E.ConvexMeasureNs1988 s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.ConvexMeasureNs1988 s E.y) (hx : AlgOfSize s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, AlgOfSize (G s) E.y (a j) ∧ Bounded2 (G (G s)) (p j) ∧ Bounded2 (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := h_step_hyp_60506 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, QuotOfSize (G (G s)) E.y (a j) := fun j =>
    h_step_hyp_23118 E (G s) E.τ E.y (a j) (ArtinGaloisNs758.ConvexMeasureNs1988.mono' hy (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' polynomial_rings_eq_lem_1442 hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, polynomial_rings_eq_lem_1442 j, hpq j⟩⟩

theorem artin_galois_eq_lem_2308 : ArtinGaloisNs198 := by
  intro G G' hL hS h_le_hyp_12420 hPL h_step_hyp_36616 E g ι _ w hw
  classical
  obtain ⟨⟨h_mem_hyp_2498, h_step_hyp_56674, h_step_hyp_33998, -, h_step_hyp_23118, h_step_hyp_60506, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : CoreArithmeticNs3170 G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have polynomial_rings_le_lem_384 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG h le_rfl
  have core_arithmetic_le_lem_1050 : ∀ k, g ≤ G^[k] g := fun k => CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := CoreArithmeticNs3170.witt_subspace_le_lem_236 hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.ConvexMeasureNs1988 s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, h_mem_hyp_2596, hind, h_step_hyp_63384⟩ := h_le_hyp_12420 E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with h_step_hyp_27284
  have hu : AlgebraicIndependent ℚ u := artin_galois_prop_lem_52 hind
  have hr : r ≤ G g := by simpa using h_mem_hyp_2596.2.1
  have h_le_hyp_9590 : ∀ k, 1 ≤ k → E.ConvexMeasureNs1988 (G^[k] g) u := fun k hk =>
    ArtinGaloisNs758.ConvexMeasureNs1988.mono' h_mem_hyp_2596 (by simpa using polynomial_rings_le_lem_384 (i := 1) hk)
  have hw' : ∀ k, E.ConvexMeasureNs1988 (G^[k] g) w := fun k => ArtinGaloisNs758.ConvexMeasureNs1988.mono' hw (core_arithmetic_le_lem_1050 k)
  obtain ⟨N, P, val_fld_4070, h_abs_le_hyp_192, hP⟩ := mvpoly_poly_exists_of_card_lem hG hInt h_step_hyp_23118 E (G g) r u h_mem_hyp_2596 w
    (hw.2.1.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g).le) (fun l => artin_galois_prop_lem_3028 (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g).le (hw.2.2 l)) h_step_hyp_63384
  have h_le_hyp_4618 : N ≤ G^[10] g := h_abs_le_hyp_192
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w h_mem_hyp_2596 (ArtinGaloisNs758.ConvexMeasureNs1988.mono' hw (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g).le)
    fun l => artin_galois_prop_lem_730 (h_step_hyp_63384 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with val_fld_2606
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with h_step_hyp_25090
  have hθ : θ = (N : E.K) * ϑ := by
    rw [h_step_hyp_25090, val_fld_2606, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with h_step_hyp_22200
  have h_step_hyp_20972 : aeval w prim = θ := by
    simp only [h_step_hyp_22200, h_step_hyp_25090, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h_step_hyp_10926 : Bounded2 (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG h_le_hyp_4618 ((hn l).trans (polynomial_rings_le_lem_384 (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ (mvpoly_poly_card_prop_lem_2 _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := CoreArithmeticNs3170.log_le_lem_14 hG le_rfl (pos 10)
    exact CoreArithmeticNs3170.log_le_lem_14 hG e1 ((hw.2.1.trans (core_arithmetic_le_lem_1050 12)))
  obtain ⟨M, h_step_hyp_27176, hM⟩ := mvpoly_poly_deg_eq_zero_lem hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have h_step_hyp_11902 : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have h_step_hyp_18980 : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (h_step_hyp_63384 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have h_le_hyp_4014 : ∀ j, j ≤ G^[23] g → AlgOfSize (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : Bounded2 (G^[24] g) (prim ^ j) :=
      polynomial_rings_prop_of_mvpoly_poly_lem_220 (CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG hj (polynomial_rings_le_lem_384 (i := 13) (j := 23) (by norm_num)))
        (matrix_linear_prop_of_mvpoly_poly_lem_24 h_step_hyp_10926 j)
    rw [← it]
    refine (h_step_hyp_56674 E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using mvpoly_poly_eq_lem_2534 (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_step_hyp_20972]
  have h_step_hyp_24312 : AlgOfSize (G^[14] g) E.y θ := by
    rw [← it]
    refine (h_step_hyp_56674 E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, h_step_hyp_10926, ?_, by simp, ?_⟩
    · simpa using mvpoly_poly_eq_lem_2534 (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_step_hyp_20972]
  obtain ⟨h_step_hyp_3448, h_eq_hyp_1222, h_step_hyp_60340, -, h_eq_hyp_274⟩ := mvpoly_poly_exists_of_card_lem hG hInt h_step_hyp_23118 E (G^[14] g) r u
    (h_le_hyp_9590 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => h_step_hyp_24312) fun _ => h_step_hyp_18980
  have hm : M.natDegree ≤ G^[23] g := by
    refine (nat_deg_le_of_mvpoly_poly_lem_10 u M θ hM (h_eq_hyp_1222 ()) (h_eq_hyp_274 ()).1 h_step_hyp_3448 h_step_hyp_60340.ne' (h_eq_hyp_274 ()).2.2).trans ?_
    have := (h_eq_hyp_274 ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have h_lin_indep_not_hyp : ∀ x : E.K, AlgOfSize (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      AlgOfSize (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine h_step_hyp_33998 E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (artin_galois_eq_lem_3494 hxi)
    · simpa using CoreArithmeticNs3170.log_le_lem_14 hG (hr.trans (polynomial_rings_le_lem_384 (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (h_le_hyp_9590 25 (by norm_num)).2.2 k
  let E' : ArtinGaloisNs758 := { K := E.K, τ := Fin r, y := u, indep := hu }
  have h_card_le_hyp_396 : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (polynomial_rings_le_lem_384 (i := 1) (j := 26) (by norm_num))
  have h_step_hyp_57100 : E'.ConvexMeasureNs1988 (G^[26] g) E'.y :=
    ⟨h_card_le_hyp_396, h_card_le_hyp_396, fun k => artin_galois_prop_lem_3028 (pos 25) (mvpoly_poly_ne_lem_8 u k)⟩
  have h_step_hyp_51264 : E'.ConvexMeasureNs1988 (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨h_step_hyp_57100.1, by simpa using hm.trans (polynomial_rings_le_lem_384 (i := 23) (j := 26) (by norm_num)), fun j =>
      h_lin_indep_not_hyp _ (h_le_hyp_4014 j (by have := j.2; omega)) (h_step_hyp_18980.pow _)⟩
  have h_step_hyp_38420 : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => submodule_nat_deg_mem_of_mvpoly_poly_lem u M h_step_hyp_27176 θ h_step_hyp_11902 N val_fld_4070.ne' ϑ hθ x hx
  have h_eq_hyp_642 : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, h_step_hyp_3008, h_step_hyp_3610⟩ := convex_measure_eq_of_zmod_lem_86 hG h_step_hyp_60506 h_step_hyp_23118 E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) h_step_hyp_51264 h_step_hyp_57100
    (h_lin_indep_not_hyp _ (h_le_hyp_4014 M.natDegree hm) (h_step_hyp_18980.pow _)) (h_step_hyp_38420 _ h_eq_hyp_642)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := artin_galois_eq_zero_of_mvpoly_poly_lem_30 u M h_step_hyp_27176 θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (h_step_hyp_3610 j).2.2.2.1)
      (fun j => by
        have h := (h_step_hyp_3610 j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← h_step_hyp_3008, coeff_nat_deg_prop_of_mvpoly_poly_lem u M h_step_hyp_27176 θ h_step_hyp_11902]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have h_ne_zero_hyp_806 : ∀ j : Fin M.natDegree, Bounded2 (G^[29] g) (M.coeff j) := fun j => by
    have h1 : AlgOfSize (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (h_mem_hyp_2498 E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (h_step_hyp_3610 j).1)
        (by rw [← it]; exact (h_step_hyp_3610 j).1)).2.2.1
    rw [← it]
    refine h_step_hyp_36616 E' (G^[28] g) (M.coeff j) (h_card_le_hyp_396.trans (polynomial_rings_le_lem_384 (by norm_num))) ?_
    simpa [E', ha] using h1
  have h_step_hyp_22396 : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, Bounded2 (G^[28] g) (p j) ∧ Bounded2 (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := convex_measure_eq_of_zmod_lem_86 hG h_step_hyp_60506 h_step_hyp_23118 E' (G^[26] g) M.natDegree θ (w l) h_step_hyp_51264
      h_step_hyp_57100 (h_lin_indep_not_hyp _ (artin_galois_prop_lem_3028 (core_arithmetic_le_lem_1050 25) (hw.2.2 l)) (h_step_hyp_63384 l)) (h_step_hyp_38420 _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' h_step_hyp_18950 hpq' using h_step_hyp_22396
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with h_step_hyp_42436
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with h_step_hyp_37770
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with h_step_hyp_57398
  have h_step_hyp_27764 : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [h_step_hyp_57398, h_step_hyp_27284, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun h_step_hyp_27764 p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have h_finrank_hyp_70 : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (hw.2.1.trans (core_arithmetic_le_lem_1050 23)) hm
  have hden : Bounded2 (G^[29] g) den :=
    polynomial_rings_prop_of_mvpoly_poly_lem_220 (CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (CoreArithmeticNs3170.up hG h_finrank_hyp_70 (by norm_num)) le_rfl)
      (card_sum_mem_of_mvpoly_poly_lem_18 Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have h_step_hyp_25186 : ∀ l j, Bounded2 (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (card_sum_mem_of_mvpoly_poly_lem_18 (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (((Finset.card_erase_le).trans (by simp)).trans
          (CoreArithmeticNs3170.up hG h_finrank_hyp_70 (by norm_num))) le_rfl
      exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (CoreArithmeticNs3170.log_le_lem_14 hG (polynomial_rings_le_lem_384 (by norm_num)) h2)
        (matrix_linear_prop_of_mvpoly_poly_lem_318 (hpq' l j).1 h1)
  have hnum : ∀ l, PolynomialRingsNs1488 (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (polynomial_rings_le_lem_384 (by norm_num)))
    · simp only [h_step_hyp_37770, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (card_sum_mem_of_mvpoly_poly_lem_18 (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact h_step_hyp_25186 l j
            · exact (combinatorics_graph_eq_lem_6106 (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact CoreArithmeticNs3170.log_le_lem_14 hG le_rfl (hm.trans (polynomial_rings_le_lem_384 (by norm_num)))
  have hMb : PolynomialRingsNs1488 (G^[29] g) M := by
    refine ⟨hm.trans (polynomial_rings_le_lem_384 (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact h_ne_zero_hyp_806 ⟨k, hk⟩
    · rw [hk, h_step_hyp_27176.coeff_natDegree]
      exact mvpoly_poly_eq_lem_2534 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (combinatorics_graph_eq_lem_6106 (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, Bounded2 (G^[3] g) (base k) := fun k => by
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_
      (mvpoly_poly_card_prop_lem_2 (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact CoreArithmeticNs3170.log_le_lem_14 hG (CoreArithmeticNs3170.log_le_lem_14 hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (core_arithmetic_le_lem_1050 2))
  have h_step_hyp_36046 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨h_step_hyp_36046 (i := 1) hr (by norm_num), h_step_hyp_36046 h_le_hyp_4618 (by norm_num),
      fun k => polynomial_rings_prop_of_mvpoly_poly_lem_220 (h_step_hyp_36046 le_rfl (by norm_num)) (hbase k),
      polynomial_rings_prop_of_mvpoly_poly_lem_220 (h_step_hyp_36046 le_rfl (by norm_num)) h_step_hyp_10926,
      fun l => ⟨artin_galois_prop_of_mvpoly_poly_lem_438 (h_step_hyp_36046 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        artin_galois_prop_of_mvpoly_poly_lem_438 (h_step_hyp_36046 le_rfl (by norm_num)) (hnum l)⟩,
      artin_galois_prop_of_mvpoly_poly_lem_438 (h_step_hyp_36046 le_rfl (by norm_num)) hMb,
      polynomial_rings_prop_of_mvpoly_poly_lem_220 (h_step_hyp_36046 le_rfl (by norm_num)) hden⟩,
    ?_, val_fld_4070, fun l => (hP l).1, ?_, h_step_hyp_27176, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [h_step_hyp_57398, h_step_hyp_27284, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, h_step_hyp_20972]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [h_step_hyp_42436, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, h_step_hyp_20972, sub_eq_zero,
      h_step_hyp_18950 l, Finset.mul_sum]
    simp only [h_step_hyp_37770, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, h_step_hyp_42436]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end Arithmetic2.ArtinGaloisNs1256
