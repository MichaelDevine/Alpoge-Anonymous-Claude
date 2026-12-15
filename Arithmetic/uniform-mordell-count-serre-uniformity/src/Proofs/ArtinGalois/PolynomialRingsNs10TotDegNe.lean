module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
open MvPolynomial

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
namespace PolynomialRingsNs292

theorem tot_deg_ne_zero_of_mvpoly_poly_lem_8 {σ F : Type*} [CommSemiring F] {Q : MvPolynomial σ F}
    (hQ : Q ≠ 0) : homogeneousComponent Q.totalDegree Q ≠ 0 := by
  classical
  have coeff_ne_zero_of_val_lem : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
  obtain ⟨α, hα, IsPolyCoeffNatDegLePred6⟩ := Finset.exists_mem_eq_sup Q.support coeff_ne_zero_of_val_lem (fun s => s.sum fun _ e => e)
  intro h
  have := congrArg (fun p : MvPolynomial σ F => p.coeff α) h
  have hd : α.degree = Q.totalDegree := by rw [totalDegree, IsPolyCoeffNatDegLePred6]; rfl
  simp [coeff_homogeneousComponent, hd] at this
  exact (mem_support_iff.mp hα) this

theorem tot_deg_le_of_mvpoly_poly_lem_124 {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α i) (hf i))).trans ?_)
  exact le_totalDegree hα

theorem coeff_nat_deg_le_of_poly_lem_44 {R σ : Type*} [CommSemiring R] (v : σ → Polynomial R) (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ 1)
    (s : Finset σ) (e : σ → ℕ) :
    (∏ i ∈ s, v i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, v i ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (v i).coeff 1 ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (v a ^ e a).natDegree ≤ e a := by
      simpa using Polynomial.natDegree_pow_le_of_le (e a) (core_arithmetic_eq_lem_15176 a)
    have h2 : (v a ^ e a).coeff (e a) = (v a).coeff 1 ^ e a := by
      simpa using Polynomial.coeff_pow_of_natDegree_le (m := e a) (core_arithmetic_eq_lem_15176 a)
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add h1 ih.1), by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, ih.2, h2]⟩

theorem supp_coeff_mem_of_mvpoly_poly_lem_38 {F R σ : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R] (v : σ → Polynomial R)
    (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ 1) (Q : MvPolynomial σ F) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    (aeval v Q).coeff d = aeval (fun i => (v i).coeff 1) (homogeneousComponent d Q) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [aeval_monomial, aeval_monomial, Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  have IsPolyCoeffNatDegLePred6 : α.degree ≤ d := (le_totalDegree hα).trans hd
  obtain ⟨h1, h2⟩ := coeff_nat_deg_le_of_poly_lem_44 v core_arithmetic_eq_lem_15176 α.support α
  have hsum : ∑ i ∈ α.support, α i = α.degree := rfl
  split_ifs with h
  · rw [Finsupp.prod, ← h, ← hsum, h2]
    rfl
  · rw [Finsupp.prod, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [hsum] at h1
    omega

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι F : Type*} [CommRing F] (a : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) (j : ι) :
    pderiv j (aeval (Sum.elim (fun k => C (a k)) X) P : MvPolynomial ι F) =
      aeval (Sum.elim (fun k => C (a k)) X) (pderiv (Sum.inr j) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    rcases s with k | l
    · simp [hp]
    · simp [hp, pderiv_X, Pi.single_apply]
      split_ifs <;> simp

theorem sum_exists_of_cont_lem {F σ : Type*} [Field F] [CharZero F] [Finite σ] {H : MvPolynomial σ F} (hH : H ≠ 0) {D : ℕ}
    (hD : H.totalDegree ≤ D) : ∃ u : σ → ℕ, (∀ i, 1 ≤ u i ∧ u i ≤ D + 1) ∧ eval (fun i => (u i : F)) H ≠ 0 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  apply hH
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.Icc 1 (D + 1)).image (Nat.cast : ℕ → F))
    (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    have := (degreeOf_le_totalDegree H i).trans hD
    omega
  · choose u hu h_step_hyp_61118 using fun i => Finset.mem_image.mp (hx i)
    have : x = fun i => (u i : F) := funext fun i => (h_step_hyp_61118 i).symm
    subst this
    exact coeff_ne_zero_of_val_lem u fun i => Finset.mem_Icc.mp (hu i)

theorem matrix_linear_prop_lem_1810 {F K : Type*} [Field F] [Field K] [Algebra F K] (R : Subalgebra F K) (s : Set K)
    (hs : ∀ a ∈ s, IsIntegral R a) {x : K} (hx : IsIntegral (Algebra.adjoin F s) x) : IsIntegral R x := by
  let T := integralClosure R K
  have hle : Algebra.adjoin F s ≤ T.restrictScalars F :=
    Algebra.adjoin_le fun a ha => (mem_integralClosure_iff R K).mpr (hs a ha)
  let φ : Algebra.adjoin F s →+* T :=
    { toFun := fun b => ⟨b, hle b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpx⟩ := hx
  have hT : IsIntegral T x := ⟨p.map φ, hp.map φ, by rw [Polynomial.eval₂_map]; exact hpx⟩
  exact isIntegral_trans x hT

theorem artin_galois_le_of_mvpoly_poly_lem_64 {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] {m : ℕ}
    (w : Fin (m + 1) → K) (Q : MvPolynomial (Fin (m + 1)) F) (hQ : Q ≠ 0) (h_mem_hyp_2872 : aeval w Q = 0) {D : ℕ}
    (hD : Q.totalDegree ≤ D) : ∃ u : Fin (m + 1) → ℕ, (∀ i, 1 ≤ u i ∧ u i ≤ D + 1) ∧
      IsIntegral (Algebra.adjoin F (Set.range fun j : Fin m =>
        (u (Fin.last m) : K) * w j.castSucc - (u j.castSucc : K) * w (Fin.last m)))
        ((u (Fin.last m) : K)⁻¹ * w (Fin.last m)) := by
  classical
  have hH := tot_deg_ne_zero_of_mvpoly_poly_lem_8 hQ
  have h_step_hyp_52890 : (homogeneousComponent Q.totalDegree Q).totalDegree ≤ D := by
    rw [(homogeneousComponent_isHomogeneous _ Q).totalDegree hH]
    exact hD
  obtain ⟨u, hu, coeff_ne_zero_of_val_lem⟩ := sum_exists_of_cont_lem hH h_step_hyp_52890
  refine ⟨u, hu, ?_⟩
  set S := Algebra.adjoin F (Set.range fun j : Fin m =>
    (u (Fin.last m) : K) * w j.castSucc - (u j.castSucc : K) * w (Fin.last m))
  have ht : (u (Fin.last m) : K) ≠ 0 := by
    have := (hu (Fin.last m)).1
    exact_mod_cast (by omega : u (Fin.last m) ≠ 0)
  let z : Fin m → S := fun j => ((u (Fin.last m) : F)⁻¹) • ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : Fin (m + 1) → Polynomial S := Fin.lastCases
    (Polynomial.C (algebraMap F S (u (Fin.last m))) * Polynomial.X)
    fun j => Polynomial.C (z j) + Polynomial.C (algebraMap F S (u j.castSucc)) * Polynomial.X
  have core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ 1 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [v, Fin.lastCases_last]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    | cast j =>
      simp only [v, Fin.lastCases_castSucc]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hv1 : (fun i => (v i).coeff 1) = fun i => algebraMap F S (u i : F) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [v]
    | cast j => simp [v]
  set x : K := (u (Fin.last m) : K)⁻¹ * w (Fin.last m)
  have hvx : (fun i => Polynomial.aeval x (v i)) = w := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp [v, x]
      field_simp
    | cast j =>
      simp [v, x, z, Algebra.smul_def]
      field_simp
      ring
  have hp0 : Polynomial.aeval x (aeval v Q) = 0 := by
    have := MvPolynomial.comp_aeval_apply (R := F) v ((Polynomial.aeval x).restrictScalars F) Q
    simp only [AlgHom.coe_restrictScalars'] at this
    rw [this, hvx, h_mem_hyp_2872]
  have IsPolyCoeffNatDegLePred6 : (aeval v Q).natDegree ≤ Q.totalDegree := by
    rw [← MvPolynomial.aeval_map_algebraMap (A := S)]
    have hm : (map (algebraMap F S) Q).totalDegree ≤ Q.totalDegree := Finset.sup_mono (support_map_subset _ _)
    have h := MvPolynomial.aeval_natDegree_le (map (algebraMap F S) Q) hm v core_arithmetic_eq_lem_15176
    rwa [mul_one] at h
  have hcoeff : (aeval v Q).coeff Q.totalDegree =
      algebraMap F S (eval (fun i => (u i : F)) (homogeneousComponent Q.totalDegree Q)) := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_38 v core_arithmetic_eq_lem_15176 Q le_rfl, hv1, ← MvPolynomial.coe_aeval_eq_eval]
    exact (MvPolynomial.comp_aeval_apply (R := F) (fun i => (u i : F)) (Algebra.ofId F S) _).symm
  set e := eval (fun i => (u i : F)) (homogeneousComponent Q.totalDegree Q)
  refine ⟨Polynomial.C (algebraMap F S e⁻¹) * aeval v Q, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
      (Polynomial.natDegree_C_mul_le _ _ |>.trans IsPolyCoeffNatDegLePred6) ?_
    rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one]
  · rw [← Polynomial.aeval_def, map_mul, hp0, mul_zero]

variable {G : ℕ → ℕ}

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, he⟩

theorem artin_galois_prop_lem_1888 (E : ArtinGaloisNs758) {g g' : ℕ} (h : g ≤ g') {ι : Type} [Fintype ι] {w : ι → E.K} (hw : E.ConvexMeasureNs1988 g w) :
    E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (hw.2.2 l)⟩

theorem computable_le_lem_8 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem core_arithmetic_le_lem_2330 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => computable_le_lem_8 hG b) hij b

theorem artin_galois_prop_lem_1702 (hG : CoreArithmeticNs3170 G) (hA : CoreArithmeticNs1630 G) (E : ArtinGaloisNs758) {h : ℕ} {a b : E.K} (ha : AlgOfSize h E.y a)
    (hb : AlgOfSize h E.y b) {t s : ℕ} (ht : t ≤ 2 ^ G h) (hs : s ≤ 2 ^ G h) :
    AlgOfSize (G^[4] h) E.y ((t : E.K) * a - (s : E.K) * b) := by
  have h1 := computable_le_lem_8 hG h
  have h2 := h1.trans (computable_le_lem_8 hG (G h))
  have hab := hA E (G h) _ _ (artin_galois_prop_lem_3028 h1 ha) (artin_galois_prop_lem_3028 h1 hb)
  have matrix_linear_le_lem_368 := hab.2.2.2.2.2 (t : ℤ) (by simpa using ht)
  have cs := hab.2.2.2.2.2 (-(s : ℤ)) (by simpa using hs)
  have p1 := (hA E (G (G h)) _ _ matrix_linear_le_lem_368 (artin_galois_prop_lem_3028 h2 ha)).2.1
  have p2 := (hA E (G (G h)) _ _ cs (artin_galois_prop_lem_3028 h2 hb)).2.1
  have hsum := (hA E (G (G (G h))) _ _ p1 p2).1
  have heq : ((t : ℤ) : E.K) * a + ((-(s : ℤ) : ℤ) : E.K) * b = (t : E.K) * a - (s : E.K) * b := by
    push_cast
    ring
  rw [heq] at hsum
  exact hsum

theorem sum_exists_lem_288 (E : ArtinGaloisNs758) {γ : Type} (c : γ → E.K) {m h h' : ℕ} (hh : h ≤ h') (w : Fin m → E.K)
    (hw : ∀ j, AlgOfSize h E.y (w j)) (hi : AlgebraicIndependent (gen c) w) :
    ∃ (r : ℕ) (ℓ : Fin r → Fin m → ℤ), r ≤ m ∧ (∀ k, AlgOfSize h' E.y (∑ j, ℓ k j * w j)) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ j, ℓ k j * w j) ∧
      ∀ j, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ j, ℓ k j * w j)) (w j) := by
  classical
  have hk : ∀ k, ∑ j, ((if k = j then 1 else 0 : ℤ) : E.K) * w j = w k := by
    intro k
    simp
  refine ⟨m, fun k j => if k = j then 1 else 0, le_rfl, ?_⟩
  beta_reduce
  have hf : (fun k => ∑ j, ((if k = j then 1 else 0 : ℤ) : E.K) * w j) = w := funext hk
  rw [hf]
  simp only [hk]
  exact ⟨fun k => artin_galois_prop_lem_3028 hh (hw k), hi, fun j =>
    isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range w)) (x := ⟨w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)⟩

theorem mvpoly_poly_exists_lem_122 (hG : CoreArithmeticNs3170 G) (hA : CoreArithmeticNs1630 G) (hD : ArtinGaloisNs148 G) (E : ArtinGaloisNs758) {γ : Type} [Fintype γ]
    (c : γ → E.K) : ∀ (m h : ℕ) (w : Fin m → E.K), E.ConvexMeasureNs1988 h c → m ≤ h → (∀ j, AlgOfSize h E.y (w j)) →
      ∃ (r : ℕ) (ℓ : Fin r → Fin m → ℤ), r ≤ m ∧ (∀ k, AlgOfSize (G^[4 * m] h) E.y (∑ j, ℓ k j * w j)) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ j, ℓ k j * w j) ∧
        ∀ j, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ j, ℓ k j * w j)) (w j) := by
  classical
  intro m
  induction m with
  | zero =>
    intro h w _ _ hw
    exact sum_exists_lem_288 E c le_rfl w hw algebraicIndependent_empty_type
  | succ m ih =>
    intro h w hc hm hw
    by_cases hi : AlgebraicIndependent (gen c) w
    · exact sum_exists_lem_288 E c (core_arithmetic_le_lem_2330 hG (Nat.zero_le _) h) w hw hi
    obtain ⟨P, hPb, hP0, i, hPi⟩ := hD E h γ (Fin (m + 1)) c w hc ⟨hc.1, by simpa using hm, hw⟩ hi
    let a : γ → gen c := fun k => ⟨c k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P' : MvPolynomial (γ ⊕ Fin (m + 1)) ℤ,
        aeval w (aeval (Sum.elim (fun k => C (a k)) X) P' : MvPolynomial (Fin (m + 1)) (gen c)) =
          aeval (Sum.elim c w) P' := by
      intro P'
      have := MvPolynomial.comp_aeval_apply (R := ℤ) (Sum.elim (fun k => C (a k)) X)
        ((aeval w).restrictScalars ℤ) P'
      simp only [AlgHom.coe_restrictScalars'] at this
      rw [this]
      congr 2
      funext s
      cases s <;> simp [a]
    set Q : MvPolynomial (Fin (m + 1)) (gen c) := aeval (Sum.elim (fun k => C (a k)) X) P with h_step_hyp_55996
    have h_mem_hyp_2872 : aeval w Q = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hP0]
    have hQ : Q ≠ 0 := by
      intro h0
      apply hPi
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← deriv_eq_of_mvpoly_poly_lem_6, ← h_step_hyp_55996, h0, map_zero, map_zero]
    have h_step_hyp_19510 : Q.totalDegree ≤ G h :=
      (tot_deg_le_of_mvpoly_poly_lem_124 _ (fun s => by cases s <;> simp) P).trans hPb.1
    obtain ⟨u, hu, hint⟩ := artin_galois_le_of_mvpoly_poly_lem_64 w Q hQ h_mem_hyp_2872 h_step_hyp_19510
    set t := u (Fin.last m)
    let w' : Fin m → E.K := fun j => (t : E.K) * w j.castSucc - (u j.castSucc : E.K) * w (Fin.last m)
    have h2 : G h + 1 ≤ 2 ^ G h := Nat.lt_two_pow_self
    have hw' : ∀ j, AlgOfSize (G^[4] h) E.y (w' j) := fun j =>
      artin_galois_prop_lem_1702 hG hA E (hw _) (hw _) ((hu _).2.trans h2) ((hu _).2.trans h2)
    have h4 : h ≤ G^[4] h := core_arithmetic_le_lem_2330 hG (Nat.zero_le 4) h
    obtain ⟨r, val_fld_2370, hr, log_height_finrank_log_le_lem_8, hind, hint'⟩ := ih (G^[4] h) w' (artin_galois_prop_lem_1888 E h4 hc) (by omega) hw'
    let ℓ : Fin r → Fin (m + 1) → ℤ := fun k =>
      Fin.lastCases (-(∑ j, val_fld_2370 k j * (u j.castSucc : ℤ))) fun j => val_fld_2370 k j * (t : ℤ)
    have sumDef_264 : (fun k => ∑ i, (ℓ k i : E.K) * w i) = fun k => ∑ j, (val_fld_2370 k j : E.K) * w' j := by
      funext k
      rw [Fin.sum_univ_castSucc]
      simp only [ℓ, Fin.lastCases_castSucc, Fin.lastCases_last, w']
      push_cast
      rw [neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine ⟨r, ℓ, hr.trans (Nat.le_succ m), ?_⟩
    rw [sumDef_264]
    have core_arithmetic_le_of_exp_norm_lem : G^[4 * m] (G^[4] h) = G^[4 * (m + 1)] h := by
      rw [← Function.iterate_add_apply]
      ring_nf
    refine ⟨fun k => ?_, hind, ?_⟩
    · rw [congrFun sumDef_264 k, ← core_arithmetic_le_of_exp_norm_lem]
      exact log_height_finrank_log_le_lem_8 k
    set MatrixLinearNs1918 := Algebra.adjoin (gen c) (Set.range fun k => ∑ j, (val_fld_2370 k j : E.K) * w' j)
    have log_height_abs_le_lem : ∀ n : ℕ, IsIntegral MatrixLinearNs1918 (n : E.K) := fun n => by
      simpa using isIntegral_algebraMap (R := MatrixLinearNs1918) (A := E.K) (x := (n : MatrixLinearNs1918))
    have matrix_linear_exists_lem_1318 : (t : E.K) ≠ 0 := by
      have := (hu (Fin.last m)).1
      exact_mod_cast (by omega : t ≠ 0)
    have hx := matrix_linear_prop_lem_1810 MatrixLinearNs1918 _ (by rintro _ ⟨j, rfl⟩; exact hint' j) hint
    have hlast : IsIntegral MatrixLinearNs1918 (w (Fin.last m)) := by
      have := (log_height_abs_le_lem t).mul hx
      rwa [← mul_assoc, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_mul] at this
    have hinv : IsIntegral MatrixLinearNs1918 ((t : E.K)⁻¹) := by
      have := isIntegral_algebraMap (R := MatrixLinearNs1918) (A := E.K) (x := algebraMap (gen c) MatrixLinearNs1918 ((t : gen c)⁻¹))
      simpa [← IsScalarTower.algebraMap_apply] using this
    intro i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j =>
      have := hinv.mul ((hint' j).add ((log_height_abs_le_lem (u j.castSucc)).mul hlast))
      have heq : (t : E.K)⁻¹ * (w' j + (u j.castSucc : E.K) * w (Fin.last m)) = w j.castSucc := by
        simp only [w']
        field_simp
        ring
      rwa [heq] at this

end PolynomialRingsNs292

open PolynomialRingsNs292 in
theorem artin_galois_eq_lem_1552 : IsArtinGaloisEqPred1960 := by
  intro G G' matrix_eq_zero_lem_168 hA hD E g γ ι _ _ c z hc hz
  classical
  have hG := matrix_eq_zero_lem_168.1
  let e := Fintype.equivFin ι
  obtain ⟨r, ℓ, hr, log_height_finrank_log_le_lem_8, hind, hint⟩ := mvpoly_poly_exists_lem_122 hG hA hD E c (Fintype.card ι) g (z ∘ e.symm) hc hz.2.1
    (fun j => hz.2.2 _)
  have sumDef_264 : (fun k => ∑ i, ((ℓ k (e i) : ℤ) : E.K) * z i) =
      fun k => ∑ j, (ℓ k j : E.K) * (z ∘ e.symm) j := by
    funext k
    rw [← e.sum_comp]
    simp
  have hbound : G^[4 * Fintype.card ι] g ≤ G' g := by
    have h1 : 4 * Fintype.card ι ≤ G^[99] g := by
      have h4 : 4 * g ≤ G g := by
        have := hG.2 g
        have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have h_step_hyp_53004 : G^[1] g ≤ G^[99] g := core_arithmetic_le_lem_2330 hG (by norm_num) g
      have := hz.2.1
      simp only [Function.iterate_one] at h_step_hyp_53004
      omega
    exact (core_arithmetic_le_lem_2330 hG h1 g).trans (matrix_eq_zero_lem_168.2 g)
  have h_le_hyp_13138 : g ≤ G' g := (core_arithmetic_le_lem_2330 hG (Nat.zero_le _) g).trans hbound
  refine ⟨r, fun k i => ℓ k (e i), ?_⟩
  beta_reduce
  rw [sumDef_264]
  refine ⟨⟨hc.1.trans h_le_hyp_13138, ?_, fun k => ?_⟩, hind, fun i => ?_⟩
  · simpa using hr.trans (hz.2.1.trans h_le_hyp_13138)
  · exact artin_galois_prop_lem_3028 hbound (log_height_finrank_log_le_lem_8 k)
  · simpa using hint (e i)

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
