module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_le_lem_90 : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

private theorem mvpoly_poly_eq_lem_34 : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem mvpoly_poly_inj_le_lem_8 (hg : 1 ≤ g) (i : σ) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 hg ((combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.1 i)

private theorem mvpoly_poly_tot_deg_eq_lem_20 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem card_sum_mem_of_mvpoly_poly_lem_10 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem prod_mem_of_mvpoly_poly_lem_12 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section h_step_hyp_15162
variable {σ τ : Type}

private theorem poly_deriv_prop_of_mvpoly_lem {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : PolynomialRingsNs1488 b ν) : PolynomialRingsNs1488 (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : Bounded2 b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (combinatorics_graph_eq_lem_6106 σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using polynomial_rings_prop_of_mvpoly_poly_lem_300 (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact mvpoly_poly_le_lem_90

private theorem mvpoly_poly_prop_lem_354 {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : Bounded2 b r) :
    PolynomialRingsNs1488 b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using mvpoly_poly_tot_deg_eq_lem_20 hr
  · simpa using (mvpoly_poly_eq_lem_34 : Bounded2 b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (mvpoly_poly_le_lem_90 : Bounded2 b (0 : MvPolynomial σ ℤ))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1072 {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : PolynomialRingsNs1488 b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, Bounded2 b (a i))
    {y : MvPolynomial ι ℤ} (hy : Bounded2 b y) : Bounded2 ((b + 2) ^ 3) (mvpolyPolyMvpolyDef_76 a y ν) := by
  unfold mvpolyPolyMvpolyDef_76
  rw [Polynomial.eval₂_eq_sum_range]
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun k hk =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (g' := b + b * b + b * b) ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (combinatorics_graph_prop_of_mvpoly_poly_lem_82 (hν.2 k) a ha)
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_738 {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (mvpolyPolyMvpolyDef_76 a y ν) = mvpolyPolyMvpolyDef_76 (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold mvpolyPolyMvpolyDef_76
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem poly_eq_of_mvpoly_lem_126 {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    mvpolyPolyMvpolyDef_76 w z (Polynomial.X ^ r * χ) = z ^ r * mvpolyPolyMvpolyDef_76 w z χ := by
  simp [mvpolyPolyMvpolyDef_76]

private theorem poly_coeff_nat_deg_ne_zero_lem_8 {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
    (hp : p ≠ 0) :
    ∃ p' : Polynomial R, p = Polynomial.X ^ p.natTrailingDegree * p' ∧ p'.coeff 0 ≠ 0 ∧
      p'.natDegree ≤ p.natDegree ∧ ∀ k, p'.coeff k = p.coeff (k + p.natTrailingDegree) := by
  set r := p.natTrailingDegree
  obtain ⟨p', hp'⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hd
  have hc : ∀ k, p'.coeff k = p.coeff (k + r) := fun k => by
    rw [hp', Polynomial.coeff_X_pow_mul]
  have h0 : p' ≠ 0 := by rintro rfl; exact hp (by simpa using hp')
  refine ⟨p', hp', ?_, ?_, hc⟩
  · rw [hc, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  · conv_rhs => rw [hp']
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h0]
    omega

end h_step_hyp_15162

theorem polynomial_rings_eq_lem_6618 : WittSubspaceNs1042 := by
  intro G G' hG h_step_hyp_27950 h_step_hyp_58122 h_step_hyp_39190 ι F _ _ _ _ g S D t T hι hS hD hSt h_step_hyp_24056 witt_subspace_prop_of_mvpoly_poly_lem_138
  classical
  set w : T → F := fun i => t i
  choose ν h_step_hyp_42862 h_mem_hyp_3106 h_log_le_hyp_1116 h_eq_hyp_9204 h_step_hyp_6018 using fun l : {l // l ∉ T} => h_step_hyp_58122 T F g w (t l) (witt_subspace_prop_of_mvpoly_poly_lem_138 l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => h_log_le_hyp_1116 l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := h_step_hyp_39190 ι g hι
  set Q := s.filter (· ∈ S)
  have h_lt_hyp_898 : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have h_le_hyp_13138 : g ≤ G g := (hG.1.core_arithmetic_le_lem_36 g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e h_norm_hyp_126 h_step_hyp_35788 h_step_hyp_45468 using fun q : Q => h_step_hyp_27950 T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans h_le_hyp_13138) (fun l => ⟨h_step_hyp_42862 l, h_mem_hyp_3106 l⟩)
    (mvpoly_poly_prop_lem_354 (by have := hG.1.core_arithmetic_le_lem_36 g; omega)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_13138 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have h_le_hyp_8654 : ∀ q, χ q ≠ 0 := fun q h => by
    have := h_step_hyp_35788 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' h_eq_hyp_7608 h_deriv_le_hyp h_step_hyp_46314 h_step_hyp_61482 using fun q => poly_coeff_nat_deg_ne_zero_lem_8 (χ q) (h_le_hyp_8654 q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, h_deriv_le_hyp q, witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [h_step_hyp_61482]
    exact (h_norm_hyp_126 q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (mvpolyPolyMvpolyDef_76 (fun i : T => X i.1) (X l.1) (ν l)) =
        mvpolyPolyMvpolyDef_76 (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_738]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => mvpolyPolyMvpolyDef_76 (fun i : T => X i.1) q.1 (χ' q)
  let h_step_hyp_46420 : PlaquetteModels ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * h_step_hyp_46420.lead * h_step_hyp_46420.matrix_linear_eq_lem_128 * ∏ q, f q⟩, ?_, ?_⟩
  · have h_step_hyp_40434 : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(h_step_hyp_42862 l).1.trans h_step_hyp_40434,
      fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_40434 ((h_step_hyp_42862 l).2 k)⟩, h_mem_hyp_3106, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.core_arithmetic_le_lem_36 g; omega
    have h2 : g ≤ G (G g) := h_le_hyp_13138.trans (hG.1.core_arithmetic_le_lem_36 _).le
    have hlead : Bounded2 (card {l // l ∉ T} * G g) h_step_hyp_46420.lead := by
      have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun l _ =>
        polynomial_rings_prop_of_mvpoly_poly_lem_1020 Subtype.val ((h_step_hyp_42862 l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have h_step_hyp_5298 : Bounded2 (card {l // l ∉ T} * (2 * G g + 2) ^ 3) h_step_hyp_46420.matrix_linear_eq_lem_128 := by
      have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun l _ =>
        polynomial_rings_prop_of_mvpoly_poly_lem_1072 (poly_deriv_prop_of_mvpoly_lem (h_step_hyp_42862 l)) (fun i => mvpoly_poly_inj_le_lem_8 (σ := ι) h1 i.1)
          (mvpoly_poly_inj_le_lem_8 h1 l.1)
      rwa [Finset.card_univ] at this
    have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ f fun q _ => polynomial_rings_prop_of_mvpoly_poly_lem_1072
        ⟨(h_step_hyp_46314 q).trans (h_norm_hyp_126 q).1, fun k => by rw [h_step_hyp_61482]; exact (h_norm_hyp_126 q).2 _⟩
        (fun i => mvpoly_poly_inj_le_lem_8 (σ := ι) (by have := hG.1.core_arithmetic_le_lem_36 (G g); omega) i.1)
        (witt_subspace_prop_of_mvpoly_poly_lem_190 h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.le (i := 5) ?_ (by norm_num))
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hD hlead) h_step_hyp_5298) mvpoly_poly_tot_deg_le_lem_206)
    set K := G^[3] g
    have h_step_hyp_54196 := hG.1.core_arithmetic_le_lem_2840 g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.core_arithmetic_le_lem_5132 (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.log_le_lem_14 (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.core_arithmetic_le_lem_5132 (i := 2) le_rfl (by omega)
    have h_step_hyp_21130 : g ≤ K := hG.1.core_arithmetic_le_lem_262 3 g
    have hGK : G g ≤ K := hG.1.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
    have h_ne_zero_hyp_738 : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have h_subset_hyp_216 : 4 * (K * K) ≤ G^[5] g :=
      hG.1.tensor_liouville_le_lem_8 (hG.1.up (le_trans (by norm_num) h_step_hyp_54196) (by norm_num)) (hG.1.tensor_liouville_le_lem_8 le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans h_step_hyp_21130) hGK
    have := Nat.mul_le_mul (hβ.trans h_step_hyp_21130) hA
    have := Nat.mul_le_mul h_ne_zero_hyp_738 hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (h_eq_hyp_9204 l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_hyp_24056 ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact h_log_le_hyp_1116 l
      · change aeval t (∏ l, mvpolyPolyMvpolyDef_76 (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [polynomial_rings_eq_of_mvpoly_poly_lem_738]; simpa only [aeval_X] using h_step_hyp_6018 l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (mvpolyPolyMvpolyDef_76 _ q.1 (χ' q)) ≠ 0
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_738, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [mvpolyPolyMvpolyDef_76, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, h_lt_hyp_898 q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := h_step_hyp_45468 q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [mvpolyPolyMvpolyDef_76, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [h_eq_hyp_7608 q', poly_eq_of_mvpoly_lem_126] at hz
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_738] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end Arithmetic2.CurveReduction.EffectiveForm
