module
public import Proofs.WittVector.WittMvpolyPoly35
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_sym_6714 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_83 : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem aux_sym_413 : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem mvpoly_lem_226 (hg : 1 ≤ g) (i : σ) : aux_sym_388 g (X i : MvPolynomial σ ℤ) :=
  aux_sym_6714 hg ((aux_lem_31905 σ σ g g 0 0).2.2.1 i)

private theorem aux_lem_16499 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 hP

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_lem_9332 (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem aux_sym_10023 (f : σ → τ) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem aeval_of_mvpoly_lem_47 (hP : aux_sym_388 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) :=
  (aux_lem_31905 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem sum_of_mvpoly_lem_2 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem prod_of_mvpoly_lem_2 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section h_step_13393
variable {σ τ : Type}

private theorem poly_of_mvpoly_lem {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 b ν) : AuxNs4315 (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : aux_sym_388 b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (aux_lem_31905 σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using aux_lem_8754 (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact mvpoly_lem_83

private theorem poly_lem_150 {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : aux_sym_388 b r) :
    AuxNs4315 b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using aux_lem_16499 hr
  · simpa using (aux_sym_413 : aux_sym_388 b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (mvpoly_lem_83 : aux_sym_388 b (0 : MvPolynomial σ ℤ))

private theorem of_mvpoly_poly_lem_112 {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : AuxNs4315 b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, aux_sym_388 b (a i))
    {y : MvPolynomial ι ℤ} (hy : aux_sym_388 b y) : aux_sym_388 ((b + 2) ^ 3) (mvpolyPolyAlgHomDef_9 a y ν) := by
  unfold mvpolyPolyAlgHomDef_9
  rw [Polynomial.eval₂_eq_sum_range]
  refine aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 _ _ fun k hk =>
    aux_sym_6714 (g' := b + b * b + b * b) ?_ (aux_lem_8754 (aeval_of_mvpoly_lem_47 (hν.2 k) a ha)
      (aux_lem_9332 hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem aeval_of_mvpoly_poly_lem_4 {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (mvpolyPolyAlgHomDef_9 a y ν) = mvpolyPolyAlgHomDef_9 (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold mvpolyPolyAlgHomDef_9
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem poly_eq_of_mvpoly_lem_20 {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    mvpolyPolyAlgHomDef_9 w z (Polynomial.X ^ r * χ) = z ^ r * mvpolyPolyAlgHomDef_9 w z χ := by
  simp [mvpolyPolyAlgHomDef_9]

private theorem aux_lem_29165 {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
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

end h_step_13393

theorem aux_lem_29686 : AuxNs5897 := by
  intro G G' hG h_step_24698 h_step_51424 h_step_34634 ι F _ _ _ _ g S D t T hι hS hD hSt h_step_21322 aux_sym_5102
  classical
  set w : T → F := fun i => t i
  choose ν h_step_37846 h_step_40247 h_step_51379 h_step_52667 h_step_5262 using fun l : {l // l ∉ T} => h_step_51424 T F g w (t l) (aux_sym_5102 l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => h_step_51379 l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := h_step_34634 ι g hι
  set Q := s.filter (· ∈ S)
  have h_step_22712 : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have h_step_47354 : g ≤ G g := (hG.1.aux_sym_117 g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e h_step_41878 h_step_31564 h_step_40132 using fun q : Q => h_step_24698 T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans h_step_47354) (fun l => ⟨h_step_37846 l, h_step_40247 l⟩)
    (poly_lem_150 (by have := hG.1.aux_sym_117 g; omega)
      (aux_sym_6714 h_step_47354 (aux_sym_10023 split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have h_step_30991 : ∀ q, χ q ≠ 0 := fun q h => by
    have := h_step_31564 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' h_step_43629 h_step_18977 h_step_40897 h_step_54403 using fun q => aux_lem_29165 (χ q) (h_step_30991 q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, h_step_18977 q, aux_sym_6714 (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [h_step_54403]
    exact (h_step_41878 q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (mvpolyPolyAlgHomDef_9 (fun i : T => X i.1) (X l.1) (ν l)) =
        mvpolyPolyAlgHomDef_9 (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [aeval_of_mvpoly_poly_lem_4]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => mvpolyPolyAlgHomDef_9 (fun i : T => X i.1) q.1 (χ' q)
  let h_step_40998 : AuxNs385 ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * h_step_40998.lead * h_step_40998.aux_sym_211 * ∏ q, f q⟩, ?_, ?_⟩
  · have h_step_35702 : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(h_step_37846 l).1.trans h_step_35702,
      fun k => aux_sym_6714 h_step_35702 ((h_step_37846 l).2 k)⟩, h_step_40247, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.aux_sym_117 g; omega
    have h2 : g ≤ G (G g) := h_step_47354.trans (hG.1.aux_sym_117 _).le
    have hlead : aux_sym_388 (card {l // l ∉ T} * G g) h_step_40998.lead := by
      have := prod_of_mvpoly_lem_2 Finset.univ _ fun l _ =>
        aux_sym_10023 Subtype.val ((h_step_37846 l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have h_step_4656 : aux_sym_388 (card {l // l ∉ T} * (2 * G g + 2) ^ 3) h_step_40998.aux_sym_211 := by
      have := prod_of_mvpoly_lem_2 Finset.univ _ fun l _ =>
        of_mvpoly_poly_lem_112 (poly_of_mvpoly_lem (h_step_37846 l)) (fun i => mvpoly_lem_226 (σ := ι) h1 i.1)
          (mvpoly_lem_226 h1 l.1)
      rwa [Finset.card_univ] at this
    have aux_sym_8200 : aux_sym_388 (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := prod_of_mvpoly_lem_2 Finset.univ f fun q _ => of_mvpoly_poly_lem_112
        ⟨(h_step_40897 q).trans (h_step_41878 q).1, fun k => by rw [h_step_54403]; exact (h_step_41878 q).2 _⟩
        (fun i => mvpoly_lem_226 (σ := ι) (by have := hG.1.aux_sym_117 (G g); omega) i.1)
        (aux_sym_6714 h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine aux_sym_6714 (hG.le (i := 5) ?_ (by norm_num))
      (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 hD hlead) h_step_4656) aux_sym_8200)
    set K := G^[3] g
    have h_step_47979 := hG.1.aux_le_lem_4309 g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.aux_le_lem_7996 (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.aux_sym_266 (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.aux_le_lem_7996 (i := 2) le_rfl (by omega)
    have h_step_18697 : g ≤ K := hG.1.aux_sym_582 3 g
    have hGK : G g ≤ K := hG.1.aux_sym_3857 (i := 1) (by norm_num) le_rfl
    have h_step_21179 : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have h_step_48209 : 4 * (K * K) ≤ G^[5] g :=
      hG.1.aux_sym_351 (hG.1.up (le_trans (by norm_num) h_step_47979) (by norm_num)) (hG.1.aux_sym_351 le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans h_step_18697) hGK
    have := Nat.mul_le_mul (hβ.trans h_step_18697) hA
    have := Nat.mul_le_mul h_step_21179 hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (h_step_52667 l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_21322 ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact h_step_51379 l
      · change aeval t (∏ l, mvpolyPolyAlgHomDef_9 (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [aeval_of_mvpoly_poly_lem_4]; simpa only [aeval_X] using h_step_5262 l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (mvpolyPolyAlgHomDef_9 _ q.1 (χ' q)) ≠ 0
        rw [aeval_of_mvpoly_poly_lem_4, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [mvpolyPolyAlgHomDef_9, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, h_step_22712 q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := h_step_40132 q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [mvpolyPolyAlgHomDef_9, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [h_step_43629 q', poly_eq_of_mvpoly_lem_20] at hz
      rw [aeval_of_mvpoly_poly_lem_4] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
