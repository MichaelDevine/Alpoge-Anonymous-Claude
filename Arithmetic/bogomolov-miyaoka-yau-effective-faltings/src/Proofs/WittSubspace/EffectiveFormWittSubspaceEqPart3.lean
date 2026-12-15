module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem witt_subspace_eq_of_mvpoly_poly_lem_12 {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = mvpolyPolyMvpolyDef_76 (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [mvpolyPolyMvpolyDef_76, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, mvpolyPolyMvpolyDef_76, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, mvpolyPolyMvpolyDef_76, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_200 {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_12, mvpolyPolyMvpolyDef_76, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem coeff_nat_deg_mem_of_mvpoly_poly_lem_8 {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    mvpolyPolyMvpolyDef_76 w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem coeff_exists_of_mvpoly_poly_lem_2 {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : mvpolyPolyMvpolyDef_76 w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [coeff_nat_deg_mem_of_mvpoly_poly_lem_8, h'])

open Polynomial in
private theorem witt_subspace_exists_of_nat_deg_lem {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (IsPolyCoeffNatDegLePred6 : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! core_arithmetic_eq_lem_7230
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : P.eval a = 0 := core_arithmetic_eq_lem_7230 a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr witt_subspace_prop_of_mvpoly_poly_lem_138)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have h_prod_dvd_hyp_2 : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt h_prod_dvd_hyp_2 IsPolyCoeffNatDegLePred6)

section ConvexMeasureNs2232
variable {σ : Type}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

private theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → τ) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_prod_mem_of_mvpoly_poly_lem_16 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem witt_subspace_prop_of_mvpoly_poly_lem_88 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) : Bounded2 (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem poly_deriv_prop_of_mvpoly_lem {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : PolynomialRingsNs1488 g ν) : PolynomialRingsNs1488 (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hν.2 _) ((combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact mvpoly_poly_le_lem_90 _

end ConvexMeasureNs2232

section MatrixLinearMapsNs2
variable {μ F : Type} [Field F]

private def WittSubspaceNs632 (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), IsMvpolyPolyMvpolyMemPred b S' ∧ Bounded2 b D' ∧
    IsWittMvpolyPolyEqZeroPred2 S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), IsWittMvpolyPropPred S' D' y →
        ∃ x, IsWittMvpolyPropPred S D x ∧ x ∘ some = y

private theorem WittSubspaceNs632.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    WittSubspaceNs632 b S D t → WittSubspaceNs632 b' S D t := by
  rintro ⟨S', D', hS', hD', h_prod_mem_hyp_4⟩
  exact ⟨S', D', fun q hq => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS' q hq), witt_subspace_prop_of_mvpoly_poly_lem_190 h hD', h_prod_mem_hyp_4⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_58 {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : IsMvpolyPolyMvpolyMemPred g S) (hD : Bounded2 g D)
    (h_step_hyp_24056 : aeval t D ≠ 0)
    (h_supp_mem_hyp_54 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    WittSubspaceNs632 g S D t := by
  obtain ⟨k₀, hk₀⟩ := coeff_exists_of_mvpoly_poly_lem_2 (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← witt_subspace_eq_of_mvpoly_poly_lem_12])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (combinatorics_graph_prop_of_mvpoly_poly_lem_118 hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact h_supp_mem_hyp_54 q hq k
  intro p _ K _ _ _ y ⟨hy0, h_mem_hyp_2138⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => h_mem_hyp_2138 <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_12, coeff_nat_deg_mem_of_mvpoly_poly_lem_8]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, witt_subspace_eq_of_mvpoly_poly_lem_200]
    convert ha using 2 <;> rfl

end MatrixLinearMapsNs2

private theorem submodule_sum_iff_lem_4 {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (h_step_hyp_27950 : IsMvpolyPolyIdealExistsPred G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : PolynomialRingsNs1488 (G g) ν) (IsPolyCoeffNatDegLePred6 : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : Bounded2 g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), Bounded2 (G^[5] g) E ∧
      IsMvpolyPolyMvpolyMemPred (G^[2] g) L ∧ IsWittMvpolyPolyEqZeroPred2 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), IsWittMvpolyPolyEqZeroPred2 L (x ∘ some) →
        mvpolyPolyMvpolyDef_76 (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, core_arithmetic_exists_lem_630, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : PolynomialRingsNs1488 (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (witt_subspace_prop_of_mvpoly_poly_lem_190 (hlt g).le hf) e)
    · simpa [h] using mvpoly_poly_eq_lem_34 (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_poly_le_lem_90 (G g)
  obtain ⟨χ, n, hχ, h_eq_hyp_5950, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := h_step_hyp_27950 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, IsPolyCoeffNatDegLePred6⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [h_eq_hyp_5950, hlc]⟩
  obtain ⟨r, hr, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have h_nat_deg_le_hyp_66 : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have h_step_hyp_38680 : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ polynomial_rings_le_of_mvpoly_poly_lem_152 k hk, ?_, ?_⟩
  · have h_step_hyp_23934 : χ.natDegree ≤ G^[2] g := hχ.1
    have h_abs_hyp_36 : ∀ k ∈ Finset.range m,
        Bounded2 (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hχ.2 _) some) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hf k))
      exact (core_arithmetic_exists_lem_630 3 g _ _ (hle 2 3 (by omega)) (core_arithmetic_exists_lem_630 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (sum_prod_mem_of_mvpoly_poly_lem_16 _ _ h_abs_hyp_36).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have complex_analytic_lt_lem_12 := hle 3 4 (by omega)
    exact (core_arithmetic_exists_lem_630 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [h_step_hyp_38680]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL h_lt_hyp_468 hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := witt_subspace_prop_of_mvpoly_poly_lem_138 R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => h_lt_hyp_468)
      (by simp [mvpolyPolyMvpolyDef_76, h, aeval_rename, hx])
    have hsplit : mvpolyPolyMvpolyDef_76 (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [coeff_nat_deg_mem_of_mvpoly_poly_lem_8, hm, Finset.sum_range_add, h_step_hyp_38680, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra coeff_ne_zero_of_val_lem
    exact mul_ne_zero (pow_ne_zero _ coeff_ne_zero_of_val_lem) hE h0

theorem witt_subspace_eq_lem_3366 : PolynomialRingsShiftNs2 := by
  intro h_step_hyp_41170 G G' h_step_hyp_58680 h_step_hyp_56208 h_step_hyp_27950 h_step_hyp_58122 h_step_hyp_39190 μ _ F _ _ g S D t hcard hS hD witt_subspace_eq_zero_lem_174 h_step_hyp_24056
  obtain ⟨hG, hG'⟩ := h_step_hyp_58680
  obtain ⟨hlt, -, -, hmono, core_arithmetic_exists_lem_630, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : WittSubspaceNs632 (G^[99] g) S D t from hP.mono (hG' g)
  by_cases h_supp_mem_hyp_54 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (witt_subspace_prop_of_mvpoly_poly_lem_58 hS hD h_step_hyp_24056 h_supp_mem_hyp_54).mono (hle 0 99 (by omega))
  push Not at h_supp_mem_hyp_54
  obtain ⟨q, hq, k, hk⟩ := h_supp_mem_hyp_54
  obtain ⟨ν, hν, IsPolyCoeffNatDegLePred6, hlc, h_le_hyp_1062, h_step_hyp_37360⟩ := h_step_hyp_58122 μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, combinatorics_graph_prop_of_mvpoly_poly_lem_118 (hS q hq), ⟨k, hk⟩,
      by rw [← witt_subspace_eq_of_mvpoly_poly_lem_12]; exact witt_subspace_eq_zero_lem_174 q hq⟩
  have h_submodule_eq_hyp_12 : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      Bounded2 (G^[5] g) E ∧ IsMvpolyPolyMvpolyMemPred (G^[2] g) L ∧ IsWittMvpolyPolyEqZeroPred2 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), IsWittMvpolyPolyEqZeroPred2 L (x ∘ some) →
        mvpolyPolyMvpolyDef_76 (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := submodule_sum_iff_lem_4 hG h_step_hyp_27950 hν IsPolyCoeffNatDegLePred6 hlc (hS f hf) (witt_subspace_eq_zero_lem_174 f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L h_finrank_le_hyp_168 using h_submodule_eq_hyp_12
  classical
  obtain ⟨s, hscard, h_mem_hyp_3808⟩ := h_step_hyp_39190 (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set CoreArithmeticNs578 := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have h_step_hyp_47186 : Bounded2 (G^[8] g) CoreArithmeticNs578 := by
    have mvpoly_poly_tot_deg_le_lem_206 := (sum_prod_mem_of_mvpoly_poly_lem_16 s' E fun f hf => (h_finrank_le_hyp_168 f (Finset.mem_filter.mp hf).2).1).2
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hD
      (witt_subspace_prop_of_mvpoly_poly_lem_88 (poly_deriv_prop_of_mvpoly_lem hν))) mvpoly_poly_tot_deg_le_lem_206)
    have h2 : G g + G g ≤ G^[2] g := (core_arithmetic_exists_lem_630 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (core_arithmetic_exists_lem_630 2 g _ _ h2 h2).1
    have complex_analytic_lt_lem_12 : G^[3] g < G^[4] g := hsucc 3
    have h_card_le_hyp_198 : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have core_arithmetic_eq_lem_23628 : s'.card * G^[5] g ≤ G^[6] g := (core_arithmetic_exists_lem_630 5 g _ _ h_card_le_hyp_198 le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (core_arithmetic_exists_lem_630 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (core_arithmetic_exists_lem_630 7 g _ _ h7 (core_arithmetic_eq_lem_23628.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, log_height_le_lem_26, h_step_hyp_51720, h_eq_hyp_310⟩ :=
    h_step_hyp_56208 μ (G^[9] g) ν (optionEquivLeft ℤ μ (CoreArithmeticNs578 ^ ν.natDegree))
    (witt_subspace_prop_of_mvpoly_poly_lem_18 (hle 1 9 (by omega)) hν)
    (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (witt_subspace_prop_of_mvpoly_poly_lem_190
      (core_arithmetic_exists_lem_630 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (polynomial_rings_prop_of_mvpoly_poly_lem_318 h_step_hyp_47186 _))) IsPolyCoeffNatDegLePred6
  have h_ne_zero_hyp_1424 : aeval t CoreArithmeticNs578 ≠ 0 := by
    simp only [CoreArithmeticNs578, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_step_hyp_24056 ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (h_finrank_le_hyp_168 f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [witt_subspace_eq_of_mvpoly_poly_lem_12, AlgEquiv.apply_symm_apply]
    exact h_step_hyp_37360
  have h_step_hyp_8130 : mvpolyPolyMvpolyDef_76 (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (mvpolyPolyMvpolyDef_76 (t ∘ some) (t none)) log_height_le_lem_26
    have h2 := (witt_subspace_eq_of_mvpoly_poly_lem_12 t (CoreArithmeticNs578 ^ ν.natDegree)).symm
    simp only [mvpolyPolyMvpolyDef_76, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 h_le_hyp_1062
    rw [h_le_hyp_1062, mul_zero, zero_add, h2] at h1
    rw [mvpolyPolyMvpolyDef_76, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ h_ne_zero_hyp_1424)
  obtain ⟨j, hj⟩ := coeff_exists_of_mvpoly_poly_lem_2 h_step_hyp_8130
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (hle 2 99 (by omega)) ((h_finrank_le_hyp_168 f hf).2.1 _ hc)
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hν.2 _) (h_eq_hyp_310.2 j))
    have h_step_hyp_48100 : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [h_step_hyp_48100]
    exact ((core_arithmetic_exists_lem_630 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (h_finrank_le_hyp_168 f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, h_mem_hyp_2138⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact h_mem_hyp_2138
  have h_step_hyp_9494 := left_ne_zero_of_mul hφ
  have h_nat_deg_eq_hyp_10 : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ h_step_hyp_9494
  have mvpoly_poly_coeff_eq_lem_106 := congrArg (Polynomial.map φ) log_height_le_lem_26
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at mvpoly_poly_coeff_eq_lem_106
  rw [← h_nat_deg_eq_hyp_10] at mvpoly_poly_coeff_eq_lem_106
  obtain ⟨a, ha0, h_supp_mem_hyp_66⟩ := witt_subspace_exists_of_nat_deg_lem
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at h_nat_deg_eq_hyp_10; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (h_nat_deg_eq_hyp_10 ▸ h_step_hyp_51720)) mvpoly_poly_coeff_eq_lem_106
  simp only [CoreArithmeticNs578, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at h_supp_mem_hyp_66
  obtain ⟨⟨h_le_hyp_3044, h_step_hyp_57092⟩, h_mem_hyp_4078⟩ := h_supp_mem_hyp_66
  have h_ne_zero_hyp_1790 : ψ ν.leadingCoeff ≠ 0 := fun h0 => h_step_hyp_9494 (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := h_step_hyp_41170 p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ h_ne_zero_hyp_1790,
      ← WittVector.constantCoeff_apply]; exact h_step_hyp_9494)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at h_step_hyp_57092)
  have h_witt_hyp_16 : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have h_sum_hyp_166 : mvpolyPolyMvpolyDef_76 y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have matrix_eq_lem_1888 : f ∈ s' := Finset.mem_filter.mpr ⟨h_mem_hyp_3808 f (hS f hf), hf⟩
    refine (h_finrank_le_hyp_168 f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) h_sum_hyp_166
      fun h0 => h_mem_hyp_4078 f matrix_eq_lem_1888 ?_
    have h1 := witt_subspace_eq_of_mvpoly_poly_lem_200 WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact h_witt_hyp_16 ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, witt_subspace_eq_of_mvpoly_poly_lem_200]
    exact h_witt_hyp_16 ▸ h_le_hyp_3044

end Arithmetic2.CurveReduction.EffectiveForm
