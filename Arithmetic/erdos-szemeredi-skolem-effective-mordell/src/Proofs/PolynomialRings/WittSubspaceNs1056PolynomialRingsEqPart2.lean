module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem polynomial_rings_eq_lem_4604 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic2.Roth.wt]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_38 {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (mvpolyPolyMvpolyDef_204 p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [mvpolyPolyMvpolyDef_204, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homog_prop_lem_32 {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {n : ℕ} (c : CoreArithmeticNs2718 p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem deriv_eq_of_weighted_homog_lem {a b δ : ℕ} {f : MatrixLinearNs1918 p} (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ) :
    C (a : CoreArithmeticNs2718 p) * (X 0 * pderiv 0 f) + C (b : CoreArithmeticNs2718 p) * (X 1 * pderiv 1 f) = C (δ : CoreArithmeticNs2718 p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic2.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem polynomial_rings_ne_zero_lem_274 {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : CoreArithmeticNs2718 p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (CoreArithmeticNs2718 p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem polynomial_rings_dvd_lem_6 {c : CoreArithmeticNs2718 p} (hc : c ≠ 0) {π f : MatrixLinearNs1918 p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem prime_eq_lem_98 : Prime (X 0 : MatrixLinearNs1918 p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (CoreArithmeticNs2718 p))
  rw [← finSuccEquiv_X_zero (R := CoreArithmeticNs2718 p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (CoreArithmeticNs2718 p) 1).toMulEquiv).mp h

private theorem prime_prop_lem_30 {x y : MatrixLinearNs1918 p}
    (h : ∀ π : MatrixLinearNs1918 p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases core_arithmetic_exists_lem_828 : d = 0
  · subst core_arithmetic_exists_lem_828
    exact h _ prime_eq_lem_98 (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, h_step_hyp_53726⟩ := WfDvdMonoid.exists_irreducible_factor hd core_arithmetic_exists_lem_828
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (h_step_hyp_53726.trans hdx) (h_step_hyp_53726.trans hdy)

private theorem deriv_ne_zero_lem_6 {q : MatrixLinearNs1918 p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra core_arithmetic_exists_lem_828
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    exact core_arithmetic_exists_lem_828 (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact core_arithmetic_exists_lem_828 hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 core_arithmetic_exists_lem_828
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' h_lt_hyp_580
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp h_lt_hyp_580
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) polynomial_rings_eq_lem_1442 hr0
  rw [← hr] at h1
  omega

private theorem polynomial_rings_not_of_deriv_prime_lem {f π : MatrixLinearNs1918 p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (core_arithmetic_eq_lem_7230 : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have nat_deg_lt_fld_2 := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply deriv_ne_zero_lem_6 i
    have hi := core_arithmetic_eq_lem_7230 i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have matrix_linear_eq_lem_5150 : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have IsPolyCoeffNatDegLePred6 : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq nat_deg_lt_fld_2 hg0
    have h_deg_hyp : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : CoreArithmeticNs2718 p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (CoreArithmeticNs2718 p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (matrix_linear_eq_lem_5150 m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => nat_deg_lt_fld_2 (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem polynomial_rings_dvd_of_prime_tot_deg_lem {ℓ f π : MatrixLinearNs1918 p} (hℓ : ℓ ≠ 0)
    (IsPolyCoeffNatDegLePred6 : ℓ.totalDegree ≤ 1) (hπ : Prime π) (h_dvd_hyp_232 : π ∣ ℓ) (h_ideal_eq_zero_hyp : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := h_dvd_hyp_232
  obtain ⟨g, hg⟩ := h_ideal_eq_zero_hyp
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have h_finrank_le_hyp_42 := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at h_finrank_le_hyp_42
  have h_step_hyp_53726 : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]

private theorem poly_nat_deg_ne_zero_of_weighted_homog_lem {f : MatrixLinearNs1918 p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt 1 1) δ)
    (core_arithmetic_eq_zero_lem_46 : f ≠ 0) : ∃ g : Polynomial (CoreArithmeticNs2718 p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 core_arithmetic_eq_zero_lem_46
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm coeff_ne_zero_of_val_lem
      rw [if_neg, mul_zero]
      intro h1
      apply coeff_ne_zero_of_val_lem
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [polynomial_rings_eq_lem_4604] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [polynomial_rings_eq_lem_4604] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem polynomial_rings_lt_lem_122 (h_step_hyp_57804 : IsMvpolyPolyDvdPred) : IsMvpolyPolyWeightedHomogExistsPred24 := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have h_eq_hyp_6070 := hD.matrix_linear_mem_of_mvpoly_poly_lem_134
  have hiso : (mvpolyPolyMvpolyDef_204 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ := weighted_homog_prop_of_mvpoly_poly_lem_38 hD.iso
  have hsq : Squarefree (mvpolyPolyMvpolyDef_204 p Φ) := hG.1
  have hF0 : mvpolyPolyMvpolyDef_204 p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (mvpolyPolyMvpolyDef_204 p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [polynomial_rings_eq_lem_4604] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : CoreArithmeticNs2718 p) ≠ 0 := polynomial_rings_ne_zero_lem_274 (by omega) (by omega)
  have hE := deriv_eq_of_weighted_homog_lem (p := p) hiso
  have hM : ∀ π : MatrixLinearNs1918 p, Prime π → π ∣ pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) → π ∣ pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ mvpolyPolyMvpolyDef_204 p Φ := polynomial_rings_dvd_lem_6 hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact polynomial_rings_not_of_deriv_prime_lem hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have polynomial_rings_lt_lem_106 : a = 1 := by
      have h := hD.core_arithmetic_eq_of_prime_lem_4
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst polynomial_rings_lt_lem_106
    subst hab
    have val_fld_2826 := hE
    simp only [Nat.cast_one, map_one, one_mul] at val_fld_2826
    have hw : ∀ l m : ZMod p, (CoreArithmeticNs2920 p l m Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)).IsWeightedHomogeneous (Arithmetic2.Roth.wt 1 1) (δ - 1) :=
        weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hiso 0
      have h1 : (pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)).IsWeightedHomogeneous (Arithmetic2.Roth.wt 1 1) (δ - 1) :=
        weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hiso 1
      unfold CoreArithmeticNs2920
      exact (weighted_homog_prop_lem_32 _ h0).add (weighted_homog_prop_lem_32 _ h1)
    have h_step_hyp_58940 : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (CoreArithmeticNs2718 p) t] (mvpolyPolyMvpolyDef_204 p Φ) ≠ 0 →
        ∀ π : MatrixLinearNs1918 p, Prime π → π ∣ CoreArithmeticNs2920 p 1 t Φ → π ∣ mvpolyPolyMvpolyDef_204 p Φ → False := by
      intro t matrix_linear_eq_of_mvpoly_poly_lem_12 π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (CoreArithmeticNs2718 p) t = s := ⟨_, rfl⟩
      rw [hs] at matrix_linear_eq_of_mvpoly_poly_lem_12
      have hg' : CoreArithmeticNs2920 p 1 t Φ = pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) + C s * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := by
        simp only [CoreArithmeticNs2920, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) =
          X 0 * (pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) + C s * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)) - C (δ : CoreArithmeticNs2718 p) * mvpolyPolyMvpolyDef_204 p Φ := by
        linear_combination (-1 : MatrixLinearNs1918 p) * val_fld_2826
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have h_step_hyp_7750 : (C s * X 0 - X 1 : MatrixLinearNs1918 p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have h_has_deriv_hyp_8 : (C s * X 0 - X 1 : MatrixLinearNs1918 p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := polynomial_rings_dvd_of_prime_tot_deg_lem h_step_hyp_7750 h_has_deriv_hyp_8 hπ hl hF
        apply matrix_linear_eq_of_mvpoly_poly_lem_12
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, h_nat_deg_le_hyp_24, h_step_hyp_46900⟩ := poly_nat_deg_ne_zero_of_weighted_homog_lem hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : MatrixLinearNs1918 p, Prime π → π ∣ CoreArithmeticNs2920 p 1 t Φ → π ∣ mvpolyPolyMvpolyDef_204 p Φ → False
    have h_step_hyp_23802 : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (CoreArithmeticNs2718 p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (CoreArithmeticNs2718 p) t] (mvpolyPolyMvpolyDef_204 p Φ) = 0 := by
          by_contra h
          exact ht' (h_step_hyp_58940 t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [h_step_hyp_46900]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (CoreArithmeticNs2718 p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := h_nat_deg_le_hyp_24
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, coeff_ne_zero_of_val_lem⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, prime_prop_lem_30 (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, prime_prop_lem_30 (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      prime_prop_lem_30 fun π hπ h₁ h₂ => ?_⟩
    have h_le_hyp_5934 : ∀ t : ZMod p, CoreArithmeticNs2920 p 1 t Φ =
        pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) + C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) t) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := by
      intro t
      simp only [CoreArithmeticNs2920, map_one, one_mul]
    rw [h_le_hyp_5934] at h₁ h₂
    have hd : algebraMap (ZMod p) (CoreArithmeticNs2718 p) t₁ - algebraMap (ZMod p) (CoreArithmeticNs2718 p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => coeff_ne_zero_of_val_lem ((algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective h)
    have h1 : π ∣ pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := polynomial_rings_dvd_lem_6 hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨h_step_hyp_61424, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : CoreArithmeticNs2718 p) ≠ 0 := polynomial_rings_ne_zero_lem_274 ha (by omega)
    have h_step_hyp_50392 : (b : CoreArithmeticNs2718 p) ≠ 0 := polynomial_rings_ne_zero_lem_274 hb (by omega)
    have h_sum_mem_hyp_86 : IsRelPrime (pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)) (mvpolyPolyMvpolyDef_204 p Φ) := by
      refine prime_prop_lem_30 fun π hπ h0 hF => ?_
      have e : C (b : CoreArithmeticNs2718 p) * (X 1 * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)) =
          C (δ : CoreArithmeticNs2718 p) * mvpolyPolyMvpolyDef_204 p Φ - C (a : CoreArithmeticNs2718 p) * (X 0 * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := polynomial_rings_dvd_lem_6 h_step_hyp_50392 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (polynomial_rings_dvd_of_prime_tot_deg_lem (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have h_prime_hyp_2 : IsRelPrime (pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)) (mvpolyPolyMvpolyDef_204 p Φ) := by
      refine prime_prop_lem_30 fun π hπ h1 hF => ?_
      have e : C (a : CoreArithmeticNs2718 p) * (X 0 * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)) =
          C (δ : CoreArithmeticNs2718 p) * mvpolyPolyMvpolyDef_204 p Φ - C (b : CoreArithmeticNs2718 p) * (X 1 * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) := polynomial_rings_dvd_lem_6 haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine h_step_hyp_61424 (polynomial_rings_dvd_of_prime_tot_deg_lem (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have h_step_hyp_19954 : CoreArithmeticNs2920 p 1 0 Φ = pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) := by
      simp only [CoreArithmeticNs2920, map_one, map_zero, one_mul, zero_mul, add_zero]
    have h_step_hyp_42002 : CoreArithmeticNs2920 p 0 1 Φ = pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := by
      simp only [CoreArithmeticNs2920, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [h_step_hyp_19954]; exact h_sum_mem_hyp_86
    · rw [h_step_hyp_19954]; exact weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hiso 0
    · rw [h_step_hyp_42002]; exact h_prime_hyp_2
    · rw [h_step_hyp_42002]; exact weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hiso 1
    · rw [h_step_hyp_19954, h_step_hyp_42002]
      exact prime_prop_lem_30 hM

end Arithmetic2.Roth.WittSubspaceNs1056
