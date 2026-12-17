module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem aux_eq_lem_10411 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]

private theorem of_mvpoly_lem_141 {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (mvpolyDef_159 p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [mvpolyDef_159, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem mvpoly_lem_265 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem aux_lem_25876 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {n : ℕ} (c : aux_sym_7328 p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem mvpoly_eq_lem_139 {a b δ : ℕ} {f : aux_sym_7579 p} (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ) :
    C (a : aux_sym_7328 p) * (X 0 * pderiv 0 f) + C (b : aux_sym_7328 p) * (X 1 * pderiv 1 f) = C (δ : aux_sym_7328 p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem aux_ne_zero_lem_727 {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : aux_sym_7328 p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (aux_sym_7328 p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem aux_lem_5578 {c : aux_sym_7328 p} (hc : c ≠ 0) {π f : aux_sym_7579 p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem aux_sym_3774 : Prime (X 0 : aux_sym_7579 p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (aux_sym_7328 p))
  rw [← finSuccEquiv_X_zero (R := aux_sym_7328 p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (aux_sym_7328 p) 1).toMulEquiv).mp h

private theorem of_prime_lem_96 {x y : aux_sym_7579 p}
    (h : ∀ π : aux_sym_7579 p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases aux_sym_6653 : d = 0
  · subst aux_sym_6653
    exact h _ aux_sym_3774 (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, h_step_47552⟩ := WfDvdMonoid.exists_irreducible_factor hd aux_sym_6653
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (h_step_47552.trans hdx) (h_step_47552.trans hdy)

private theorem mvpoly_eq_zero_lem_8 {q : aux_sym_7579 p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra aux_sym_6653
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    exact aux_sym_6653 (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact aux_sym_6653 hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 aux_sym_6653
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' h_step_15273
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp h_step_15273
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) aux_sym_2439 hr0
  rw [← hr] at h1
  omega

private theorem of_mvpoly_prime_lem_7 {f π : aux_sym_7579 p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (aux_sym_3246 : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have aux_sym_5293 := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply mvpoly_eq_zero_lem_8 i
    have hi := aux_sym_3246 i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have aux_sym_4200 : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have aux_sym_8921 : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq aux_sym_5293 hg0
    have h_step_1680 : degreeOf i (π * g) < p :=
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
      have h3 : ((n i : ℕ) : aux_sym_7328 p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (aux_sym_7328 p) p] at h3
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
      exact (aux_sym_4200 m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => aux_sym_5293 (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem of_mvpoly_prime_lem_13 {ℓ f π : aux_sym_7579 p} (hℓ : ℓ ≠ 0)
    (aux_sym_8921 : ℓ.totalDegree ≤ 1) (hπ : Prime π) (h_step_49387 : π ∣ ℓ) (h_step_6657 : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := h_step_49387
  obtain ⟨g, hg⟩ := h_step_6657
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have h_step_13311 := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at h_step_13311
  have h_step_47552 : π.totalDegree ≠ 0 := by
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

private theorem poly_eval_ne_zero_lem {f : aux_sym_7579 p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt 1 1) δ)
    (aux_sym_706 : f ≠ 0) : ∃ g : Polynomial (aux_sym_7328 p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 aux_sym_706
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm aux_sym_8036
      rw [if_neg, mul_zero]
      intro h1
      apply aux_sym_8036
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [aux_eq_lem_10411] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [aux_eq_lem_10411] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem aux_lem_14606 (h_step_51161 : mvpolyDef_132) : mvpolyZmodPrimeDef := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have h_step_34892 := hD.aux_sym_7269
  have hiso : (mvpolyDef_159 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ := of_mvpoly_lem_141 hD.iso
  have hsq : Squarefree (mvpolyDef_159 p Φ) := hG.1
  have hF0 : mvpolyDef_159 p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (mvpolyDef_159 p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [aux_eq_lem_10411] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : aux_sym_7328 p) ≠ 0 := aux_ne_zero_lem_727 (by omega) (by omega)
  have hE := mvpoly_eq_lem_139 (p := p) hiso
  have hM : ∀ π : aux_sym_7579 p, Prime π → π ∣ pderiv 0 (mvpolyDef_159 p Φ) → π ∣ pderiv 1 (mvpolyDef_159 p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ mvpolyDef_159 p Φ := aux_lem_5578 hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact of_mvpoly_prime_lem_7 hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have aux_sym_4153 : a = 1 := by
      have h := hD.aux_sym_1175
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst aux_sym_4153
    subst hab
    have aux_sym_4735 := hE
    simp only [Nat.cast_one, map_one, one_mul] at aux_sym_4735
    have hw : ∀ l m : ZMod p, (AuxNs4987 p l m Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (mvpolyDef_159 p Φ)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt 1 1) (δ - 1) :=
        mvpoly_lem_265 hiso 0
      have h1 : (pderiv 1 (mvpolyDef_159 p Φ)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt 1 1) (δ - 1) :=
        mvpoly_lem_265 hiso 1
      unfold AuxNs4987
      exact (aux_lem_25876 _ h0).add (aux_lem_25876 _ h1)
    have h_step_52168 : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (aux_sym_7328 p) t] (mvpolyDef_159 p Φ) ≠ 0 →
        ∀ π : aux_sym_7579 p, Prime π → π ∣ AuxNs4987 p 1 t Φ → π ∣ mvpolyDef_159 p Φ → False := by
      intro t aux_sym_398 π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (aux_sym_7328 p) t = s := ⟨_, rfl⟩
      rw [hs] at aux_sym_398
      have hg' : AuxNs4987 p 1 t Φ = pderiv 0 (mvpolyDef_159 p Φ) + C s * pderiv 1 (mvpolyDef_159 p Φ) := by
        simp only [AuxNs4987, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (mvpolyDef_159 p Φ) =
          X 0 * (pderiv 0 (mvpolyDef_159 p Φ) + C s * pderiv 1 (mvpolyDef_159 p Φ)) - C (δ : aux_sym_7328 p) * mvpolyDef_159 p Φ := by
        linear_combination (-1 : aux_sym_7579 p) * aux_sym_4735
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (mvpolyDef_159 p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have h_step_6812 : (C s * X 0 - X 1 : aux_sym_7579 p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have h_step_45010 : (C s * X 0 - X 1 : aux_sym_7579 p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := of_mvpoly_prime_lem_13 h_step_6812 h_step_45010 hπ hl hF
        apply aux_sym_398
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (mvpolyDef_159 p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, h_step_10762, h_step_41431⟩ := poly_eval_ne_zero_lem hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : aux_sym_7579 p, Prime π → π ∣ AuxNs4987 p 1 t Φ → π ∣ mvpolyDef_159 p Φ → False
    have h_step_21078 : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (aux_sym_7328 p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (aux_sym_7328 p) t] (mvpolyDef_159 p Φ) = 0 := by
          by_contra h
          exact ht' (h_step_52168 t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [h_step_41431]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (aux_sym_7328 p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (aux_sym_7328 p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := h_step_10762
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, aux_sym_8036⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, of_prime_lem_96 (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, of_prime_lem_96 (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      of_prime_lem_96 fun π hπ h₁ h₂ => ?_⟩
    have h_step_21301 : ∀ t : ZMod p, AuxNs4987 p 1 t Φ =
        pderiv 0 (mvpolyDef_159 p Φ) + C (algebraMap (ZMod p) (aux_sym_7328 p) t) * pderiv 1 (mvpolyDef_159 p Φ) := by
      intro t
      simp only [AuxNs4987, map_one, one_mul]
    rw [h_step_21301] at h₁ h₂
    have hd : algebraMap (ZMod p) (aux_sym_7328 p) t₁ - algebraMap (ZMod p) (aux_sym_7328 p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => aux_sym_8036 ((algebraMap (ZMod p) (aux_sym_7328 p)).injective h)
    have h1 : π ∣ pderiv 1 (mvpolyDef_159 p Φ) := aux_lem_5578 hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (mvpolyDef_159 p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (aux_sym_7328 p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨h_step_54353, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : aux_sym_7328 p) ≠ 0 := aux_ne_zero_lem_727 ha (by omega)
    have h_step_44602 : (b : aux_sym_7328 p) ≠ 0 := aux_ne_zero_lem_727 hb (by omega)
    have h_step_28110 : IsRelPrime (pderiv 0 (mvpolyDef_159 p Φ)) (mvpolyDef_159 p Φ) := by
      refine of_prime_lem_96 fun π hπ h0 hF => ?_
      have e : C (b : aux_sym_7328 p) * (X 1 * pderiv 1 (mvpolyDef_159 p Φ)) =
          C (δ : aux_sym_7328 p) * mvpolyDef_159 p Φ - C (a : aux_sym_7328 p) * (X 0 * pderiv 0 (mvpolyDef_159 p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (mvpolyDef_159 p Φ) := aux_lem_5578 h_step_44602 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (of_mvpoly_prime_lem_13 (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have h_step_3600 : IsRelPrime (pderiv 1 (mvpolyDef_159 p Φ)) (mvpolyDef_159 p Φ) := by
      refine of_prime_lem_96 fun π hπ h1 hF => ?_
      have e : C (a : aux_sym_7328 p) * (X 0 * pderiv 0 (mvpolyDef_159 p Φ)) =
          C (δ : aux_sym_7328 p) * mvpolyDef_159 p Φ - C (b : aux_sym_7328 p) * (X 1 * pderiv 1 (mvpolyDef_159 p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (mvpolyDef_159 p Φ) := aux_lem_5578 haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine h_step_54353 (of_mvpoly_prime_lem_13 (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have h_step_17650 : AuxNs4987 p 1 0 Φ = pderiv 0 (mvpolyDef_159 p Φ) := by
      simp only [AuxNs4987, map_one, map_zero, one_mul, zero_mul, add_zero]
    have h_step_37047 : AuxNs4987 p 0 1 Φ = pderiv 1 (mvpolyDef_159 p Φ) := by
      simp only [AuxNs4987, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [h_step_17650]; exact h_step_28110
    · rw [h_step_17650]; exact mvpoly_lem_265 hiso 0
    · rw [h_step_37047]; exact h_step_3600
    · rw [h_step_37047]; exact mvpoly_lem_265 hiso 1
    · rw [h_step_17650, h_step_37047]
      exact of_prime_lem_96 hM

end aux_sym_5167.AuxNs191.aux_sym_9507
