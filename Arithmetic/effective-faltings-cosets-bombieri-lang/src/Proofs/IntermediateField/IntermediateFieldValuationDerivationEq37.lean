module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

open Polynomial IntermediateField

namespace aux_sym_5167.AuxNs288.AuxNs2543
namespace AuxNs4583

section Valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem eval_eq_of_poly_lem_16 {p : L[X]} {t : L} (ht : 1 < O.valuation t)
    (hc : ∀ k, O.valuation (p.coeff k) ≤ 1) (hl : O.valuation p.leadingCoeff = 1) :
    O.valuation (p.eval t) = O.valuation t ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlt : O.valuation (∑ k ∈ Finset.range p.natDegree, p.coeff k * t ^ k) <
      O.valuation t ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one ht))) ?_
    intro k hk
    rw [Valuation.map_mul, Valuation.map_pow]
    calc O.valuation (p.coeff k) * O.valuation t ^ k ≤ 1 * O.valuation t ^ k := by
          gcongr; exact hc k
      _ = O.valuation t ^ k := one_mul _
      _ < O.valuation t ^ p.natDegree := pow_lt_pow_right₀ ht (Finset.mem_range.mp hk)
  have htop :
      O.valuation (p.coeff p.natDegree * t ^ p.natDegree) = O.valuation t ^ p.natDegree := by
    rw [Valuation.map_mul, Valuation.map_pow, ← leadingCoeff, hl, one_mul]
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [htop]; exact hlt), htop]

theorem eval_le_of_poly_coeff_lem_3 {p : L[X]} {t : L} {n : ℕ} (ht : 1 ≤ O.valuation t)
    (hc : ∀ k, O.valuation (p.coeff k) ≤ 1) (hn : p.natDegree ≤ n) :
    O.valuation (p.eval t) ≤ O.valuation t ^ n := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  calc O.valuation (p.coeff k) * O.valuation t ^ k ≤ 1 * O.valuation t ^ k := by
        gcongr; exact hc k
    _ = O.valuation t ^ k := one_mul _
    _ ≤ O.valuation t ^ n := pow_le_pow_right₀ ht (by have := Finset.mem_range.mp hk; omega)

theorem eval_le_of_coeff_lem {p : L[X]} {t : L} (ht : O.valuation t ≤ 1)
    (hc : ∀ k, O.valuation (p.coeff k) ≤ 1) : O.valuation (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_one' (hc k) (pow_le_one' ht k)

variable [CharZero L]

theorem aux_eq_lem_3385 (hQ : ∀ q : ℚ, (q : L) ∈ O) {q : ℚ} (hq : q ≠ 0) :
    O.valuation (q : L) = 1 := by
  have h1 : O.valuation (q : L) * O.valuation ((q : L)⁻¹) = 1 := by
    rw [← Valuation.map_mul, mul_inv_cancel₀ (by exact_mod_cast hq), Valuation.map_one]
  have h2 : O.valuation ((q : L)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hQ q⁻¹)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (hQ q)) ?_
  calc 1 = O.valuation (q : L) * O.valuation ((q : L)⁻¹) := h1.symm
    _ ≤ O.valuation (q : L) * 1 := by gcongr
    _ = O.valuation (q : L) := mul_one _

theorem poly_aeval_eq_lem_18 (hQ : ∀ q : ℚ, (q : L) ∈ O) {x : L} (hx : 1 < O.valuation x)
    {p : ℚ[X]} (hp : p ≠ 0) : O.valuation (aeval x p) = O.valuation x ^ p.natDegree := by
  rw [aeval_def, eval₂_eq_eval_map]
  rw [eval_eq_of_poly_lem_16 O hx, natDegree_map]
  · intro k
    rw [coeff_map, eq_ratCast]
    exact (O.valuation_le_one_iff _).2 (hQ _)
  · rw [leadingCoeff_map, eq_ratCast]
    exact aux_eq_lem_3385 O hQ (leadingCoeff_ne_zero.2 hp)

theorem aux_eq_lem_6292 (x y : L) (H : aux_sym_3199) :
    aevalAeval x y H = (H.map (aeval x).toRingHom).eval y := by
  have : ((aevalAeval x y : aux_sym_3199 →ₐ[ℚ] L) : aux_sym_3199 →+* L) =
      (evalRingHom y).comp (mapRingHom (aeval x).toRingHom) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  exact congrArg (fun f : aux_sym_3199 →+* L => f H) this

end Valuation

theorem aux_lem_24376 : ∃ (O : ValuationSubring (AlgebraicClosure (RatFunc ℚ)))
    (x : AlgebraicClosure (RatFunc ℚ)),
    (∀ q : ℚ, (q : AlgebraicClosure (RatFunc ℚ)) ∈ O) ∧ x ∉ O := by
  let ψ : ℚ[X] →+* AlgebraicClosure (RatFunc ℚ) :=
    (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).comp (algebraMap ℚ[X] (RatFunc ℚ))
  have hψ : Function.Injective ψ :=
    (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).injective.comp
      (RatFunc.algebraMap_injective ℚ)
  let t : ψ.range := ⟨ψ X, X, rfl⟩
  have hI : Ideal.span {t} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro ht
    obtain ⟨⟨_, p, rfl⟩, hp⟩ := ht.exists_left_inv
    have h1 : ψ (p * X) = ψ 1 := by
      rw [map_mul, map_one]
      exact congrArg Subtype.val hp
    have h2 : p * X = 1 := hψ h1
    exact not_isUnit_X ⟨⟨X, p, by rw [mul_comm]; exact h2, h2⟩, rfl⟩
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_step_54353 : ψ X ≠ 0 := (map_ne_zero_iff ψ hψ).2 X_ne_zero
  refine ⟨B, (ψ X)⁻¹, fun q => ?_, ?_⟩
  · have e : ψ (C q) = q := eq_ratCast (ψ.comp C) q
    exact e ▸ hAB ⟨C q, rfl⟩
  · have h : ψ X ∈ B.nonunits := hIB ⟨t, Ideal.mem_span_singleton_self t, rfl⟩
    rw [← inv_inv (ψ X)] at h
    exact (B.inv_mem_nonunits_iff.mp h).resolve_left (inv_ne_zero h_step_54353)

section aux_sym_5890
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

theorem poly_coeff_eq_zero_lem_4 (hS : AuxNs46) {G A : aux_sym_3199} (hG : G.Monic) (hs : auxDef_101 G)
    (hA : auxDef_163 G A) (O : ValuationSubring L) (x : L) (hQ : ∀ q : ℚ, (q : L) ∈ O)
    (hx : x ∉ O) : A.coeff (G.natDegree - 1) = 0 := by
  classical
  have hvx : 1 < O.valuation x := by
    rw [← not_le, O.valuation_le_one_iff]; exact hx
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG hs
  set φ : ℚ[X] →+* L := (aeval x).toRingHom
  set g := G.map φ with hg
  have hgm : g.Monic := hG.map φ
  have hgd : g.natDegree = G.natDegree := hG.natDegree_map φ
  have hw' : φ w ≠ 0 := by
    intro h
    have := poly_aeval_eq_lem_18 O hQ hvx hw
    rw [show aeval x w = φ w from rfl, h, Valuation.map_zero] at this
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hvx)) this.symm
  have hsep : g.Separable := by
    rw [Polynomial.separable_def]
    refine ⟨C (φ w)⁻¹ * p.map φ, C (φ w)⁻¹ * q.map φ, ?_⟩
    have := congrArg (Polynomial.map φ) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
    rw [← derivative_map] at this
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ hw', C_1]
  have hnd : g.roots.Nodup := nodup_roots hsep
  set s := g.roots.toFinset with h_step_18713
  have hs1 : s.val = g.roots := Multiset.dedup_eq_self.2 hnd
  have h_step_8216 : Lagrange.nodal s id = g := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs1]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgm IsAlgClosed.card_roots_eq_natDegree
  have hcard : s.card = G.natDegree := by
    rw [h_step_18713, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hgd]
  have aux_sym_8921 : (A.map φ).degree < s.card := by
    rw [hcard]
    refine (degree_map_le).trans_lt ((degree_le_natDegree).trans_lt ?_)
    exact_mod_cast hA.1
  have hsum := Lagrange.coeff_eq_sum (Set.injOn_id (s : Set L)) aux_sym_8921
  rw [hcard, coeff_map] at hsum
  have aux_sym_8200 : ∀ i ∈ s, ∏ j ∈ s.erase i, (id i - id j) = (derivative g).eval i := by
    intro i hi
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hi
    rw [Lagrange.eval_nodal] at h
    rw [← h_step_8216]
    exact h.symm
  have hlt : O.valuation (x * φ (A.coeff (G.natDegree - 1))) < 1 := by
    rw [hsum, Finset.mul_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [aux_sym_8200 i hi, ← mul_div_assoc]
    have aux_sym_5102 : aevalAeval x i G = 0 := by
      rw [aux_eq_lem_6292]
      have : i ∈ g.roots := Multiset.mem_toFinset.mp hi
      exact (mem_roots hgm.ne_zero).mp this
    have := hA.2 L O x i hQ hx aux_sym_5102
    rw [aux_eq_lem_6292, aux_eq_lem_6292] at this
    rw [hg, derivative_map]
    exact this
  by_contra hc
  have h1 := poly_aeval_eq_lem_18 O hQ hvx hc
  rw [Valuation.map_mul, show φ (A.coeff (G.natDegree - 1)) = aeval x (A.coeff (G.natDegree - 1))
    from rfl, h1, ← pow_succ'] at hlt
  exact absurd hlt (not_lt.2 (one_le_pow₀ hvx.le))

end aux_sym_5890

theorem poly_coeff_eq_zero_lem_5 (hS : AuxNs46) {G A : aux_sym_3199} (hG : G.Monic) (hs : auxDef_101 G)
    (hA : auxDef_163 G A) : A.coeff (G.natDegree - 1) = 0 := by
  obtain ⟨O, x, hQ, hx⟩ := aux_lem_24376
  exact poly_coeff_eq_zero_lem_4 hS hG hs hA O x hQ hx



section AuxNs1909
variable {M : Type} [Field M] [CharZero M]

theorem aux_ne_zero_lem_687 (P : AuxNs1909 M) {g : aux_sym_3199} (hg : g ≠ 0) : P.aux_sym_262 g ≠ 0 := by
  let ι : aux_sym_3199 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := 
    aevalAeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)
  let κ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] aux_sym_3199 := MvPolynomial.aeval ![C X, X]
  have h_step_13970 : κ.comp ι = AlgHom.id ℚ aux_sym_3199 :=
    Polynomial.algHom_ext' (by ext; simp [ι, κ]) (by simp [ι, κ])
  have aux_sym_398 : (MvPolynomial.aeval ![P.x, P.y]).comp ι = aevalAeval P.x P.y :=
    Polynomial.algHom_ext' (by ext; simp [ι]) (by simp [ι])
  intro h
  apply hg
  have h1 : MvPolynomial.aeval ![P.x, P.y] (ι g) =
      MvPolynomial.aeval ![P.x, P.y] (0 : MvPolynomial (Fin 2) ℚ) := by
    rw [map_zero, ← AlgHom.comp_apply, aux_sym_398]
    exact h
  have h2 : ι g = 0 := P.independent h1
  have h3 := congrArg κ h2
  rwa [← AlgHom.comp_apply, h_step_13970, map_zero] at h3

theorem aux_eq_lem_3166 (P : AuxNs1909 M) (g : aux_sym_3199) : P.D₂ (P.aux_sym_262 g) = P.aux_sym_262 (derivative g) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [AuxNs1909.aux_sym_262, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a =>
    have h0 : P.D₂ (aeval P.x a) = 0 := by
      rw [Derivation.map_aeval, P.dual.2.2.1, smul_zero]
    simp only [AuxNs1909.aux_sym_262, aux_eq_lem_6292, derivative_monomial, Polynomial.map_monomial,
      eval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, P.dual.2.2.2, h0]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_zero, add_zero, mul_one]
    ring

theorem aux_ne_zero_lem_187 (P : AuxNs1909 M) (O : ValuationSubring M) (hO : O ≠ ⊤)
    (hmem : ∀ g : aux_sym_3199, O.valuation (P.aux_sym_262 g) ≤ 1) :
    ∃ m : aux_sym_3199, m ≠ 0 ∧ O.valuation (P.aux_sym_262 m) < 1 := by
  by_contra aux_sym_8036
  simp only [not_exists, not_and, not_lt] at aux_sym_8036
  apply hO
  have hK : ∀ k ∈ ℚ⟮P.x, P.y⟯, k ∈ O := by
    intro k hk
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hk
    have hle : Algebra.adjoin ℚ {P.x, P.y} ≤ (aevalAeval P.x P.y : aux_sym_3199 →ₐ[ℚ] M).range := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact ⟨C X, by simp⟩
      · exact ⟨X, by simp⟩
    obtain ⟨g, rfl⟩ := hle hr
    obtain ⟨h, rfl⟩ := hle hs
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · have h1 : O.valuation (aevalAeval P.x P.y h) = 1 := le_antisymm (hmem h) (aux_sym_8036 h h0)
      rw [← O.valuation_le_one_iff, Valuation.map_div]
      change O.valuation (aevalAeval P.x P.y g) / O.valuation (aevalAeval P.x P.y h) ≤ 1
      rw [h1, div_one]
      exact hmem g
  refine eq_top_iff.2 fun z _ => ?_
  by_contra hz
  have h_step_27208 : 1 < O.valuation z := by
    rw [← not_le, O.valuation_le_one_iff]
    exact hz
  have hint : IsIntegral ℚ⟮P.x, P.y⟯ z := (P.aux_sym_4310 z).isIntegral
  have aux_sym_6094 := (minpoly.monic hint).map (algebraMap ℚ⟮P.x, P.y⟯ M)
  have h0 : ((minpoly ℚ⟮P.x, P.y⟯ z).map (algebraMap ℚ⟮P.x, P.y⟯ M)).eval z = 0 := by
    rw [eval_map_algebraMap, minpoly.aeval]
  have := eval_eq_of_poly_lem_16 O h_step_27208 (fun k => ?_) (by rw [aux_sym_6094.leadingCoeff, Valuation.map_one])
  · rw [h0, Valuation.map_zero] at this
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h_step_27208)) this.symm
  · rw [coeff_map, IntermediateField.algebraMap_apply]
    exact (O.valuation_le_one_iff _).2 (hK _ (SetLike.coe_mem _))

end AuxNs1909

theorem aux_lem_7179 (hS : AuxNs46) : polyDef_97 := by
  intro M _ _ P O G A hG hs hA hO hx h_step_22868
  have hx1 : O.valuation P.x = 1 := by simpa using hx X X_ne_zero
  have h_step_36023 : ∀ (g : aux_sym_3199) k, O.valuation ((g.map (aeval P.x).toRingHom).coeff k) ≤ 1 := by
    intro g k
    rw [coeff_map]
    rcases eq_or_ne (g.coeff k) 0 with h | h
    · rw [h, map_zero, Valuation.map_zero]
      exact zero_le
    · exact (hx _ h).le
  have aux_sym_875 : ∀ g : aux_sym_3199, P.aux_sym_262 g = (g.map (aeval P.x).toRingHom).eval P.y := fun g =>
    aux_eq_lem_6292 _ _ g
  have hx0 : P.x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hx1
    exact zero_ne_one hx1
  have h_step_4656 : ∀ g : aux_sym_3199, P.aux_sym_211 P.x (P.aux_sym_262 g) = P.aux_sym_262 (derivative g) := by
    intro g
    rw [AuxNs1909.aux_sym_211, P.dual.1, P.dual.2.2.1, aux_eq_lem_3166]
    ring
  by_cases hy : P.y ∈ O
  · have hmem : ∀ g : aux_sym_3199, O.valuation (P.aux_sym_262 g) ≤ 1 := fun g => by
      rw [aux_sym_875]
      exact eval_le_of_coeff_lem O ((O.valuation_le_one_iff _).2 hy) (h_step_36023 g)
    have aux_sym_4939 : O.valuation (P.aux_sym_262 G) = 1 := le_antisymm (hmem G) h_step_22868
    obtain ⟨m₀, hm₀, hv₀⟩ := aux_ne_zero_lem_187 P O hO hmem
    have hex : ∃ n : ℕ, ∃ m : aux_sym_3199, m ≠ 0 ∧ m.natDegree = n ∧ O.valuation (P.aux_sym_262 m) < 1 :=
      ⟨_, m₀, hm₀, rfl, hv₀⟩
    classical
    obtain ⟨m, hm0, h_step_23904, h_step_27897⟩ := Nat.find_spec hex
    have aux_sym_2099 : ∀ m' : aux_sym_3199, m' ≠ 0 → m'.natDegree < m.natDegree → O.valuation (P.aux_sym_262 m') = 1 := by
      intro m' h0 hlt
      refine le_antisymm (hmem m') (not_lt.1 fun h => ?_)
      exact Nat.find_min hex (h_step_23904 ▸ hlt) ⟨m', h0, rfl, h⟩
    have h_step_14490 : m.natDegree ≠ 0 := by
      intro h
      have hc : m.coeff 0 ≠ 0 := by
        rw [← h]
        exact leadingCoeff_ne_zero.2 hm0
      have hfm : P.aux_sym_262 m = aeval P.x (m.coeff 0) := by
        rw [AuxNs1909.aux_sym_262]
        conv_lhs => rw [eq_C_of_natDegree_eq_zero h]
        exact aevalAeval_C _ _ _
      rw [hfm, hx _ hc] at h_step_27897
      exact lt_irrefl _ h_step_27897
    set m' := derivative m with hm'
    have h_step_12747 : m' ≠ 0 := fun h => h_step_14490 (derivative_eq_zero.1 h)
    have h_step_18440 : O.valuation (P.aux_sym_262 m') = 1 := aux_sym_2099 m' h_step_12747 (natDegree_derivative_lt h_step_14490)
    have h_step_50034 : P.aux_sym_262 m ≠ 0 := aux_ne_zero_lem_687 P hm0
    have h_step_22788 : P.aux_sym_262 m' ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h_step_18440
      exact zero_ne_one h_step_18440
    have h_step_41509 : P.aux_sym_262 G ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at aux_sym_4939
      exact zero_ne_one aux_sym_4939
    refine ⟨1, fun _ => P.x * P.aux_sym_262 m * P.aux_sym_262 A / (P.aux_sym_262 G * P.aux_sym_262 m'), fun _ => P.x,
      fun _ => P.aux_sym_262 m, fun _ => ?_, ?_⟩
    · rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hx1, aux_sym_4939,
        h_step_18440, one_mul, one_mul, div_one]
      calc O.valuation (P.aux_sym_262 m) * O.valuation (P.aux_sym_262 A) ≤ O.valuation (P.aux_sym_262 m) * 1 := by
            gcongr
            exact hmem A
        _ = O.valuation (P.aux_sym_262 m) := mul_one _
        _ < 1 := h_step_27897
    · rw [Fin.sum_univ_one, h_step_4656, ← hm']
      field_simp
  · have hvy : 1 < O.valuation P.y := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hy
    have h_step_17562 : O.valuation P.y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hvy)
    have hy0 : P.y ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h_step_17562
      exact h_step_17562 rfl
    have h_step_54278 : O.valuation (P.aux_sym_262 G) = O.valuation P.y ^ G.natDegree := by
      rw [aux_sym_875, eval_eq_of_poly_lem_16 O hvy (h_step_36023 G)
        (by rw [(hG.map _).leadingCoeff, Valuation.map_one]), hG.natDegree_map]
    have h_step_41509 : P.aux_sym_262 G ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h_step_54278
      exact pow_ne_zero _ h_step_17562 h_step_54278.symm
    rcases eq_or_ne A 0 with rfl | h_step_37854
    · refine ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun i => i.elim0, ?_⟩
      simp [AuxNs1909.aux_sym_262]
    have hc := poly_coeff_eq_zero_lem_5 hS hG hs hA
    have aux_sym_8921 : A.natDegree + 2 ≤ G.natDegree := by
      have h1 := hA.1
      have h2 : A.natDegree ≠ G.natDegree - 1 := by
        intro h
        apply h_step_37854
        rw [← leadingCoeff_eq_zero, leadingCoeff, h]
        exact hc
      omega
    have hAv : O.valuation (P.aux_sym_262 A) ≤ O.valuation P.y ^ (G.natDegree - 2) := by
      rw [aux_sym_875]
      exact eval_le_of_poly_coeff_lem_3 O hvy.le (h_step_36023 A) (natDegree_map_le.trans (by omega))
    refine ⟨1, fun _ => P.x * P.y * P.aux_sym_262 A / P.aux_sym_262 G, fun _ => P.x, fun _ => P.y, fun _ => ?_, ?_⟩
    · rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, hx1, one_mul, h_step_54278,
        div_lt_one₀ (zero_lt_iff.2 (pow_ne_zero _ h_step_17562))]
      calc O.valuation P.y * O.valuation (P.aux_sym_262 A) ≤
            O.valuation P.y * O.valuation P.y ^ (G.natDegree - 2) := by gcongr
        _ = O.valuation P.y ^ (G.natDegree - 1) := by
            rw [← pow_succ']
            congr 1
            omega
        _ < O.valuation P.y ^ G.natDegree := pow_lt_pow_right₀ hvy (by omega)
    · have hj : P.aux_sym_211 P.x P.y = 1 := by
        rw [AuxNs1909.aux_sym_211, P.dual.1, P.dual.2.1, P.dual.2.2.1, P.dual.2.2.2]
        ring
      rw [Fin.sum_univ_one, hj]
      field_simp

end AuxNs4583

theorem aux_sym_4467 : AuxNs4583 := AuxNs4583.aux_lem_7179

end aux_sym_5167.AuxNs288.AuxNs2543
