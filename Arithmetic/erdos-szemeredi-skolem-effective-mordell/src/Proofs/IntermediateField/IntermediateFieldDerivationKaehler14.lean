import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6139

open Polynomial Polynomial.Bivariate

def aux_sym_3391 {k : Type} [Field k] (g : k[X][X]) : k[X][X] := swap (derivative (swap g))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma eq_of_poly_lem_262 (a b : k[X][X]) : aux_sym_3391 (a + b) = aux_sym_3391 a + aux_sym_3391 b := by
  simp only [aux_sym_3391, map_add]

lemma eq_of_poly_lem_210 (a b : k[X][X]) : aux_sym_3391 (a * b) = a * aux_sym_3391 b + aux_sym_3391 a * b := by
  simp only [aux_sym_3391, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

lemma aeval_lem_11 (g : k[X][X]) (h : k[X]) :
    derivative (aeval g h) = aeval g (derivative h) * derivative g := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Polynomial.algebraMap_apply, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_pow, map_mul, map_natCast]
    ring

lemma aeval_eq_of_poly_lem_24 (g : k[X][X]) (h : k[X]) : aux_sym_3391 (aeval g h) = aeval g (derivative h) * aux_sym_3391 g := by
  simp only [aux_sym_3391, ← Polynomial.aeval_algHom_apply, aeval_lem_11, map_mul, swap_swap_apply]

lemma aeval_eq_of_poly_lem_37 (t x : K) (n : ℕ) (p : k[X]) :
    aevalAeval t x (monomial n p) = aeval t p * x ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

lemma eq_of_poly_lem_146 (n : ℕ) (p : k[X]) : aux_sym_3391 (monomial n p) = monomial n (derivative p) := by
  simp only [aux_sym_3391, swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, swap_map_C, swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

lemma kaehler_of_poly_lem (t x : K) (g : k[X][X]) :
    KaehlerDifferential.D k K (aevalAeval t x g) =
      aevalAeval t x (derivative g) • KaehlerDifferential.D k K x +
        aevalAeval t x (aux_sym_3391 g) • KaehlerDifferential.D k K t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eq_of_poly_lem_262, hp, hq, add_smul]
    abel
  | monomial n p =>
    rw [aeval_eq_of_poly_lem_37, eq_of_poly_lem_146, aeval_eq_of_poly_lem_37, derivative_monomial,
      aeval_eq_of_poly_lem_37, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul K]
    rw [mul_assoc (aeval t p), mul_comm (x ^ n)]

end AuxNs6139

namespace AuxNs6139

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma aux_mem_lem_110 (t x : K) (g : k[X][X]) :
    aevalAeval t x g ∈ Algebra.adjoin k ({t, x} : Set K) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [aeval_eq_of_poly_lem_37]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton k t)

lemma aux_lem_21468 (t x a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) :
    ∃ g : k[X][X], aevalAeval t x g = a := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨C (Polynomial.X : k[X]), aevalAeval_X _ _⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨Polynomial.X, by rw [aevalAeval_Y, hy]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g + h, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g * h, map_mul _ _ _⟩

lemma aux_lem_3985 (t x : K) (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (ht : t ∈ W) (hx : x ∈ W) (a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) : a ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ht
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hx
  | algebraMap c => exact hW c
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

lemma aux_sym_5582 (t x : K) (W : ValuationSubring K)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K)) :
    IntermediateField.adjoin k⟮t⟯ {x} = ⊤ := by
  set E := IntermediateField.adjoin k⟮t⟯ {x}
  have hA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), a ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have := E.algebraMap_mem (AdjoinSimple.gen k y)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · rw [Set.mem_singleton_iff] at hy
        exact hy ▸ IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hW : ∀ y ∈ W, y ∈ E := by
    intro y hy
    obtain ⟨u, hu, aux_sym_6589, huy⟩ := hloc y hy
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at aux_sym_6589
    have : y = u * y / u := by field_simp
    rw [this]
    exact div_mem (hA _ huy) (hA _ hu)
  rw [eq_top_iff]
  intro y _
  rcases W.mem_or_inv_mem y with h | h
  · exact hW y h
  · simpa using inv_mem (hW _ h)

end AuxNs6139

namespace AuxNs6139

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma low (t x : K) (aux_sym_6778 : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (htop : IntermediateField.adjoin k⟮t⟯ {x} = ⊤) (r : k[X][X])
    (hr : r.natDegree < Module.finrank k⟮t⟯ K) (h0 : aevalAeval t x r = 0) : r = 0 := by
  set ρ : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hρ : ∀ a, algebraMap k⟮t⟯ K (ρ a) = aeval t a := fun a => by
    simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra aux_sym_8036
    apply aux_sym_6778
    exact ⟨a, aux_sym_8036, by rw [← hρ, ha, map_zero]⟩
  have heval : ∀ r : k[X][X], aeval x (r.map ρ) = aevalAeval t x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
    | monomial n p => rw [Polynomial.map_monomial, aeval_monomial, aeval_eq_of_poly_lem_37, hρ]
  have hint : IsIntegral k⟮t⟯ x := IsIntegral.of_finite _ _
  have aux_sym_8921 : (minpoly k⟮t⟯ x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  apply Polynomial.map_injective ρ hinj
  rw [Polynomial.map_zero]
  by_contra aux_sym_8036
  have h1 := minpoly.degree_le_of_ne_zero k⟮t⟯ x aux_sym_8036 (by rw [heval, h0])
  have h2 := Polynomial.natDegree_le_natDegree h1
  have h3 : (r.map ρ).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
  omega

lemma aux_decl_255 (t x : K) (f : k[X][X]) (h_step_16576 : f.Monic) (aux_sym_706 : aevalAeval t x f = 0) (hf1 : f ≠ 1)
    (aux_sym_8976 : ∀ r : k[X][X], r.natDegree < f.natDegree → aevalAeval t x r = 0 → r = 0)
    (e : k[X][X]) (he : aevalAeval t x e = 0) : ∃ q, e = f * q := by
  refine ⟨e /ₘ f, ?_⟩
  have hsum := modByMonic_add_div e f
  have hm : e %ₘ f = 0 := by
    refine aux_sym_8976 _ (natDegree_modByMonic_lt e h_step_16576 hf1) ?_
    have h := congrArg (aevalAeval t x) hsum
    rwa [map_add, map_mul, he, aux_sym_706, zero_mul, add_zero] at h
  rw [hm, zero_add] at hsum
  exact hsum.symm

end AuxNs6139

namespace AuxNs6139

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma aux_lem_163 [PerfectField k] (t x : K) (W : ValuationSubring K) (f : k[X][X])
    (hW : ∀ c : k, algebraMap k K c ∈ W) (ht : t ∈ W) (hx : x ∈ W)
    (aux_sym_706 : aevalAeval t x f = 0)
    (aux_sym_5181 : ∀ e, aevalAeval t x e = 0 → ∃ q, e = f * q)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K))
    [IsDiscreteValuationRing W]
    (hball : ∀ τ : K, (∀ g, g ∈ aux_decl_65 k W τ ↔ W.valuation g ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (aux_sym_5167.AuxNs2369.Quot (aux_decl_65 k W 1) (aux_decl_65 k W τ))))
    (hF : W.valuation (aevalAeval t x (derivative f)) < 1)
    (hG : W.valuation (aevalAeval t x (aux_sym_3391 f)) < 1) : False := by
  classical
  set φ := aevalAeval (R := k) t x with hφ
  have h_step_28984 : ∀ g, φ g ∈ W := fun g => aux_lem_3985 t x W hW ht hx _ (aux_mem_lem_110 t x g)
  let h_step_9609 : k[X][X] →+* W := φ.toRingHom.codRestrict W.toSubring (fun g => h_step_28984 g)
  let ψ : k[X][X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp h_step_9609
  have h_step_43690 : ∀ g, ψ g = 0 ↔ W.valuation (φ g) < 1 := by
    intro g
    exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let δ : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W → k[X][X] →
      IsLocalRing.ResidueField W := fun α β g => α * ψ (aux_sym_3391 g) + β * ψ (derivative g)
  have h_step_5784 : ∀ α β a b, δ α β (a * b) = ψ a * δ α β b + ψ b * δ α β a := by
    intro α β a b
    simp only [δ, eq_of_poly_lem_210, derivative_mul, map_add, map_mul]
    ring
  have h_step_55829 : ∀ α β a b, δ α β (a - b) = δ α β a - δ α β b := by
    intro α β a b
    simp only [δ, aux_sym_3391, map_sub]
    ring
  have h_step_43716 : ∀ α β g (p : k[X]), δ α β (aeval g p) = ψ (aeval g (derivative p)) * δ α β g := by
    intro α β g p
    simp only [δ, aeval_eq_of_poly_lem_24, aeval_lem_11, map_mul]
    ring
  have h_step_26526 : ∀ α β, δ α β f = 0 := by
    intro α β
    simp only [δ]
    rw [(h_step_43690 _).2 hG, (h_step_43690 _).2 hF]
    ring
  have h_step_9358 : ψ f = 0 := (h_step_43690 f).2 (by rw [aux_sym_706, map_zero]; exact zero_lt_one)
  have h_step_4565 : ∀ α β e, φ e = 0 → δ α β e = 0 := by
    intro α β e he
    obtain ⟨q, rfl⟩ := aux_sym_5181 e he
    rw [h_step_5784, h_step_26526, h_step_9358]
    ring
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨u, hu, huv, h_step_6086⟩ := hloc (ϖ : K) ϖ.2
  obtain ⟨π, hπ⟩ := aux_lem_21468 t x _ h_step_6086
  have h_step_41661 : u ∈ W := aux_lem_3985 t x W hW ht hx u hu
  have h_step_55290 : IsUnit (⟨u, h_step_41661⟩ : W) := (W.valuation_eq_one_iff _).2 huv
  have h_step_40188 : Irreducible (h_step_9609 π) := by
    have : h_step_9609 π = ⟨u, h_step_41661⟩ * ϖ := Subtype.ext hπ
    rw [this]
    exact (irreducible_isUnit_mul h_step_55290).2 hϖ
  have h_step_27534 : ψ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_step_40188.not_isUnit)
  have h_step_32222 : ∀ α β, δ α β π = 0 → ∀ e, ψ e = 0 → δ α β e = 0 := by
    intro α β aux_sym_5293 e he
    have hmem : h_step_9609 e ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 he
    rw [h_step_40188.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨v, aux_sym_6589, h_step_51869, hvw⟩ := hloc (w : K) w.2
    obtain ⟨ũ, h_step_16547⟩ := aux_lem_21468 t x v aux_sym_6589
    obtain ⟨ã, h_step_10049⟩ := aux_lem_21468 t x _ hvw
    have h_step_5970 : φ (ũ * e - π * ã) = 0 := by
      have hw' : (w : K) * φ π = φ e := congrArg Subtype.val hw
      rw [map_sub, map_mul, map_mul, h_step_16547, h_step_10049, ← hw']
      ring
    have h1 := h_step_4565 α β _ h_step_5970
    rw [h_step_55829, h_step_5784, h_step_5784, he, h_step_27534, aux_sym_5293] at h1
    have aux_sym_8036 : ψ ũ ≠ 0 := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff _).2 ?_)
      show W.valuation (φ ũ) = 1
      rw [h_step_16547]
      exact h_step_51869
    have h2 : ψ ũ * δ α β e = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h2).resolve_left aux_sym_8036
  let _ : Algebra k (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap k k[X][X])).toAlgebra
  have h_step_43614 : ∀ g (p : k[X]), ψ (aeval g p) = aeval (ψ g) p := by
    intro g p
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have halg : ∀ g, IsAlgebraic k (ψ g) := by
    intro g
    set τ := φ π
    have h_step_31128 : τ ≠ 0 := fun h => h_step_40188.ne_zero (Subtype.ext h)
    have hτ1 : W.valuation τ < 1 := (h_step_43690 π).1 h_step_27534
    obtain ⟨hb1, -⟩ := hball 1
    obtain ⟨h_step_30054, hfd⟩ := hball τ
    have := hfd h_step_31128
    have hmem : ∀ p : k[X], aeval (φ g) p ∈ aux_decl_65 k W 1 := by
      intro p
      rw [hb1, map_one, aeval_algHom_apply]
      exact (W.valuation_le_one_iff _).2 (h_step_28984 _)
    let L : k[X] →ₗ[k] aux_sym_5167.AuxNs2369.Quot (aux_decl_65 k W 1) (aux_decl_65 k W τ) :=
      ((aux_decl_65 k W τ).submoduleOf (aux_decl_65 k W 1)).mkQ ∘ₗ
        LinearMap.codRestrict (aux_decl_65 k W 1) (aeval (φ g)).toLinearMap hmem
    have hL : ¬ Function.Injective L := by
      intro hinj
      have := Module.Finite.of_injective L hinj
      have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
      exact not_finite ℕ
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨p, hp, hp0⟩ := hL
    refine ⟨p, hp0, ?_⟩
    rw [← h_step_43614, h_step_43690, ← aeval_algHom_apply]
    have aux_sym_7472 : aeval (φ g) p ∈ aux_decl_65 k W τ :=
      (Submodule.Quotient.mk_eq_zero _ (x := (⟨aeval (φ g) p, hmem p⟩ : aux_decl_65 k W 1))).1 hp
    exact lt_of_le_of_lt ((h_step_30054 _).1 aux_sym_7472) hτ1
  have hsep : ∀ α β, δ α β π = 0 → ∀ g, δ α β g = 0 := by
    intro α β aux_sym_5293 g
    have hint := (halg g).isIntegral
    have hps : (minpoly k (ψ g)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hp0 : ψ (aeval g (minpoly k (ψ g))) = 0 := by
      rw [h_step_43614]
      exact minpoly.aeval k _
    have h1 := h_step_32222 α β aux_sym_5293 _ hp0
    rw [h_step_43716, h_step_43614] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hps.aeval_derivative_ne_zero (minpoly.aeval k _))
  have hCX : ∀ α β, δ α β (C Polynomial.X) = α := by
    intro α β
    simp [δ, aux_sym_3391, swap_X]
  have hX : ∀ α β, δ α β Polynomial.X = β := by
    intro α β
    simp [δ, aux_sym_3391, swap_Y]
  have h1 : δ (ψ (derivative π)) (-ψ (aux_sym_3391 π)) π = 0 := by
    simp only [δ]
    ring
  have hb : ψ (aux_sym_3391 π) = 0 := by
    have := hsep _ _ h1 Polynomial.X
    rw [hX] at this
    exact neg_eq_zero.1 this
  have h2 : δ 1 0 π = 0 := by
    simp only [δ]
    rw [hb]
    ring
  have h3 := hsep 1 0 h2 (C Polynomial.X)
  rw [hCX] at h3
  exact one_ne_zero h3

end AuxNs6139

theorem AuxNs6139 : auxDef_1930 := by
  intro h_step_7988 hPl k K _ _ _ _ h_step_28077 t x W f aux_sym_1270 hW h_step_26790 hxW h_step_16576 aux_sym_8921 aux_sym_706 hloc s
  classical
  obtain ⟨hfin, -, hbij⟩ := h_step_7988 k K h_step_28077
  obtain ⟨-, -, -, h_step_29382⟩ := hPl k K h_step_28077
  obtain ⟨h_step_14422, hball⟩ := h_step_29382 W hW
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K := hfin t aux_sym_1270.1
  set F := Polynomial.aevalAeval t x (Polynomial.derivative f) with h_step_29193
  set G := Polynomial.aevalAeval t x (AuxNs6139.aux_sym_3391 f) with h_step_15761
  have hrel : F • KaehlerDifferential.D k K x + G • KaehlerDifferential.D k K t = 0 := by
    rw [← AuxNs6139.kaehler_of_poly_lem, aux_sym_706, map_zero]
  have h_step_21322 : KaehlerDifferential.D k K t ≠ 0 := by
    intro h
    have := (hbij t aux_sym_1270).1 (a₁ := 1) (a₂ := 0) (by simp [h])
    exact one_ne_zero this
  have h_step_25723 := AuxNs6139.aux_lem_3985 t x W hW h_step_26790 hxW
  have h_step_5656 : F ∈ W := h_step_25723 _ (AuxNs6139.aux_mem_lem_110 t x _)
  have h_step_18235 : G ∈ W := h_step_25723 _ (AuxNs6139.aux_mem_lem_110 t x _)
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at aux_sym_706
  have htop := AuxNs6139.aux_sym_5582 t x W hloc
  have aux_sym_5181 := AuxNs6139.aux_decl_255 t x f h_step_16576 aux_sym_706 hf1
    (fun r hr h0 => AuxNs6139.low t x aux_sym_1270.1 htop r (aux_sym_8921 ▸ hr) h0)
  have hsmooth : W ≠ ⊤ → ¬ (W.valuation F < 1 ∧ W.valuation G < 1) := by
    rintro aux_sym_8036 ⟨h1, h2⟩
    have := (h_step_14422 aux_sym_8036).1
    exact AuxNs6139.aux_lem_163 t x W f hW h_step_26790 hxW aux_sym_706 aux_sym_5181 hloc hball h1 h2
  have hz : W.valuation (0 : K) < 1 := by
    rw [map_zero]
    exact zero_lt_one
  constructor
  · intro hs
    by_cases h_step_40230 : W = ⊤
    · rw [h_step_40230]
      exact ValuationSubring.mem_top _
    have hF0 : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_smul, zero_add, smul_eq_zero] at hrel
      rcases hrel with h_step_41509 | hD
      · exact hsmooth h_step_40230 ⟨hF0 ▸ hz, h_step_41509 ▸ hz⟩
      · exact h_step_21322 hD
    let ω := F⁻¹ • KaehlerDifferential.D k K t
    let N : Submodule k Ω[K⁄k] :=
      { carrier := {z | ∃ w ∈ W, z = w • ω}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
        zero_mem' := ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨algebraMap k K c * a, mul_mem (hW c) ha, ?_⟩
          rw [← smul_smul, algebraMap_smul] }
    have h_step_27826 : ∀ w ∈ W, ∀ z ∈ N, w • z ∈ N := by
      rintro w hw _ ⟨a, ha, rfl⟩
      exact ⟨w * a, mul_mem hw ha, smul_smul _ _ _⟩
    have hDA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), KaehlerDifferential.D k K a ∈ N := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · refine ⟨F, h_step_5656, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hF0, one_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨-G, neg_mem h_step_18235, ?_⟩
          have h1 : F • KaehlerDifferential.D k K y = -(G • KaehlerDifferential.D k K t) :=
            eq_neg_of_add_eq_zero_left hrel
          calc KaehlerDifferential.D k K y
              = F⁻¹ • (F • KaehlerDifferential.D k K y) := by
                rw [smul_smul, inv_mul_cancel₀ hF0, one_smul]
            _ = -G • ω := by
                rw [h1, smul_neg, smul_smul, neg_smul, smul_smul, mul_comm]
      | algebraMap c => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb => simpa using N.add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [Derivation.leibniz]
        exact N.add_mem (h_step_27826 a (h_step_25723 a ha') _ hb) (h_step_27826 b (h_step_25723 b hb') _ ha)
    have h_step_5674 : ∀ u ∈ W, KaehlerDifferential.D k K u ∈ N := by
      intro u hu
      obtain ⟨a, ha, hav, hau⟩ := hloc u hu
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hav
      have hai : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hav, inv_one])
      have : KaehlerDifferential.D k K u = a⁻¹ • (KaehlerDifferential.D k K (a * u) -
          u • KaehlerDifferential.D k K a) := by
        rw [Derivation.leibniz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]
      exact h_step_27826 _ hai _ (N.sub_mem (hDA _ hau) (h_step_27826 u hu _ (hDA a ha)))
    have hle : submoduleDef_49 k (W : Set K) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, u, hu, rfl⟩
      exact h_step_27826 c hc _ (h_step_5674 u hu)
    obtain ⟨w, hw, h_step_52580⟩ := hle hs
    have h_step_12413 : s = w * F⁻¹ := (hbij t aux_sym_1270).1 (by simp only; rw [h_step_52580, smul_smul])
    rw [h_step_12413, mul_assoc, inv_mul_cancel₀ hF0, mul_one]
    exact hw
  · intro hsF
    by_cases h_step_40230 : W = ⊤
    · exact Submodule.subset_span ⟨s, by rw [h_step_40230]; exact ValuationSubring.mem_top _, t, h_step_26790, rfl⟩
    have hunit : ∀ z ∈ W, ¬ W.valuation z < 1 → z⁻¹ ∈ W ∧ z ≠ 0 := by
      intro z hz hlt
      have h1 : W.valuation z = 1 :=
        le_antisymm ((W.valuation_le_one_iff z).2 hz) (not_lt.1 hlt)
      refine ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), ?_⟩
      rintro rfl
      simp at h1
    by_cases h_step_53365 : W.valuation F < 1
    · obtain ⟨h_step_28050, h_step_41509⟩ := hunit G h_step_18235 (fun h => hsmooth h_step_40230 ⟨h_step_53365, h⟩)
      have h1 : G • KaehlerDifferential.D k K t = -(F • KaehlerDifferential.D k K x) :=
        eq_neg_of_add_eq_zero_right hrel
      refine Submodule.subset_span ⟨-(s * F * G⁻¹), neg_mem (mul_mem hsF h_step_28050), x, hxW, ?_⟩
      calc s • KaehlerDifferential.D k K t
          = (s * G⁻¹) • (G • KaehlerDifferential.D k K t) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ h_step_41509, mul_one]
        _ = _ := by
            rw [h1, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
    · obtain ⟨hFi, hF0⟩ := hunit F h_step_5656 h_step_53365
      refine Submodule.subset_span ⟨s * F * F⁻¹, mul_mem hsF hFi, t, h_step_26790, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hF0, mul_one]

end aux_sym_5167.AuxNs2369
