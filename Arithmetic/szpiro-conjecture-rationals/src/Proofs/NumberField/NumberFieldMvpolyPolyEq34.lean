module
public import Proofs.General.AuxLemmas67

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_5167.aux_sym_10678.Loc

open Polynomial NumberField aux_sym_5167.aux_sym_10678.Core

theorem alg_hom_eq_lem_177 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (aux_sym_3563 c t) = aux_sym_3563 c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [aux_sym_3563]) fun i => ?_
  cases i <;> simp [aux_sym_3563, eq_ratCast]

theorem mvpoly_lem_187 {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ aux_sym_4414 ν ζ φ δ → S) :
    (aux_sym_3563 c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (aux_sym_6542 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      aux_sym_3563 c (x ∘ aux_sym_6542) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [aux_sym_3563]) fun i => ?_
  cases i <;> simp [aux_sym_3563, aux_sym_6542]

theorem coeff_eval_eq_of_poly_lem_11 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def polyCoeffDef_6 {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : aux_sym_3093 ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure AuxNs2088 {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : AuxNs2220 B η ζ) (χ : B →+* R)
    (𝒞' : AuxNs2220 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  aux_sym_7331 : ∀ i, (𝒞.aux_sym_7331 i).map χ = (𝒞'.aux_sym_7331 i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  aux_sym_5344 : ∀ i x, (𝒞.aux_sym_5344 i).eval₂ χ x = (𝒞'.aux_sym_5344 i).eval₂ χ' x
  aux_sym_5578 : ∀ i x, (𝒞.aux_sym_5578 i).eval₂ χ x = (𝒞'.aux_sym_5578 i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : AuxNs2220 B η ζ} {χ : B →+* R} {𝒞' : AuxNs2220 B' η ζ} {χ' : B' →+* R}

def AuxNs2088.aux_sym_9828 (h : AuxNs2088 𝒞 χ 𝒞' χ') (S : 𝒞'.AuxNs4126 χ' A E) : 𝒞.AuxNs4126 χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  aux_sym_9828 := ⟨h.W.trans S.aux_sym_9828.1, fun i => (h.aux_sym_7331 i).trans (S.aux_sym_9828.2 i)⟩
  aux_sym_5344 := fun i a => (h.aux_sym_5344 i _).trans (S.aux_sym_5344 i a)

theorem AuxNs2088.aux_iff_lem_434 (h : AuxNs2088 𝒞 χ 𝒞' χ') (S : 𝒞'.AuxNs4126 χ' A E) (T : aux_sym_2427 R η ζ A E) :
    (h.aux_sym_9828 S).AuxNs1035 T ↔ S.AuxNs1035 T := by
  simp only [AuxNs2220.AuxNs4126.AuxNs1035, AuxNs2088.aux_sym_9828, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.aux_sym_5578]

theorem AuxNs2088.aux_iff_lem_112 (h : AuxNs2088 𝒞 χ 𝒞' χ') (S : 𝒞'.AuxNs4126 χ' A E) (k₂ : ℕ) :
    (h.aux_sym_9828 S).AuxStruct27 k₂ ↔ S.AuxStruct27 k₂ := by
  simp only [AuxNs2220.AuxNs4126.AuxStruct27, AuxNs2088.aux_sym_9828, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem alg_hom_eval_eq_of_mvpoly_lem_6 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (aux_sym_3563 c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (aux_sym_3563 c fun l => (t l : L)) x := by
  rw [eval₂_map, alg_hom_eq_lem_177]

theorem eq_of_number_field_mvpoly_lem {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((aux_sym_3563 c t P : ℚ) : L) = aux_sym_3563 c (fun l => (t l : L)) P := by
  rw [← alg_hom_eq_lem_177 c t, RingHom.comp_apply, eq_ratCast]

theorem alg_hom_of_number_field_poly_lem {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (aux_sym_7719 : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ) (aux_sym_6193 : t' ∘ aux_sym_6542 = t) (h_step_32090 : ∀ v, t' (aux_sym_2944 none v) = polyCoeffDef_6 θ e' e vp β v) :
    AuxNs2088 (mvpolyOptionSumDef_2 𝒜 δ none) (aux_sym_3563 c fun l => (t' l : L)) ((aux_decl_542 𝒜 𝒜.inf c t).aux_sym_84 θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (aux_sym_3563 c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (aux_sym_6542 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (aux_sym_3563 c t) := by
    rw [mvpoly_lem_187, alg_hom_eq_lem_177, ← aux_sym_6193]
    rfl
  have hV : ∀ v, (aux_sym_3563 c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (aux_sym_2944 none v))) =
      algebraMap ℚ L (polyCoeffDef_6 θ e' e vp β v) := by
    intro v
    simp [aux_sym_3563, h_step_32090, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → aux_sym_3093 ζ δ),
      (∀ k, polyCoeffDef_6 θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (aux_sym_2944 (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (aux_sym_3563 c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V h_step_30129 x
    rw [coeff_eval_eq_of_poly_lem_11 _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, h_step_30129]
  simp only [mvpolyOptionSumDef_2, aux_decl_542, AuxNs2220.aux_sym_84, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [polyCoeffDef_6] using hV (.inr (.inr 0)),
    by simpa [polyCoeffDef_6] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [polyCoeffDef_6]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [polyCoeffDef_6]) x
  · exact hsum (e' i) (aux_sym_7719 i) (fun k => .inl (i, 1, k)) (fun k => by simp [polyCoeffDef_6]) x

theorem aux_lem_5501 : auxDef_6825 := by
  intro h_step_55733 aux_sym_10283 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ h_step_18872
  obtain ⟨aux_sym_4847, aux_sym_2136⟩ := h_step_55733 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, h_step_7475⟩ := aux_sym_10283 δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (aux_sym_4847 + 1), ?_⟩
  intro J c t L _ _ _ ϑ τ h aux_sym_2202 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := aux_sym_2136 J c t L ϑ aux_sym_2202
  obtain ⟨h_step_32575, h_step_31378, h_step_21909⟩ := hτ τ
  have aux_sym_5952 : 1 ≤ J := aux_sym_2202.size.1
  have hD : (aux_decl_542 𝒜 𝒜.inf c t).D ≠ 0 := aux_sym_2202.aux_sym_8590.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.aux_sym_1878 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.aux_sym_5344 i a₀, hΘ]
    exact alg_hom_eval_eq_of_mvpoly_lem_6 c t _ ϑ
  have aux_sym_1515 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (aux_sym_3563 c t)) / (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L) =
        aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) x P / aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact alg_hom_eval_eq_of_mvpoly_lem_6 c t P x) (eq_of_number_field_mvpoly_lem c t 𝒜.D)
  have aux_sym_10926 : ∀ j, ‖τ (aeval (S.Θ a₀) ((aux_decl_542 𝒜 𝒜.inf c t).y j) / (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (aux_sym_1515 _ ϑ)).le.trans (hy j)
  have aux_sym_5491 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((aux_decl_542 𝒜 𝒜.inf c t).aux_sym_5578 i) /
      (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (aux_sym_1515 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (aux_decl_542 𝒜 𝒜.inf c t).be / (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.aux_decl_460 c t ϑ 𝒜.inf := by
    rw [hΘ]; exact aux_sym_1515 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_step_11312, h_step_17875, h_step_5138, hβ⟩ :=
    h_step_7475 L η ζ A E (aux_decl_542 𝒜 𝒜.inf c t) S a₀ τ (aux_sym_4847 * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh h_step_32575 h_step_31378 h_step_21909 aux_sym_10926 aux_sym_5491
  have aux_sym_8921 : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_step_11312.1 p hp).1
  have key : (cN : ℝ) * (aux_sym_4847 * J + 1) ≤ ((cN * (aux_sym_4847 + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg aux_sym_4847 : (0 : ℝ) ≤ aux_sym_4847)]
  have h_step_45916 : β ≠ 0 := fun h0 => h_step_17875.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨polyCoeffDef_6 θ e' e vp β, fun v => ?_, by simpa [polyCoeffDef_6] using h_step_45916, ?_, fun t' aux_sym_6193 h_step_32090 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [polyCoeffDef_6]
      split_ifs
      · exact ((h_step_11312.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_step_11312.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_step_11312.1 e (by simp)).2 l).trans key
    · simp only [polyCoeffDef_6]
      split_ifs
      · exact h_step_11312.2.1.trans key
      · exact h_step_11312.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [polyCoeffDef_6] using this
  · have h_step_30175 := alg_hom_of_number_field_poly_lem (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => aux_sym_8921 _ (by simp)) (fun i => aux_sym_8921 _ (by simp)) (aux_sym_8921 _ (by simp)) t' aux_sym_6193 h_step_32090
    obtain ⟨-, hCS⟩ := h_step_18872 L (aux_sym_3563 c fun l => (t' l : L))
    obtain ⟨h_step_2626, hunit⟩ := hCS A E (h_step_30175.aux_sym_9828 (S.aux_sym_84 θ e' e vp β))
    have h_step_19620 : aux_sym_3563 c (fun l => (t' l : L)) D' ≠ 0 := h_step_2626 ((h_step_30175.aux_iff_lem_112 _ k₂).2 h_step_17875)
    refine ⟨fun h0 => h_step_19620 (by rw [← eq_of_number_field_mvpoly_lem, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_step_34073, h_step_6258, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 h_step_19620)
    have h_step_16153 : r a ∈ T.aux_sym_4531 := hrange ▸ Set.mem_range_self a
    have hb := h_step_5138 T ((h_step_30175.aux_iff_lem_434 _ T).1 h_step_34073) h_step_6258 (r a) h_step_16153
    have hra : ((aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, eq_of_number_field_mvpoly_lem, eq_of_number_field_mvpoly_lem, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ h_step_19620)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg aux_sym_4847 : (0 : ℝ) ≤ aux_sym_4847)]

end aux_sym_5167.aux_sym_10678.Loc
