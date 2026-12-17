module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open MvPolynomial

namespace AuxNs6693

theorem aux_eq_lem_8506 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    aux_sym_636 c x (X v) = Sum.elim c x v := by
  simp [aux_sym_636]

theorem aux_eq_lem_7426 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    aux_sym_636 c x (C a) = a := by
  simp [aux_sym_636]

theorem mvpoly_lem_229 {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          aux_sym_636 c' x Q = (c' none * x (.inl none)) ^ K * aux_sym_636 c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, aux_eq_lem_8506, aux_eq_lem_7426, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨aux_sym_7328, h_step_19372⟩ := hp
    obtain ⟨aux_sym_5105, h_step_47465⟩ := hq
    refine ⟨max aux_sym_7328 aux_sym_5105, fun K hK => ?_⟩
    obtain ⟨aux_sym_5514, hQp⟩ := h_step_19372 K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := h_step_47465 K ((le_max_right _ _).trans hK)
    refine ⟨aux_sym_5514 + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr, hx]
      ring

theorem mvpoly_option_eq_lem_4 {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, aux_sym_636 c' x (Q k) = (c' none * x (.inl none)) ^ K * aux_sym_636 c t (P k) := by
  choose K₀ hK₀ using fun k => mvpoly_lem_229 (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem coeff_eval_eq_of_mvpoly_lem_10 {γ ι ζ φ : Type} (𝒜 : aux_sym_280 γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : mvpolyPolyEvalDef_14 c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c t Θ q = aux_sym_636 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = aux_sym_636 c t (-𝒜.W.coeff 0) := by
    rw [mvpolyPolyEvalDef_14, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, mvpolyPolyEvalDef_14, Polynomial.eval₂_at_apply]

theorem aux_iff_lem_1226 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem aux_iff_lem_1916 {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [aux_iff_lem_1226 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end AuxNs6693

open AuxNs6693 in
theorem aux_lem_21969 : polyDef_50 := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := mvpoly_lem_229 (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := mvpoly_lem_229 (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := mvpoly_option_eq_lem_4 (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨aux_sym_2985, h₄⟩ := mvpoly_option_eq_lem_4 (φ := φ) fun aux_sym_4494 : φ × ζ =>
    (𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0)
  obtain ⟨h_step_28539, h₅⟩ := mvpoly_option_eq_lem_4 (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + aux_sym_2985 + h_step_28539 with hK
  obtain ⟨aux_sym_5554, hD⟩ := h₁ K (by omega)
  obtain ⟨aux_sym_3475, hP⟩ := h₂ K (by omega)
  obtain ⟨h_step_14586, hB⟩ := h₃ K (by omega)
  obtain ⟨aux_sym_6885, aux_sym_5944⟩ := h₄ K (by omega)
  obtain ⟨h_step_41180, hE⟩ := h₅ K (by omega)
  refine ⟨(X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
        (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_311.aux_decl_360 f true)) ^ A * h_step_41180 f),
    X (.inl none) * X (.inr (.inl none)) * aux_sym_3475 * aux_sym_5554 * (∏ f, h_step_14586 f) *
      (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
      X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
          (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
          X (.inr (.inr (.inr 1)))) *
        (X (.inr (.inr (.inr 1))) *
            ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_311.aux_decl_360 f true)) ^ A * h_step_41180 f -
          X (.inr (.inr (.inr 0))) *
            ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (aux_sym_311.aux_decl_360 f false)) ^ A * h_step_41180 f))
      fun h_step_1768 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * (∏ f, h_step_14586 f) *
          (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
          X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_311.aux_decl_360 f true)) ^ A * h_step_41180 f) *
        (X (.inr (aux_sym_311.aux_decl_360 h_step_1768.1 h_step_1768.2.1)) * aux_sym_6885 (h_step_1768.1, h_step_1768.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [map_mul, map_pow, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have aux_sym_5102 := coeff_eval_eq_of_mvpoly_lem_10 𝒜 hW c t Θ hΘ
    have h_step_18403 : ∀ j s, aux_sym_636 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (aux_sym_311.aux_decl_360 f s)) ^ A * h_step_41180 f) =
        (c' none * x (.inl none)) ^ K *
          auxDef_8776 A x (aux_sym_636 c t 𝒜.D) (fun f => aux_sym_636 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, aux_eq_lem_8506, Sum.elim_inr, hE R c' x c t hc hx, map_prod, auxDef_8776,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [aux_sym_5102, map_mul, map_pow, map_prod, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            aux_sym_5944 R c' x c t hc hx, h_step_18403] at h'
          exact (aux_iff_lem_1226 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403] at h'
          exact (aux_iff_lem_1916 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403]
          exact (aux_iff_lem_1916 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            aux_sym_5944 R c' x c t hc hx, h_step_18403]
          exact (aux_iff_lem_1226 hu hD' (by ring)).mpr (hs f s i)

end aux_sym_5167.V.aux_sym_309
