import Proofs.PolynomialRings.PolynomialRingsNs754BoundsLinearRecurrenceLt

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs754

open MvPolynomial V.SchemeSetting V.EffectiveForm Height

theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def mvpolyPolyDef_202 (T : List ℕ) (D : SearchProcedure) : MvPolynomial ℕ ℤ := D.val (IsCoreArithmeticExistsPred22 T X)

theorem polynomial_rings_eq_lem_3692 {E : Type} [CommRing E] (T : List ℕ) (D : SearchProcedure) (w : ℕ → E) :
    aeval w (mvpolyPolyDef_202 T D) = D.val (IsCoreArithmeticExistsPred22 T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := artin_galois_eq_lem_8756 ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (IsCoreArithmeticExistsPred22 T X) D
  rw [polynomial_rings_eq_lem_1262 _ (map_zero _), hX] at h
  exact h

def IsPolynomialRingsLtPred96 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem polynomial_rings_eq_lem_1458 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : IsCoreArithmeticExistsPred22 (List.range N) (IsPolynomialRingsLtPred96 y) = IsPolynomialRingsLtPred96 y := by
  funext l
  rw [polynomial_rings_lt_lem_208]
  split_ifs with h
  · rfl
  · simp [IsPolynomialRingsLtPred96, h]

variable {c : ArtinGaloisNs2698} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem polynomial_rings_eq_lem_4784 {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ IsPolynomialRingsLtPred96 y = IsCoreArithmeticExistsPred22 (List.range N) x := by
  funext l
  rw [Function.comp_apply, polynomial_rings_lt_lem_208, IsPolynomialRingsLtPred96]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem polynomial_rings_prop_lem_44 {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : Exceptional e u) : PolynomialRingsNs958 e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_440, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem polynomial_rings_prop_lem_726 (hC : MvpolyPolyStruct146) (hB : CombinatoricsGraphNs518) (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (IsCoreArithmeticExistsPred22 T x) = 0) : PolynomialRingsNs958 e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (IsCoreArithmeticExistsPred22 T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, artin_galois_eq_lem_8756]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, polynomial_rings_eq_lem_6560 _ _ h]
    · simp [v, h, polynomial_rings_eq_zero_lem_420 _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => core_arithmetic_eq_lem_15176.1 ?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) (hT : ∀ i ∈ T, i < N) (hbelow : Below N η x)
  (hD : c.1.val (IsCoreArithmeticExistsPred22 T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include core_arithmetic_eq_lem_15176 hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T η)) (IsCoreArithmeticExistsPred22 (List.range N) η)) Φ = 0) :
    aeval (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T (IsPolynomialRingsLtPred96 y))) (IsPolynomialRingsLtPred96 y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := mvpoly_poly_exists_lem_228 (mvpolyPolyDef_202 T c.1) Φ
  have hη : aeval (IsCoreArithmeticExistsPred22 (List.range N) η) (mvpolyPolyDef_202 T c.1) = c.1.val (IsCoreArithmeticExistsPred22 T η) := by
    rw [polynomial_rings_eq_lem_3692, polynomial_rings_eq_lem_3112 hT]
  have h1 := hΨ ℂ (IsCoreArithmeticExistsPred22 (List.range N) η) (by rw [hη]; exact core_arithmetic_eq_lem_15176.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let h_step_hyp_19362 : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have h_le_hyp_12496 : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) h_step_hyp_19362 = aeval (IsCoreArithmeticExistsPred22 (List.range N) w) Ψ := by
    intro w
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1288]
    congr 2
    funext l
    rw [polynomial_rings_lt_lem_208]
    split_ifs <;> simp
  have h2 : aeval (IsCoreArithmeticExistsPred22 (List.range N) x) Ψ = 0 := by
    rw [← h_le_hyp_12496]
    exact hbelow h_step_hyp_19362 (by rw [h_le_hyp_12496]; exact h1.symm)
  have hd : c.1.val (IsCoreArithmeticExistsPred22 T (IsPolynomialRingsLtPred96 y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, artin_galois_eq_lem_8756, polynomial_rings_eq_lem_1262 _ (map_zero _), polynomial_rings_eq_lem_4784 i hy, polynomial_rings_eq_lem_3112 hT] at h5
    exact h5
  have h3 : aeval (IsPolynomialRingsLtPred96 y) Ψ = 0 := by
    apply i.injective
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_440, polynomial_rings_eq_lem_4784 i hy, h2, map_zero]
  have h_eq_hyp_4166 : aeval (IsPolynomialRingsLtPred96 y) (mvpolyPolyDef_202 T c.1) = c.1.val (IsCoreArithmeticExistsPred22 T (IsPolynomialRingsLtPred96 y)) := polynomial_rings_eq_lem_3692 _ _ _
  have h4 := hΨ F (IsPolynomialRingsLtPred96 y) (by rw [h_eq_hyp_4166]; exact hd)
  rw [h_eq_hyp_4166, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include core_arithmetic_eq_lem_15176 hT hbelow hD hy in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_126 (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T η)) (IsCoreArithmeticExistsPred22 (List.range N) η)) Φ₁ =
      aeval (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T η)) (IsCoreArithmeticExistsPred22 (List.range N) η)) Φ₂) :
    aeval (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T (IsPolynomialRingsLtPred96 y))) (IsPolynomialRingsLtPred96 y)) Φ₁ = aeval (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T (IsPolynomialRingsLtPred96 y))) (IsPolynomialRingsLtPred96 y)) Φ₂ := by
  have := transfer core_arithmetic_eq_lem_15176 hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end Arithmetic2.SearchHeights.PolynomialRingsNs754
