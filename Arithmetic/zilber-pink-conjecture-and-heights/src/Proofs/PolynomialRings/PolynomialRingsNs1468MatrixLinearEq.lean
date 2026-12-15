import Proofs.PolynomialRings.MatrixLinearNs192PolynomialRings872

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs1468
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs192 MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (E)
attribute [local irreducible] CoreArithmeticNs1418.E

theorem matrix_linear_eq_of_matrix_lem_4 (tac_step_4 : CoreArithmeticNs2920) (matrixLinearDef_936 : F.MvpolyPolyIdealStruct104) (p1 : CurveReduction.PolynomialRingsNs244) {κ : Type} [Fintype κ] {j R v e w : ℕ} (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, ArtinGaloisNs40 e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (matrix_linear_eq_lem_12938 : 1 + (v + 1) * e ≤ R) (combinatoricsGraphDef_634 : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ MatrixLinearNs2108 (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => sum_prod_eq_of_mvpoly_poly_lem_6 (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have IsTensorLiouvilleLePred := artin_galois_eq_lem_8974 (K := F.AlgebraicNumbers) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : sum_eq_lem_12 F.AlgebraicNumbers (Set.range t ∪ Set.range u) = K at IsTensorLiouvilleLePred
  have h_mvpoly_poly_hyp_122 : IsAlgClosed K := hK ▸ inferInstance
  have schemesCurvesDef_850 : ∀ c, t c ∈ K := fun c => hK ▸ artin_galois_le_lem_1874 (Or.inl ⟨c, rfl⟩)
  have IsMatrixCardIffPred : ∀ c, u c ∈ K := fun c => hK ▸ artin_galois_le_lem_1874 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 IsTensorLiouvilleLePred).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases artin_galois_eq_lem_374 tac_step_4 matrixLinearDef_936 h_le_hyp_9428 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, linear_recurrence_eq_lem_228⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have mvpolyPolyIdealDef_138 := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ core_arithmetic_le_lem_1694 y2 => by
      rw [ev]; exact f1 _ ρ core_arithmetic_le_lem_1694 (by rintro (i | i); exacts [i.elim, y2 i])
    exact mvpoly_poly_exists_lem_194 (f := rename (Sum.elim Empty.elim id) G) (fun z => linear_recurrence_eq_lem_228 (by rw [← ev, z, map_zero]))
      ⟨mvpolyPolyIdealDef_138.1, fun m => by exact_mod_cast mvpolyPolyIdealDef_138.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (artin_galois_mem_lem_1392 (polynomial_rings_prop_lem_872 (MatrixLinearNs1980.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (MatrixLinearNs1980.polynomialRingsDef_42 _).mul (MatrixLinearNs1980.polynomialRingsDef_42 _))
        IsMatrixCardIffPred (t := x) ((sum_prod_le_of_norm_lem _ _).trans ((ev _).trans f2)) fun y => z ((sum_prod_le_of_norm_lem _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : sum_eq_lem_12 K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have galoisPrimeDef_2 : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ artin_galois_le_lem_1874 ⟨.inl o, rfl⟩
  have derivDef_122 : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine artin_galois_mem_lem_1392 (polynomial_rings_prop_lem_872 (MatrixLinearNs1980.core_arithmetic_prop_lem_8 Finset.univ fun m => (MatrixLinearNs1980.const (bL (some (c, m)))).mul
      (MatrixLinearNs1980.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun o => mvpoly_poly_tot_deg_exists_lem_4 (MatrixLinearNs1980.polynomialRingsDef_42 o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ artin_galois_le_lem_1874 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (SmoothHypersurfaces.core_arithmetic_prop_lem_8 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inl (some (c, m))))).mul
        (ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun o : Option (Fin v) => (ArtinGaloisNs1654.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact ArtinGaloisNs1654.polynomialRingsDef_42 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using matrix_linear_eq_lem_12938)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (MatrixLinearNs1980.core_arithmetic_prop_lem_8 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (MatrixLinearNs1980.polynomialRingsDef_42 (Sum.inr (Sum.inl (some (c, m))))).mul
        (MatrixLinearNs1980.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun o : Option (Fin v) => mvpoly_poly_tot_deg_exists_lem_4 (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [MatrixLinearNs1980.const (schemesCurvesDef_850 c), MatrixLinearNs1980.polynomialRingsDef_42 _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (SmoothHypersurfaces.core_arithmetic_prop_lem_12 ((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inl (Sum.inr l))).mono (by omega)) (((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inl none))).mul
        (ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i => ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using combinatoricsGraphDef_634)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => derivDef_122 i _)
  rw [← hL] at mem
  have := card_le_of_matrix_lem_2 h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end MixedShimuraBounds.PolynomialRingsNs1468
