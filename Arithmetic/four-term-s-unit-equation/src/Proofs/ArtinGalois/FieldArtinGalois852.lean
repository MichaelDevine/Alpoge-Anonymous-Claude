import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace MatrixLinearNs1170

abbrev artinGaloisDef_852 := Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 7)

abbrev ConvexMeasureStruct (n : ℕ) := artinGaloisDef_852 ⊕ (artinGaloisDef_852 × Fin n) ⊕ Fin 3

abbrev PolynomialRingsNs1582 := artinGaloisDef_852 ⊕ Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 3)

def IsMvpolyPolyEqPred124 {n : ℕ} : ConvexMeasureStruct n → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun t => t = 2))

def mvpolyPolyMvpolyDef_432 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![Polynomial.X, 0] P

def mvpolyPolyMvpolyDef_132 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k) (e : PolynomialRingsNs1582) : MvPolynomial (Fin 2) k :=
  let F : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
  let φ := F ^ (2 * n ^ 2)
  let π := P (.inl (.inl 0))
  let g := P (.inl (.inl 1))
  let h := P (.inl (.inl 2))
  let E := fun i a j => P (.inl (.inr (i, a, j)))
  let A := P (.inr (.inr 0))
  let U := P (.inr (.inr 1))
  let R := P (.inr (.inr 2))
  Sum.elim (fun w => P (.inl w) ^ n +
      ∑ j : Fin n, P (.inr (.inl (w, j))) * P (.inl w) ^ (j : ℕ) * φ ^ (n - (j : ℕ)))
    (Sum.elim (fun t => ![U * A - R, π ^ n - F * g * φ ^ (n - 1), ∑ i, ∑ a, E i a 0 - φ - F * h] t)
      (fun x => ![if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) x.1 * φ - π * E x.1 x.2.1 1 - F * E x.1 x.2.1 2 * φ,
        if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * π ^ (x.2.1 : ℕ) -
            (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) x.1 * E x.1 x.2.1 3 + F ^ 7 * E x.1 x.2.1 4) * φ ^ (x.2.1 : ℕ),
        (E x.1 x.2.1 0 * A - F ^ polynomialRingsDef_12 n * E x.1 x.2.1 6) * φ ^ (polynomialRingsDef_12 n / sumDef_10 x.2.1) -
          π ^ (polynomialRingsDef_12 n / sumDef_10 x.2.1) * E x.1 x.2.1 5] x.2.2)) e

abbrev ConvexMeasureNs1988 (n r : ℕ) := (Fin r × (ConvexMeasureStruct n ⊕ PolynomialRingsNs1582)) ⊕ Fin r

abbrev mvpolyPolyDef_366 {n r : ℕ} (j : Fin r) : ConvexMeasureNs1988 n r := .inl (j, .inl (.inr (.inr 2)))

def IsMvpolyPolyPropPred152 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [Field k]
    (D : MvPolynomial (Fin 2) k) (Q : k → Prop) (P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k) : Prop :=
  (∀ s, ConvexMeasureSitesNs2 n k Q (P s)) ∧ (∀ s, IsMvpolyPolyEqPred124 s → ∀ m ∈ (P s).support, m 1 = 0) ∧
    (mvpolyPolyMvpolyDef_432 (P (.inr (.inr 2)))).Monic ∧
    (P (.inr (.inr 0))).totalDegree + 2 * polynomialRingsDef_12 n < polynomialRingsDef_12 n * f.natDegree ∧
    ∀ e, D ∣ mvpolyPolyMvpolyDef_132 n c f k P e

abbrev ConvexMeasureNs106 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0) := Σ t : τ, (PolynomialRingsNs782 t).support

def mvpolyPolyMvpolyDef_308 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    MvPolynomial (Fin 2) (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ) :=
  ∑ m : (PolynomialRingsNs782 t).support, monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩)

def submoduleDef_8 {τ : Type} (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) ℂ) : ConvexMeasureNs106 PolynomialRingsNs782 → ℂ :=
  fun v => (PolynomialRingsNs782 v.1).coeff v.2

def mvpolyPolyMvpolyDef_398 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (PolynomialRingsNs782 : ConvexMeasureNs1988 n r → MvPolynomial (Fin 2) ℂ) : Set (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ) :=
  {p | ∃ (j : Fin r) (e : PolynomialRingsNs1582) (m : Fin 2 →₀ ℕ), p =
      (mvpolyPolyMvpolyDef_132 n c f _ (fun s => mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inl s))) e -
        mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) * mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inr e))).coeff m} ∪
  {p | ∃ (j : Fin r) (m : (PolynomialRingsNs782 (mvpolyPolyDef_366 j)).support),
      (m : Fin 2 →₀ ℕ) = Finsupp.single 0 (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).natDegree ∧ p = X ⟨mvpolyPolyDef_366 j, m⟩ - 1} ∪
  {p | ∃ m : Fin 2 →₀ ℕ, p =
      (∏ j, mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) - map (Int.castRingHom (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) Ψ).coeff m}

def norm_integral_eq_of_measurable_lem {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  ∑ m ∈ Q.support, ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs

def submoduleDef_186 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  Q.support.sup fun m => (Q.coeff m).totalDegree

def IsPrimeAbsExistsPred2 (n : ℕ) : ℕ := 3 * polynomialRingsDef_12 n * polynomialRingsDef_480 n

def IsMvpolyPolyLePred38 (n M : ℕ) : ℕ := 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1)

theorem artin_galois_le_of_mvpoly_poly_lem_34 {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} {c : Fin 4 → Fin 3 → ℤ} {k : Type}
    [Field k] {s : Fin 4 → k} {b x y : k} (h : Arithmetic2.LevelSeven.Field.Frame n Ψ c s b x y) : 1 ≤ n := by
  by_contra hn
  have h0 : Ψ.totalDegree = 0 := by have := h.size.1.1; omega
  have hirr := h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, map_C] at hirr
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with hq | hq
  · rw [hq, C_0] at hirr; exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem card_supp_le_of_mvpoly_poly_lem_30 {k : Type} [CommSemiring k] (P : MvPolynomial (Fin 2) k) :
    P.support.card ≤ (P.totalDegree + 1) ^ 2 := by
  have hsub : P.support ⊆
      ((Finset.range (P.totalDegree + 1)) ×ˢ (Finset.range (P.totalDegree + 1))).image
      (fun x => Finsupp.single 0 x.1 + Finsupp.single 1 x.2) := by
    intro m hm
    have hd := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(m 0, m 1), ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i <;> simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]; ring

theorem mvpoly_poly_exists_lem_2 {k : Type} [Field k] (Ψ P : MvPolynomial (Fin 2) k) (h : Ψ ∣ P) :
    ∃ C, P = Ψ * C ∧ C.totalDegree ≤ P.totalDegree := by
  obtain ⟨C, rfl⟩ := h
  by_cases hΨ : Ψ = 0
  · exact ⟨0, by simp [hΨ], by simp⟩
  by_cases hC : C = 0
  · exact ⟨0, by simp [hC], by simp⟩
  exact ⟨C, rfl, by rw [totalDegree_mul_of_isDomain hΨ hC]; omega⟩

theorem tensor_liouville_le_lem_128 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {k : Type} [Field k] {D : MvPolynomial (Fin 2) k} {Q Q' : k → Prop}
    {P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k}
    (h : IsMvpolyPolyPropPred152 n c f k D Q P) (hQ : ∀ q, Q q → Q' q) : IsMvpolyPolyPropPred152 n c f k D Q' P :=
  ⟨fun s => ⟨(h.1 s).1, fun m => hQ _ ((h.1 s).2 m)⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_256 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k k' : Type) [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k) (e : PolynomialRingsNs1582) :
    map φ (mvpolyPolyMvpolyDef_132 n c f k P e) = mvpolyPolyMvpolyDef_132 n c f k' (fun s => map φ (P s)) e := by
  have hF : map φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k') f := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    simp [zsmul_eq_mul]
  rcases e with w | t | ⟨i, a, t⟩
  · simp [mvpolyPolyMvpolyDef_132, hF, map_sum]
  · fin_cases t <;> simp [mvpolyPolyMvpolyDef_132, hF, map_sum]
  · fin_cases t <;> simp [mvpolyPolyMvpolyDef_132, hF, matrix_linear_prop_of_mvpoly_poly_lem_16] <;> split_ifs <;> simp [hF]


theorem mvpoly_poly_supp_eq_zero_lem_4 {k : Type} [CommRing k] (p : Polynomial k) :
    ∀ m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p).support, m 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | monomial i a =>
    intro m hm
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
      mul_one] at hm
    have := support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    simp [this]

theorem mvpoly_poly_eq_lem_1592 {k : Type} [CommRing k] (p : Polynomial k) :
    mvpolyPolyMvpolyDef_432 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p) = p := by
  unfold mvpolyPolyMvpolyDef_432
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp

theorem artin_galois_exists_of_mvpoly_poly_lem_14 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (h : Arithmetic2.LevelSeven.Field.CoreArithmeticNs156 n c f D Q) : ∃ P, IsMvpolyPolyPropPred152 n c f k D Q P := by
  obtain ⟨π, g, h, A, U, r, E, hW, hE, hA, hU, IsPolyCoeffNatDegLePred6, hr, h_step_hyp_31720, h1, h2, h3, h4⟩ := h
  let W : artinGaloisDef_852 → MvPolynomial (Fin 2) k := Sum.elim ![π, g, h] (fun x => E x.1 x.2.1 x.2.2)
  have h_step_hyp_848 : ∀ w, Arithmetic2.LevelSeven.Field.absDef_86 n f D Q (W w) := by
    rintro (t | ⟨i, a, j⟩)
    · fin_cases t
      · exact hW π (by simp)
      · exact hW g (by simp)
      · exact hW h (by simp)
    · exact hE i a j
  have hWW' : ∀ w, ∃ r : Fin n → Polynomial k,
      (∀ j, ConvexMeasureSitesNs2 n k Q (Polynomial.aeval (X 0) (r j))) ∧ D ∣
        W w ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * W w ^ (j : ℕ) *
          (up f k ^ (2 * n ^ 2)) ^ (n - j) := fun w => (h_step_hyp_848 w).2
  choose rr h_step_hyp_51050 h_step_hyp_28880 using hWW'
  let P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k := Sum.elim W
    (Sum.elim (fun x => Polynomial.aeval (X 0) (rr x.1 x.2)) ![A, U, Polynomial.aeval (X 0) r])
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | x | t)
    · exact (h_step_hyp_848 w).1
    · exact h_step_hyp_51050 x.1 x.2
    · fin_cases t
      · exact hA
      · exact hU
      · exact h_step_hyp_31720
  · rintro (w | x | t) hs m hm
    · exact hs.elim
    · exact mvpoly_poly_supp_eq_zero_lem_4 _ m hm
    · have ht : t = 2 := hs
      subst ht
      exact mvpoly_poly_supp_eq_zero_lem_4 r m hm
  · show (mvpolyPolyMvpolyDef_432 (Polynomial.aeval (X 0) r)).Monic
    rw [mvpoly_poly_eq_lem_1592]
    exact hr
  · exact IsPolyCoeffNatDegLePred6
  · rintro (w | t | ⟨i, a, t⟩)
    · exact h_step_hyp_28880 w
    · fin_cases t
      · exact h1
      · exact h2
      · exact h3
    · fin_cases t
      · by_cases ha : a = 0
        · simp [mvpolyPolyMvpolyDef_132, ha]
        · simpa [mvpolyPolyMvpolyDef_132, ha, P, W, up] using ((h4 i a).1 ha).1
      · by_cases ha : a = 0
        · simp [mvpolyPolyMvpolyDef_132, ha]
        · simpa [mvpolyPolyMvpolyDef_132, ha, P, W, up] using ((h4 i a).1 ha).2
      · exact (h4 i a).2

theorem poly_eq_of_mvpoly_lem_138 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) : Polynomial.aeval (X 0) (mvpolyPolyMvpolyDef_432 P) = P := by
  have hc : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).comp
      (aeval ![Polynomial.X, 0] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) =
      aeval ![X 0, 0] := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1 : Polynomial.aeval (X 0) (mvpolyPolyMvpolyDef_432 P) = aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P := by
    rw [mvpolyPolyMvpolyDef_432, ← hc]; rfl
  rw [h1]
  calc aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P
        = aeval ![X 0, 0] (∑ m ∈ P.support, monomial m (P.coeff m)) := by
        rw [← P.as_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two, hP m hm]
        simp [algebraMap_eq]
    _ = P := P.as_sum.symm

theorem artin_galois_prop_of_mvpoly_poly_lem_176 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k)
    (h : IsMvpolyPolyPropPred152 n c f k D Q P) : Arithmetic2.LevelSeven.Field.CoreArithmeticNs156 n c f D Q := by
  obtain ⟨h_step_hyp_2238, h_step_hyp_37278, h_step_hyp_52026, h_step_hyp_31798, IsConvexMeasureExistsPred82⟩ := h
  have h_step_hyp_10976 : ∀ w j, Polynomial.aeval (X 0) (mvpolyPolyMvpolyDef_432 (P (.inr (.inl (w, j))))) =
      P (.inr (.inl (w, j))) := fun w j => poly_eq_of_mvpoly_lem_138 _ (h_step_hyp_37278 _ (by simp [IsMvpolyPolyEqPred124]))
  have h_poly_hyp_16 : Polynomial.aeval (X 0) (mvpolyPolyMvpolyDef_432 (P (.inr (.inr 2)))) = P (.inr (.inr 2)) :=
    poly_eq_of_mvpoly_lem_138 _ (h_step_hyp_37278 _ (by simp [IsMvpolyPolyEqPred124]))
  have hW : ∀ w : artinGaloisDef_852, Arithmetic2.LevelSeven.Field.absDef_86 n f D Q (P (.inl w)) := by
    intro w
    refine ⟨h_step_hyp_2238 _, fun j => mvpolyPolyMvpolyDef_432 (P (.inr (.inl (w, j)))), fun j => ?_, ?_⟩
    · rw [h_step_hyp_10976]; exact h_step_hyp_2238 _
    · have := IsConvexMeasureExistsPred82 (.inl w)
      simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inl] at this
      simp only [h_step_hyp_10976, up]
      exact this
  refine ⟨P (.inl (.inl 0)), P (.inl (.inl 1)), P (.inl (.inl 2)), P (.inr (.inr 0)),
    P (.inr (.inr 1)), mvpolyPolyMvpolyDef_432 (P (.inr (.inr 2))), fun i a j => P (.inl (.inr (i, a, j))), ?_⟩
  dsimp only
  refine ⟨?_, fun i a j => hW _, h_step_hyp_2238 _, h_step_hyp_2238 _, h_step_hyp_31798, h_step_hyp_52026, ?_, ?_, ?_, ?_, ?_⟩
  · intro MatrixLinearNs2128 hPp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPp
    rcases hPp with rfl | rfl | rfl <;> exact hW _
  · rw [h_poly_hyp_16]; exact h_step_hyp_2238 _
  · have := IsConvexMeasureExistsPred82 (.inr (.inl 0)); simpa [mvpolyPolyMvpolyDef_132, h_poly_hyp_16, up] using this
  · have := IsConvexMeasureExistsPred82 (.inr (.inl 1)); simpa [mvpolyPolyMvpolyDef_132, up] using this
  · have := IsConvexMeasureExistsPred82 (.inr (.inl 2)); simpa [mvpolyPolyMvpolyDef_132, up] using this
  · intro i a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · have := IsConvexMeasureExistsPred82 (.inr (.inr (i, a, 0))); simpa [mvpolyPolyMvpolyDef_132, ha, up] using this
    · have := IsConvexMeasureExistsPred82 (.inr (.inr (i, a, 1))); simpa [mvpolyPolyMvpolyDef_132, ha, up] using this
    · have := IsConvexMeasureExistsPred82 (.inr (.inr (i, a, 2))); simpa [mvpolyPolyMvpolyDef_132, up] using this

theorem tot_deg_le_of_mvpoly_poly_lem_264 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem tot_deg_le_of_mvpoly_poly_lem_224 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem tot_deg_le_of_mvpoly_poly_lem_344 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem tot_deg_le_of_mvpoly_poly_lem_338 {k : Type} [CommRing k] {p : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (m : ℕ) : (p ^ m).totalDegree ≤ m * a :=
  (totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)

theorem mvpoly_poly_tot_deg_le_lem_174 {k : Type} [CommRing k] (s : Fin 2) :
    (X s : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  show (monomial (Finsupp.single s 1) (1 : k)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem mvpoly_poly_tot_deg_eq_zero_lem_16 {k : Type} [CommRing k] (z : ℤ) :
    ((z : MvPolynomial (Fin 2) k)).totalDegree = 0 := by
  rw [← map_intCast (C : k →+* MvPolynomial (Fin 2) k) z, totalDegree_C]

theorem mvpoly_poly_nat_deg_le_lem_48 {k : Type} [CommRing k] (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [zsmul_eq_mul]
  refine (tot_deg_le_of_mvpoly_poly_lem_344 (mvpoly_poly_tot_deg_eq_zero_lem_16 (k := k) (f.coeff i)).le
    (tot_deg_le_of_mvpoly_poly_lem_338 (mvpoly_poly_tot_deg_le_lem_174 (k := k) 0) i)).trans ?_
  have := Finset.mem_range.mp hi
  omega

theorem mvpoly_poly_tot_deg_le_lem_160 {k : Type} [CommRing k] (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  refine tot_deg_le_of_mvpoly_poly_lem_264 (tot_deg_le_of_mvpoly_poly_lem_264 ?_ ?_) ?_
  · rw [mul_one, mvpoly_poly_tot_deg_eq_zero_lem_16]; omega
  · exact (tot_deg_le_of_mvpoly_poly_lem_344 (mvpoly_poly_tot_deg_eq_zero_lem_16 (k := k) _).le (mvpoly_poly_tot_deg_le_lem_174 0)).trans (by omega)
  · exact (tot_deg_le_of_mvpoly_poly_lem_344 (mvpoly_poly_tot_deg_eq_zero_lem_16 (k := k) _).le (mvpoly_poly_tot_deg_le_lem_174 1)).trans (by omega)

theorem tot_deg_le_of_mvpoly_poly_lem_234 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : ConvexMeasureStruct n → MvPolynomial (Fin 2) k) (hP : ∀ s, (P s).totalDegree ≤ polynomialRingsDef_480 n)
    (hf : f.natDegree ≤ 6 * n ^ 2) (hn : 1 ≤ n) (e : PolynomialRingsNs1582) :
    (mvpolyPolyMvpolyDef_132 n c f k P e).totalDegree ≤ IsPrimeAbsExistsPred2 n := by
  have h4 : 12 * n ^ 4 ≤ polynomialRingsDef_480 n := by
    have h_step_hyp_13460 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
    have h_le_hyp_15158 : (9 : ℕ) ^ 2 ≤ 9 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    unfold polynomialRingsDef_480
    rw [mul_pow]
    nlinarith
  have hN : n + 14 ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; nlinarith
  have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  unfold IsPrimeAbsExistsPred2
  set d := polynomialRingsDef_480 n
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by nlinarith [Nat.one_le_pow 4 n hn]
  have hF : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ d :=
    (mvpoly_poly_nat_deg_le_lem_48 f).trans (by nlinarith)
  have hφ : ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) ^ (2 * n ^ 2)).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by
      have := mvpoly_poly_nat_deg_le_lem_48 (k := k) f
      calc 2 * n ^ 2 * _ ≤ 2 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ (this.trans hf)
        _ = 12 * n ^ 4 := by ring
        _ ≤ d := h4)
  have hl : ∀ i, (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ d :=
    fun i => (mvpoly_poly_tot_deg_le_lem_160 c i).trans core_arithmetic_eq_lem_3242
  have h_tot_deg_le_hyp_6 : polynomialRingsDef_12 n * d ≤ 3 * polynomialRingsDef_12 n * d := by nlinarith
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inl]
    refine tot_deg_le_of_mvpoly_poly_lem_264 ((tot_deg_le_of_mvpoly_poly_lem_338 (hP _) n).trans (by nlinarith)) ?_
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_344 (hP _) (tot_deg_le_of_mvpoly_poly_lem_338 (hP _) _))
      (tot_deg_le_of_mvpoly_poly_lem_338 hφ _)).trans ?_
    have hj : (j : ℕ) + (n - (j : ℕ)) = n := by have := j.2; omega
    calc d + (j : ℕ) * d + (n - (j : ℕ)) * d = d + ((j : ℕ) + (n - (j : ℕ))) * d := by ring
      _ = d + n * d := by rw [hj]
      _ ≤ 3 * polynomialRingsDef_12 n * d := by nlinarith
  · fin_cases t <;> simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inr, Sum.elim_inl] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (tot_deg_le_of_mvpoly_poly_lem_224 (tot_deg_le_of_mvpoly_poly_lem_344 (hP _) (hP _)) ((hP _).trans (by omega))).trans
        (by nlinarith)
    · have h1 := tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_344 hF (hP (.inl (.inl 1))))
        (tot_deg_le_of_mvpoly_poly_lem_338 hφ (n - 1))
      have h2 : (n - 1) * d + d = n * d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      refine (tot_deg_le_of_mvpoly_poly_lem_224 ((tot_deg_le_of_mvpoly_poly_lem_338 (hP _) n).trans (Nat.le_add_right _ d))
        (h1.trans (by omega))).trans (by nlinarith)
    · refine tot_deg_le_of_mvpoly_poly_lem_224 (tot_deg_le_of_mvpoly_poly_lem_224 ?_ (hφ.trans (by nlinarith)))
        ((tot_deg_le_of_mvpoly_poly_lem_344 hF (hP _)).trans (by nlinarith))
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (hP _).trans (by nlinarith)))
  · have hm : polynomialRingsDef_12 n / sumDef_10 a ≤ polynomialRingsDef_12 n := Nat.div_le_self _ _
    have hm' : polynomialRingsDef_12 n / sumDef_10 a * d ≤ polynomialRingsDef_12 n * d := Nat.mul_le_mul_right _ hm
    have ha : (a : ℕ) ≤ 6 := by have := a.2; omega
    have ha' : (a : ℕ) * d ≤ 6 * d := Nat.mul_le_mul_right _ ha
    fin_cases t <;> simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inr] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      try split_ifs
    · rw [totalDegree_zero]; omega
    · refine tot_deg_le_of_mvpoly_poly_lem_224 (tot_deg_le_of_mvpoly_poly_lem_224 ?_ ?_) ?_
      · exact (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_344 (hP _) (hl _)) hφ).trans (by nlinarith)
      · exact (tot_deg_le_of_mvpoly_poly_lem_344 (hP _) (hP _)).trans (by nlinarith)
      · exact (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_344 hF (hP _)) hφ).trans (by nlinarith)
    · rw [totalDegree_zero]; omega
    · refine tot_deg_le_of_mvpoly_poly_lem_224 ?_ ?_
      · exact (tot_deg_le_of_mvpoly_poly_lem_344 (hP _) (tot_deg_le_of_mvpoly_poly_lem_338 (hP _) _)).trans (by nlinarith)
      · refine (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_264 (a := 8 * d) ?_ ?_) (tot_deg_le_of_mvpoly_poly_lem_338 hφ _)).trans
          (by nlinarith)
        · exact (tot_deg_le_of_mvpoly_poly_lem_344 (hl _) (hP _)).trans (by omega)
        · exact (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_338 hF 7) (hP _)).trans (by omega)
    · refine tot_deg_le_of_mvpoly_poly_lem_224 ?_ ?_
      · refine (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_224 (a := polynomialRingsDef_12 n * d + d) ?_ ?_)
          (tot_deg_le_of_mvpoly_poly_lem_338 hφ _)).trans (by nlinarith)
        · exact (tot_deg_le_of_mvpoly_poly_lem_344 (hP _) (hP _)).trans (by nlinarith)
        · exact tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_338 hF _) (hP _)
      · exact (tot_deg_le_of_mvpoly_poly_lem_344 (tot_deg_le_of_mvpoly_poly_lem_338 (hP _) _) (hP _)).trans (by nlinarith)

theorem supp_coeff_mem_of_mvpoly_poly_lem_142 {τ R : Type} [CommRing R] (N : R → ℕ) (val_fld_4070 : N 0 = 0)
    (p : MvPolynomial τ R) (s : Finset (τ →₀ ℕ)) (hs : p.support ⊆ s) :
    ∑ m ∈ p.support, N (p.coeff m) = ∑ m ∈ s, N (p.coeff m) := by
  apply Finset.sum_subset hs
  intro m _ hm
  rw [notMem_support_iff.mp hm, val_fld_4070]

theorem supp_coeff_le_of_mvpoly_poly_lem_56 {τ R : Type} [CommRing R] (N : R → ℕ) (val_fld_4070 : N 0 = 0)
    (matrix_linear_le_lem_250 : ∀ a b, N (a + b) ≤ N a + N b) (p q : MvPolynomial τ R) :
    ∑ m ∈ (p + q).support, N ((p + q).coeff m) ≤
      ∑ m ∈ p.support, N (p.coeff m) + ∑ m ∈ q.support, N (q.coeff m) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_142 N val_fld_4070 (p + q) _ support_add,
    supp_coeff_mem_of_mvpoly_poly_lem_142 N val_fld_4070 p (p.support ∪ q.support) Finset.subset_union_left,
    supp_coeff_mem_of_mvpoly_poly_lem_142 N val_fld_4070 q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact matrix_linear_le_lem_250 _ _

theorem supp_coeff_mem_of_mvpoly_poly_lem_30 {τ R : Type} [CommRing R] (N : R → ℕ) (hneg : ∀ a, N (-a) = N a)
    (p : MvPolynomial τ R) :
    ∑ m ∈ (-p).support, N ((-p).coeff m) = ∑ m ∈ p.support, N (p.coeff m) := by
  rw [support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, hneg]

theorem supp_coeff_le_of_mvpoly_poly_lem_74 {τ R : Type} [CommRing R] (N : R → ℕ) (val_fld_4070 : N 0 = 0)
    (hmul : ∀ a b, N (a * b) ≤ N a * N b) (i : τ →₀ ℕ) (c : R) (q : MvPolynomial τ R) :
    ∑ m ∈ (monomial i c * q).support, N ((monomial i c * q).coeff m) ≤
      N c * ∑ m ∈ q.support, N (q.coeff m) := by
  have hs : (monomial i c * q).support ⊆ q.support.image (fun j => i + j) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with h
    · rw [Finset.mem_image]
      refine ⟨m - i, ?_, add_tsub_cancel_of_le h⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hm
      exact hm rfl
    · exact absurd rfl hm
  rw [supp_coeff_mem_of_mvpoly_poly_lem_142 N val_fld_4070 _ _ hs,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_monomial_mul]; exact hmul _ _

theorem supp_coeff_le_of_mvpoly_poly_lem_76 {τ R : Type} [CommRing R] (N : R → ℕ) (val_fld_4070 : N 0 = 0)
    (matrix_linear_le_lem_250 : ∀ a b, N (a + b) ≤ N a + N b) (hmul : ∀ a b, N (a * b) ≤ N a * N b)
    (p q : MvPolynomial τ R) :
    ∑ m ∈ (p * q).support, N ((p * q).coeff m) ≤
      (∑ m ∈ p.support, N (p.coeff m)) * ∑ m ∈ q.support, N (q.coeff m) := by
  have hsum := Finset.le_sum_of_subadditive (fun r : MvPolynomial τ R =>
      ∑ m ∈ r.support, N (r.coeff m)) (by simp) (supp_coeff_le_of_mvpoly_poly_lem_56 N val_fld_4070 matrix_linear_le_lem_250) p.support
    (fun i => monomial i (p.coeff i) * q)
  have hp : p * q = ∑ i ∈ p.support, monomial i (p.coeff i) * q := by
    conv_lhs => rw [as_sum p]
    rw [Finset.sum_mul]
  rw [hp]
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => supp_coeff_le_of_mvpoly_poly_lem_74 N val_fld_4070 hmul i _ q

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_40 {σ : Type} (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) : (P.coeff m).totalDegree ≤ submoduleDef_186 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).totalDegree) hm
  · rw [notMem_support_iff.mp hm, totalDegree_zero]
    exact Nat.zero_le _

theorem artin_galois_le_of_mvpoly_poly_lem_18 {σ : Type} (P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) :
    norm_integral_eq_of_measurable_lem (P + Q) ≤ norm_integral_eq_of_measurable_lem P + norm_integral_eq_of_measurable_lem Q ∧ norm_integral_eq_of_measurable_lem (P * Q) ≤ norm_integral_eq_of_measurable_lem P * norm_integral_eq_of_measurable_lem Q ∧ norm_integral_eq_of_measurable_lem (-P) = norm_integral_eq_of_measurable_lem P ∧
      submoduleDef_186 (P + Q) ≤ max (submoduleDef_186 P) (submoduleDef_186 Q) ∧ submoduleDef_186 (P * Q) ≤ submoduleDef_186 P + submoduleDef_186 Q ∧
        submoduleDef_186 (-P) = submoduleDef_186 P := by
  have ha : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r + s).support, ((r + s).coeff a).natAbs ≤
      ∑ a ∈ r.support, (r.coeff a).natAbs + ∑ a ∈ s.support, (s.coeff a).natAbs :=
    supp_coeff_le_of_mvpoly_poly_lem_56 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
  have hm : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r * s).support, ((r * s).coeff a).natAbs ≤
      (∑ a ∈ r.support, (r.coeff a).natAbs) * ∑ a ∈ s.support, (s.coeff a).natAbs :=
    supp_coeff_le_of_mvpoly_poly_lem_76 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
      (fun a b => (Int.natAbs_mul a b).le)
  have h0 : ∑ a ∈ (0 : MvPolynomial σ ℤ).support,
      ((0 : MvPolynomial σ ℤ).coeff a).natAbs = 0 := by
    simp
  refine ⟨supp_coeff_le_of_mvpoly_poly_lem_56 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      h0 ha P Q,
    supp_coeff_le_of_mvpoly_poly_lem_76 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs) h0 ha hm P Q,
    supp_coeff_mem_of_mvpoly_poly_lem_30 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      (fun r => supp_coeff_mem_of_mvpoly_poly_lem_30 Int.natAbs Int.natAbs_neg r) P, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    exact (totalDegree_add _ _).trans
      (max_le_max (coeff_tot_deg_le_of_mvpoly_poly_lem_40 P m) (coeff_tot_deg_le_of_mvpoly_poly_lem_40 Q m))
  · refine Finset.sup_le fun m _ => ?_
    rw [coeff_mul]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans
      (add_le_add (coeff_tot_deg_le_of_mvpoly_poly_lem_40 P x.1) (coeff_tot_deg_le_of_mvpoly_poly_lem_40 Q x.2)))
  · unfold submoduleDef_186
    rw [support_neg]
    simp only [coeff_neg, totalDegree_neg]

theorem mvpoly_poly_eq_zero_lem_146 {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    norm_integral_eq_of_measurable_lem (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ z.natAbs ∧
      submoduleDef_186 (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [norm_integral_eq_of_measurable_lem, submoduleDef_186]
  · have h_eq_hyp_5310 : (C z : MvPolynomial σ ℤ) ≠ 0 := by simpa using hz
    refine ⟨le_of_eq ?_, ?_⟩
    · simp only [norm_integral_eq_of_measurable_lem, support_monomial, h_eq_hyp_5310, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
      simp only [C_apply, support_monomial, hz, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
    · simp only [submoduleDef_186, support_monomial, h_eq_hyp_5310, Finset.sup_singleton, coeff_monomial, ↓reduceIte,
        totalDegree_C]

theorem mvpoly_poly_eq_lem_2282 {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = monomial m (C z) := by
  rw [← map_intCast (C : MvPolynomial σ ℤ →+* MvPolynomial (Fin 2) (MvPolynomial σ ℤ)),
    ← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id, C_mul_monomial, mul_one]

theorem sum_eq_zero_of_mvpoly_poly_lem_28 {σ ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (hg : ∀ i ∈ s, submoduleDef_186 (g i) = 0) :
    norm_integral_eq_of_measurable_lem (∑ i ∈ s, g i) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (g i) ∧ submoduleDef_186 (∑ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [norm_integral_eq_of_measurable_lem, submoduleDef_186]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hD := artin_galois_le_of_mvpoly_poly_lem_18 (g a) (∑ i ∈ s, g i)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨hD.1.trans (Nat.add_le_add_left ih'.1 _), Nat.le_zero.mp ?_⟩
    calc submoduleDef_186 (g a + ∑ i ∈ s, g i) ≤ max (submoduleDef_186 (g a)) (submoduleDef_186 (∑ i ∈ s, g i)) := hD.2.2.2.1
      _ = 0 := by rw [hga, ih'.2]; rfl

theorem mvpoly_poly_eq_zero_of_coeff_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (σ : Type)
    (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n) (hf1 : f.natDegree ≤ 6 * n ^ 2)
    (hf2 : ∀ i, |f.coeff i| ≤ (coreArithmeticDef_438 n : ℤ)) :
    norm_integral_eq_of_measurable_lem (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
            (6 * n ^ 2 + 1) * coreArithmeticDef_438 n ∧
      submoduleDef_186 (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
      (∀ i, norm_integral_eq_of_measurable_lem (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 3 * 2 ^ n ∧
        submoduleDef_186 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0) ∧
      ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
        norm_integral_eq_of_measurable_lem (P ^ k) ≤ norm_integral_eq_of_measurable_lem P ^ k ∧ submoduleDef_186 (P ^ k) ≤ k * submoduleDef_186 P := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
      norm_integral_eq_of_measurable_lem (P ^ k) ≤ norm_integral_eq_of_measurable_lem P ^ k ∧ submoduleDef_186 (P ^ k) ≤ k * submoduleDef_186 P := by
    intro P k
    induction k with
    | zero =>
      have h1 := mvpoly_poly_eq_zero_lem_146 (σ := σ) 0 1
      rw [← C_apply, map_one] at h1
      simp only [pow_zero, zero_mul]
      exact ⟨by simpa using h1.1, h1.2.le⟩
    | succ k ih =>
      have hD := artin_galois_le_of_mvpoly_poly_lem_18 (P ^ k) P
      rw [pow_succ, pow_succ]
      refine ⟨hD.2.1.trans (Nat.mul_le_mul_right _ ih.1), hD.2.2.2.2.1.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ih.2 _
  have h_abs_hyp_36 : ∀ (z : ℤ) (m : Fin 2 →₀ ℕ),
      norm_integral_eq_of_measurable_lem ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) ≤ z.natAbs ∧
        submoduleDef_186 ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = 0 := by
    intro z m
    rw [mvpoly_poly_eq_lem_2282]
    exact mvpoly_poly_eq_zero_lem_146 m z
  refine ⟨?_, ?_, ?_, deriv_coeff_nat_deg_le_lem_6⟩
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    have hs := sum_eq_zero_of_mvpoly_poly_lem_28 (Finset.range (f.natDegree + 1))
      (fun i => ((f.coeff i : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (Finsupp.single 0 i) 1) (fun i _ => (h_abs_hyp_36 _ _).2)
    refine hs.1.trans ?_
    calc ∑ i ∈ Finset.range (f.natDegree + 1), norm_integral_eq_of_measurable_lem (((f.coeff i : ℤ) :
          MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial (Finsupp.single 0 i) 1)
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), coreArithmeticDef_438 n := by
          refine Finset.sum_le_sum fun i _ => (h_abs_hyp_36 _ _).1.trans ?_
          have h3 : ((f.coeff i).natAbs : ℤ) ≤ (coreArithmeticDef_438 n : ℤ) := by
            rw [Int.natCast_natAbs]; exact hf2 i
          exact_mod_cast h3
      _ = (f.natDegree + 1) * coreArithmeticDef_438 n := by simp
      _ ≤ (6 * n ^ 2 + 1) * coreArithmeticDef_438 n := Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    exact (sum_eq_zero_of_mvpoly_poly_lem_28 _ _ (fun i _ => (h_abs_hyp_36 _ _).2)).2
  · intro i
    have e : (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) =
        ∑ j : Fin 3, ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1 := by
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_three, X, ← C_apply]
    rw [e]
    have hs := sum_eq_zero_of_mvpoly_poly_lem_28 (Finset.univ : Finset (Fin 3))
      (fun j => ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1) (fun j _ => (h_abs_hyp_36 _ _).2)
    refine ⟨hs.1.trans ?_, hs.2⟩
    calc ∑ j : Fin 3, norm_integral_eq_of_measurable_lem (((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1)
        ≤ ∑ _j : Fin 3, 2 ^ n := Finset.sum_le_sum fun j _ => (h_abs_hyp_36 _ _).1.trans (hc i j)
      _ = 3 * 2 ^ n := by simp

theorem artin_galois_le_of_mvpoly_poly_lem_80 {σ : Type} {Y j j' d d' : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_integral_eq_of_measurable_lem P ≤ Y ^ j ∧ submoduleDef_186 P ≤ d) (hQ : norm_integral_eq_of_measurable_lem Q ≤ Y ^ j' ∧ submoduleDef_186 Q ≤ d') :
    norm_integral_eq_of_measurable_lem (P * Q) ≤ Y ^ (j + j') ∧ submoduleDef_186 (P * Q) ≤ d + d' := by
  obtain ⟨-, h2, -, -, h5, -⟩ := artin_galois_le_of_mvpoly_poly_lem_18 P Q
  refine ⟨h2.trans ?_, h5.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.1 hQ.1

theorem artin_galois_le_of_mvpoly_poly_lem_78 {σ : Type} {Y j d : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} (k : ℕ)
    (deriv_coeff_nat_deg_le_lem_6 : norm_integral_eq_of_measurable_lem (P ^ k) ≤ norm_integral_eq_of_measurable_lem P ^ k ∧ submoduleDef_186 (P ^ k) ≤ k * submoduleDef_186 P)
    (hP : norm_integral_eq_of_measurable_lem P ≤ Y ^ j ∧ submoduleDef_186 P ≤ d) : norm_integral_eq_of_measurable_lem (P ^ k) ≤ Y ^ (k * j) ∧ submoduleDef_186 (P ^ k) ≤ k * d := by
  refine ⟨deriv_coeff_nat_deg_le_lem_6.1.trans ?_, deriv_coeff_nat_deg_le_lem_6.2.trans (Nat.mul_le_mul_left k hP.2)⟩
  rw [Nat.mul_comm k j, pow_mul]
  exact Nat.pow_le_pow_left hP.1 k

theorem artin_galois_le_of_mvpoly_poly_lem_50 {σ : Type} {Y j d D V : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hY : 1 ≤ Y) (hP : norm_integral_eq_of_measurable_lem P ≤ Y ^ j ∧ submoduleDef_186 P ≤ d) (hj : j ≤ D) (hd : d ≤ V) :
    norm_integral_eq_of_measurable_lem P ≤ 1 * Y ^ D ∧ submoduleDef_186 P ≤ V :=
  ⟨by rw [one_mul]; exact hP.1.trans (Nat.pow_le_pow_right hY hj), hP.2.trans hd⟩

theorem artin_galois_le_of_mvpoly_poly_lem_38 {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_integral_eq_of_measurable_lem P ≤ a * Z ∧ submoduleDef_186 P ≤ V) (hQ : norm_integral_eq_of_measurable_lem Q ≤ b * Z ∧ submoduleDef_186 Q ≤ V) :
    norm_integral_eq_of_measurable_lem (P + Q) ≤ (a + b) * Z ∧ submoduleDef_186 (P + Q) ≤ V := by
  obtain ⟨h1, -, -, h4, -, -⟩ := artin_galois_le_of_mvpoly_poly_lem_18 P Q
  refine ⟨h1.trans ?_, h4.trans (max_le hP.2 hQ.2)⟩
  rw [add_mul]
  exact Nat.add_le_add hP.1 hQ.1

theorem artin_galois_le_of_mvpoly_poly_lem_72 {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_integral_eq_of_measurable_lem P ≤ a * Z ∧ submoduleDef_186 P ≤ V) (hQ : norm_integral_eq_of_measurable_lem Q ≤ b * Z ∧ submoduleDef_186 Q ≤ V) :
    norm_integral_eq_of_measurable_lem (P - Q) ≤ (a + b) * Z ∧ submoduleDef_186 (P - Q) ≤ V := by
  obtain ⟨-, -, h3, -, -, core_arithmetic_eq_lem_23628⟩ := artin_galois_le_of_mvpoly_poly_lem_18 Q Q
  rw [sub_eq_add_neg]
  exact artin_galois_le_of_mvpoly_poly_lem_38 hP ⟨by rw [h3]; exact hQ.1, by rw [core_arithmetic_eq_lem_23628]; exact hQ.2⟩

theorem card_sum_le_of_mvpoly_poly_lem_2 {σ ι : Type} {Z V a : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (h : ∀ i ∈ s, norm_integral_eq_of_measurable_lem (g i) ≤ a * Z ∧ submoduleDef_186 (g i) ≤ V) :
    norm_integral_eq_of_measurable_lem (∑ i ∈ s, g i) ≤ (s.card * a) * Z ∧ submoduleDef_186 (∑ i ∈ s, g i) ≤ V := by
  induction s using Finset.induction_on with
  | empty => simp [norm_integral_eq_of_measurable_lem, submoduleDef_186]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm,
      Nat.one_mul]
    exact artin_galois_le_of_mvpoly_poly_lem_38 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem artin_galois_le_of_mvpoly_poly_lem_40 {σ : Type} {Z V a b : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_integral_eq_of_measurable_lem P ≤ a * Z ∧ submoduleDef_186 P ≤ V) (hab : a ≤ b) : norm_integral_eq_of_measurable_lem P ≤ b * Z ∧ submoduleDef_186 P ≤ V :=
  ⟨hP.1.trans (Nat.mul_le_mul_right Z hab), hP.2⟩

theorem artin_galois_le_lem_3784 (n : ℕ) (hn : 1 ≤ n) : polynomialRingsDef_12 n + 2 + polynomialRingsDef_12 n * (2 * n ^ 2) ≤ polynomialRingsDef_480 n := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h5 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have core_arithmetic_eq_lem_23628 : polynomialRingsDef_480 n = 4782969 * n ^ 7 := by unfold polynomialRingsDef_480; ring
  have h7 : polynomialRingsDef_12 n ≤ 252 * n ^ 2 := by unfold polynomialRingsDef_12; nlinarith
  have h_dvd_hyp_98 : polynomialRingsDef_12 n * (2 * n ^ 2 + 1) ≤ 252 * n ^ 2 * (3 * n ^ 2) :=
    Nat.mul_le_mul h7 (by omega)
  rw [core_arithmetic_eq_lem_23628]
  nlinarith

theorem artin_galois_le_of_mvpoly_poly_lem_76 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {σ : Type}
    (T : ConvexMeasureStruct n → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (M : ℕ) (hM : 1 ≤ M)
    (hT : ∀ s, norm_integral_eq_of_measurable_lem (T s) ≤ M ∧ submoduleDef_186 (T s) ≤ 1) (hn : 1 ≤ n) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (coreArithmeticDef_438 n : ℤ)) (e : PolynomialRingsNs1582) :
    norm_integral_eq_of_measurable_lem (mvpolyPolyMvpolyDef_132 n c f _ T e) ≤ (n + 90) * IsMvpolyPolyLePred38 n M ^ polynomialRingsDef_480 n ∧ submoduleDef_186 (mvpolyPolyMvpolyDef_132 n c f _ T e) ≤ polynomialRingsDef_12 n + 1 := by
  obtain ⟨hF, hF0, matrixLinearDef_1242, deriv_coeff_nat_deg_le_lem_6⟩ := mvpoly_poly_eq_zero_of_coeff_lem n c f σ hc hf1 hf2
  have h_step_hyp_54166 : IsMvpolyPolyLePred38 n M = 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1) := rfl
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h_step_hyp_10654 : M ≤ IsMvpolyPolyLePred38 n M := by
    rw [h_step_hyp_54166, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1) =
      M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1)) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_hyp_11368 : 1 ≤ IsMvpolyPolyLePred38 n M := hM.trans h_step_hyp_10654
  have h_step_hyp_59144 : (6 * n ^ 2 + 1) * coreArithmeticDef_438 n ≤ IsMvpolyPolyLePred38 n M := by
    rw [h_step_hyp_54166, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1) =
      (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1) * (4 * M * 2 ^ n) by ring]
    calc (6 * n ^ 2 + 1) * coreArithmeticDef_438 n ≤ (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_hyp_1588 : 3 * 2 ^ n ≤ IsMvpolyPolyLePred38 n M := by
    rw [h_step_hyp_54166, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1) =
      4 * 2 ^ n * (M * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1)) by ring]
    calc 3 * 2 ^ n ≤ 4 * 2 ^ n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 : n ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; nlinarith
  have val_fld_5110 : 7 ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; nlinarith
  have h_eq_hyp_3928 := artin_galois_le_lem_3784 n hn
  set F : MvPolynomial (Fin 2) (MvPolynomial σ ℤ) := Polynomial.aeval (X 0) f with h_step_hyp_33128
  have matrixLinearDef_164 : ∀ s, norm_integral_eq_of_measurable_lem (T s) ≤ IsMvpolyPolyLePred38 n M ^ 1 ∧ submoduleDef_186 (T s) ≤ 1 :=
    fun s => ⟨by rw [pow_one]; exact (hT s).1.trans h_step_hyp_10654, (hT s).2⟩
  have polynomial_rings_eq_lem_4016 : norm_integral_eq_of_measurable_lem F ≤ IsMvpolyPolyLePred38 n M ^ 1 ∧ submoduleDef_186 F ≤ 0 := ⟨by rw [pow_one]; exact hF.trans h_step_hyp_59144, hF0.le⟩
  have bL : ∀ i, norm_integral_eq_of_measurable_lem (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
      IsMvpolyPolyLePred38 n M ^ 1 ∧ submoduleDef_186 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 0 :=
    fun i => ⟨by rw [pow_one]; exact (matrixLinearDef_1242 i).1.trans h_le_hyp_1588, (matrixLinearDef_1242 i).2.le⟩
  have h_le_hyp_3966 : ∀ k ≤ polynomialRingsDef_12 n, norm_integral_eq_of_measurable_lem ((F ^ (2 * n ^ 2)) ^ k) ≤ IsMvpolyPolyLePred38 n M ^ (polynomialRingsDef_12 n * (2 * n ^ 2)) ∧
      submoduleDef_186 ((F ^ (2 * n ^ 2)) ^ k) ≤ 0 := by
    intro k hk
    have h := artin_galois_le_of_mvpoly_poly_lem_78 k (deriv_coeff_nat_deg_le_lem_6 _ _) (artin_galois_le_of_mvpoly_poly_lem_78 (2 * n ^ 2) (deriv_coeff_nat_deg_le_lem_6 _ _) polynomial_rings_eq_lem_4016)
    refine ⟨h.1.trans (Nat.pow_le_pow_right h_le_hyp_11368 ?_), by simpa using h.2⟩
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ hk
  have h_step_hyp_5640 : norm_integral_eq_of_measurable_lem (F ^ (2 * n ^ 2)) ≤ IsMvpolyPolyLePred38 n M ^ (polynomialRingsDef_12 n * (2 * n ^ 2)) ∧
      submoduleDef_186 (F ^ (2 * n ^ 2)) ≤ 0 := by
    simpa using h_le_hyp_3966 1 (by omega)
  generalize polynomialRingsDef_12 n * (2 * n ^ 2) = C at h_le_hyp_3966 h_step_hyp_5640 h_eq_hyp_3928
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inl]
    refine artin_galois_le_of_mvpoly_poly_lem_40 (artin_galois_le_of_mvpoly_poly_lem_38
      (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_78 n (deriv_coeff_nat_deg_le_lem_6 _ _) (matrixLinearDef_164 _)) (by omega) (by omega))
      (card_sum_le_of_mvpoly_poly_lem_2 _ _ fun j _ => artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 (matrixLinearDef_164 _)
        (artin_galois_le_of_mvpoly_poly_lem_78 j (deriv_coeff_nat_deg_le_lem_6 _ _) (matrixLinearDef_164 _))) (h_le_hyp_3966 (n - j) (by omega))) ?_ ?_)) ?_
    · have := j.isLt; omega
    · have := j.isLt; omega
    · simp; omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        norm_integral_eq_of_measurable_lem P ≤ b * IsMvpolyPolyLePred38 n M ^ polynomialRingsDef_480 n ∧ submoduleDef_186 P ≤ polynomialRingsDef_12 n + 1 → b ≤ n + 90 →
        norm_integral_eq_of_measurable_lem P ≤ (n + 90) * IsMvpolyPolyLePred38 n M ^ polynomialRingsDef_480 n ∧ submoduleDef_186 P ≤ polynomialRingsDef_12 n + 1 := fun h hb => artin_galois_le_of_mvpoly_poly_lem_40 h hb
    fin_cases t <;>
      simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact hS (artin_galois_le_of_mvpoly_poly_lem_72 (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (matrixLinearDef_164 _) (matrixLinearDef_164 _)) (by omega)
        (by omega)) (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (matrixLinearDef_164 _) (by omega) (by omega))) (by omega)
    · exact hS (artin_galois_le_of_mvpoly_poly_lem_72
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_78 n (deriv_coeff_nat_deg_le_lem_6 _ _) (matrixLinearDef_164 _)) (by omega) (by omega))
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 polynomial_rings_eq_lem_4016 (matrixLinearDef_164 _)) (h_le_hyp_3966 (n - 1) (by omega)))
          (by omega) (by omega))) (by omega)
    · refine hS (artin_galois_le_of_mvpoly_poly_lem_72 (artin_galois_le_of_mvpoly_poly_lem_72
        (card_sum_le_of_mvpoly_poly_lem_2 _ _ fun i _ => card_sum_le_of_mvpoly_poly_lem_2 _ _ fun a _ =>
          artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (matrixLinearDef_164 _) (by omega) (by omega))
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 h_step_hyp_5640 (by omega) (by omega)))
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 polynomial_rings_eq_lem_4016 (matrixLinearDef_164 _)) (by omega) (by omega))) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        norm_integral_eq_of_measurable_lem P ≤ b * IsMvpolyPolyLePred38 n M ^ polynomialRingsDef_480 n ∧ submoduleDef_186 P ≤ polynomialRingsDef_12 n + 1 → b ≤ n + 90 →
        norm_integral_eq_of_measurable_lem P ≤ (n + 90) * IsMvpolyPolyLePred38 n M ^ polynomialRingsDef_480 n ∧ submoduleDef_186 P ≤ polynomialRingsDef_12 n + 1 := fun h hb => artin_galois_le_of_mvpoly_poly_lem_40 h hb
    have h0 : norm_integral_eq_of_measurable_lem (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
        submoduleDef_186 (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by simp [norm_integral_eq_of_measurable_lem, submoduleDef_186]
    have ha := a.isLt
    have hq := Nat.div_le_self (polynomialRingsDef_12 n) (sumDef_10 a)
    fin_cases t <;>
      simp only [mvpolyPolyMvpolyDef_132, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · exact hS (artin_galois_le_of_mvpoly_poly_lem_72 (artin_galois_le_of_mvpoly_poly_lem_72
          (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 (matrixLinearDef_164 _) (bL _)) h_step_hyp_5640) (by omega)
            (by omega))
          (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (matrixLinearDef_164 _) (matrixLinearDef_164 _)) (by omega) (by omega)))
          (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 polynomial_rings_eq_lem_4016 (matrixLinearDef_164 _)) h_step_hyp_5640) (by omega)
            (by omega))) (by omega)
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · rw [add_mul]
        exact hS (artin_galois_le_of_mvpoly_poly_lem_72
          (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (matrixLinearDef_164 _) (artin_galois_le_of_mvpoly_poly_lem_78 _ (deriv_coeff_nat_deg_le_lem_6 _ _) (matrixLinearDef_164 _)))
            (by omega) (by omega))
          (artin_galois_le_of_mvpoly_poly_lem_38
            (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 (bL _) (matrixLinearDef_164 _)) (h_le_hyp_3966 _ (by omega)))
              (by omega) (by omega))
            (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_78 7 (deriv_coeff_nat_deg_le_lem_6 _ _) polynomial_rings_eq_lem_4016)
              (matrixLinearDef_164 _)) (h_le_hyp_3966 _ (by omega))) (by omega) (by omega)))) (by omega)
    · rw [sub_mul]
      generalize polynomialRingsDef_12 n / sumDef_10 a = q at hq ⊢
      exact hS (artin_galois_le_of_mvpoly_poly_lem_72 (artin_galois_le_of_mvpoly_poly_lem_72
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 (matrixLinearDef_164 _) (matrixLinearDef_164 _)) (h_le_hyp_3966 q hq)) (by omega)
          (by omega))
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_78 _ (deriv_coeff_nat_deg_le_lem_6 _ _) polynomial_rings_eq_lem_4016)
          (matrixLinearDef_164 _)) (h_le_hyp_3966 q hq)) (by omega) (by omega)))
        (artin_galois_le_of_mvpoly_poly_lem_50 h_le_hyp_11368 (artin_galois_le_of_mvpoly_poly_lem_80 (artin_galois_le_of_mvpoly_poly_lem_78 q (deriv_coeff_nat_deg_le_lem_6 _ _) (matrixLinearDef_164 _)) (matrixLinearDef_164 _)) (by omega)
          (by omega))) (by omega)

theorem abs_le_lem_956 (n : ℕ) : 9 * n ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem artin_galois_le_lem_2450 (n : ℕ) (hn : 1 ≤ n) : IsPrimeAbsExistsPred2 n + 1 ≤ (9 * n) ^ 11 := by
  have h7 : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h4 : 3 * polynomialRingsDef_12 n + 1 ≤ (9 * n) ^ 4 := by
    unfold polynomialRingsDef_12
    have a : n ≤ n ^ 2 := by nlinarith
    have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    have c : 1 ≤ n ^ 2 := by nlinarith
    rw [mul_pow]
    norm_num
    omega
  calc IsPrimeAbsExistsPred2 n + 1 ≤ (3 * polynomialRingsDef_12 n + 1) * (9 * n) ^ 7 := by
        unfold IsPrimeAbsExistsPred2 polynomialRingsDef_480
        rw [add_mul, one_mul]
        omega
    _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
    _ = (9 * n) ^ 11 := by rw [← pow_add]

theorem artin_galois_le_lem_2950 (n : ℕ) (hn : 1 ≤ n) : (IsPrimeAbsExistsPred2 n + 1) ^ 2 ≤ 2 ^ (88 * n) := by
  calc (IsPrimeAbsExistsPred2 n + 1) ^ 2 ≤ ((9 * n) ^ 11) ^ 2 :=
        Nat.pow_le_pow_left (artin_galois_le_lem_2450 n hn) 2
    _ ≤ ((16 ^ n) ^ 11) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (abs_le_lem_956 n) 11) 2
    _ = 2 ^ (88 * n) := by
        rw [← pow_mul, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        congr 1
        ring

theorem artin_galois_le_lem_1470 (n : ℕ) (hn : 1 ≤ n) : IsMvpolyPolyLePred38 n ((IsPrimeAbsExistsPred2 n + 1) ^ 2) ≤ 2 ^ (200 * n ^ 2) := by
  have core_arithmetic_eq_lem_23628 : 6 * n ^ 2 + 1 ≤ 2 ^ (8 * n) := by
    calc 6 * n ^ 2 + 1 ≤ (9 * n) ^ 2 := by nlinarith
      _ ≤ (16 ^ n) ^ 2 := Nat.pow_le_pow_left (abs_le_lem_956 n) 2
      _ = 2 ^ (8 * n) := by
          rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          congr 1
          ring
  have hH : coreArithmeticDef_438 n + 1 ≤ 2 ^ ((5 * n + 5) ^ 2 + 1) := by
    unfold coreArithmeticDef_438
    have : 1 ≤ 2 ^ (5 * n + 5) ^ 2 := Nat.one_le_two_pow
    rw [pow_succ (2 : ℕ) ((5 * n + 5) ^ 2)]
    omega
  have hE : 2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1) ≤ 200 * n ^ 2 := by nlinarith
  calc IsMvpolyPolyLePred38 n ((IsPrimeAbsExistsPred2 n + 1) ^ 2)
        ≤ 2 ^ 2 * 2 ^ (88 * n) * 2 ^ n * 2 ^ (8 * n) * 2 ^ ((5 * n + 5) ^ 2 + 1) := by
          unfold IsMvpolyPolyLePred38
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by norm_num) (artin_galois_le_lem_2950 n hn)) le_rfl) core_arithmetic_eq_lem_23628) hH
    _ = 2 ^ (2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1)) := by simp only [pow_add]
    _ ≤ 2 ^ (200 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) hE

theorem artin_galois_le_lem_3558 (n : ℕ) (hn : 1 ≤ n) : n + 91 + 200 * n ^ 2 * polynomialRingsDef_480 n ≤ polynomialRingsDef_480 n ^ 4 := by
  have hq : 1 ≤ polynomialRingsDef_480 n := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a : n ≤ n ^ 2 := by nlinarith
  have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_exp_le_hyp_78 : 292 * n ^ 2 ≤ polynomialRingsDef_480 n := by
    unfold polynomialRingsDef_480
    calc 292 * n ^ 2 ≤ 9 ^ 7 * n ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 9 ^ 7 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))
      _ = (9 * n) ^ 7 := by rw [mul_pow]
  have hq3 : 1 ≤ polynomialRingsDef_480 n ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc n + 91 + 200 * n ^ 2 * polynomialRingsDef_480 n ≤ 292 * n ^ 2 * polynomialRingsDef_480 n := by nlinarith
    _ ≤ polynomialRingsDef_480 n * polynomialRingsDef_480 n := Nat.mul_le_mul_right _ h_exp_le_hyp_78
    _ ≤ polynomialRingsDef_480 n * polynomialRingsDef_480 n * polynomialRingsDef_480 n ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    _ = polynomialRingsDef_480 n ^ 4 := by ring

theorem artin_galois_le_lem_1392 (n : ℕ) (hn : 1 ≤ n) :
    (n + 91) * IsMvpolyPolyLePred38 n ((IsPrimeAbsExistsPred2 n + 1) ^ 2) ^ polynomialRingsDef_480 n ≤ 2 ^ (polynomialRingsDef_480 n ^ 4) := by
  calc (n + 91) * IsMvpolyPolyLePred38 n ((IsPrimeAbsExistsPred2 n + 1) ^ 2) ^ polynomialRingsDef_480 n ≤ 2 ^ (n + 91) * (2 ^ (200 * n ^ 2)) ^ polynomialRingsDef_480 n :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (artin_galois_le_lem_1470 n hn) _)
    _ = 2 ^ (n + 91 + 200 * n ^ 2 * polynomialRingsDef_480 n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (polynomialRingsDef_480 n ^ 4) := Nat.pow_le_pow_right (by norm_num) (artin_galois_le_lem_3558 n hn)

theorem exp_le_lem_286 (n : ℕ) (hn : 1 ≤ n) :
    (((n + 91) * IsMvpolyPolyLePred38 n ((IsPrimeAbsExistsPred2 n + 1) ^ 2) ^ polynomialRingsDef_480 n : ℕ) : ℝ) ≤ Real.exp ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (((n + 91) * IsMvpolyPolyLePred38 n ((IsPrimeAbsExistsPred2 n + 1) ^ 2) ^ polynomialRingsDef_480 n : ℕ) : ℝ)
        ≤ ((2 ^ (polynomialRingsDef_480 n ^ 4) : ℕ) : ℝ) := Nat.cast_le.mpr (artin_galois_le_lem_1392 n hn)
    _ = (2 : ℝ) ^ (polynomialRingsDef_480 n ^ 4) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ (polynomialRingsDef_480 n ^ 4) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) := Real.exp_one_pow _

theorem mvpoly_poly_le_lem_94 {σ : Type} (m : Fin 2 →₀ ℕ) (v : σ) :
    norm_integral_eq_of_measurable_lem (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 ∧
      submoduleDef_186 (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 := by
  have hX : (X v : MvPolynomial σ ℤ) ≠ 0 := X_ne_zero v
  refine ⟨?_, ?_⟩
  · simp [norm_integral_eq_of_measurable_lem, support_monomial, hX, support_X, coeff_X]
  · simp [submoduleDef_186, support_monomial, hX, totalDegree_X]

theorem card_supp_le_of_mvpoly_poly_lem_22 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    norm_integral_eq_of_measurable_lem (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t) ≤ (PolynomialRingsNs782 t).support.card ∧ submoduleDef_186 (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t) ≤ 1 := by
  have h0 : norm_integral_eq_of_measurable_lem (0 : MvPolynomial (Fin 2) (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) ≤ 0 := by simp [norm_integral_eq_of_measurable_lem]
  unfold mvpolyPolyMvpolyDef_308
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ m : (PolynomialRingsNs782 t).support,
            norm_integral_eq_of_measurable_lem (monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩ : MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) :=
          Finset.le_sum_of_subadditive norm_integral_eq_of_measurable_lem h0 (fun P Q => (artin_galois_le_of_mvpoly_poly_lem_18 P Q).1) _ _
      _ ≤ ∑ _m : (PolynomialRingsNs782 t).support, 1 := Finset.sum_le_sum fun m _ => (mvpoly_poly_le_lem_94 _ _).1
      _ = (PolynomialRingsNs782 t).support.card := by simp
  · exact Finset.sum_induction _ (fun Q => submoduleDef_186 Q ≤ 1)
      (fun P Q hP hQ => ((artin_galois_le_of_mvpoly_poly_lem_18 P Q).2.2.2.1).trans (max_le hP hQ)) (by simp [submoduleDef_186])
      (fun m _ => (mvpoly_poly_le_lem_94 _ _).2)

theorem mvpoly_poly_supp_eq_zero_lem_40 {σ : Type} (Ψ : MvPolynomial (Fin 2) ℤ) :
    norm_integral_eq_of_measurable_lem (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) ≤ ∑ a ∈ Ψ.support, (Ψ.coeff a).natAbs ∧
      submoduleDef_186 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) = 0 := by
  have hc : ∀ m, (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).coeff m = C (Ψ.coeff m) := by
    intro m
    rw [coeff_map]
    exact DFunLike.congr_fun (RingHom.ext_int _ _) _
  have core_arithmetic_prop_lem_2620 : ∀ z : ℤ, ∑ a ∈ (C z : MvPolynomial σ ℤ).support,
      ((C z : MvPolynomial σ ℤ).coeff a).natAbs = z.natAbs := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · rw [support_C, if_neg hz, Finset.sum_singleton, coeff_C, if_pos rfl]
  refine ⟨?_, ?_⟩
  · unfold norm_integral_eq_of_measurable_lem
    calc _ = ∑ m ∈ (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).support, (Ψ.coeff m).natAbs :=
          Finset.sum_congr rfl fun m _ => by rw [hc, core_arithmetic_prop_lem_2620]
      _ ≤ _ := Finset.sum_le_sum_of_subset (support_map_subset _ _)
  · unfold submoduleDef_186
    exact le_antisymm (Finset.sup_le fun m _ => by rw [hc, totalDegree_C]) (Nat.zero_le _)

theorem supp_coeff_le_of_mvpoly_poly_lem_60 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) :
    (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) ≤ norm_integral_eq_of_measurable_lem Q ∧
      (Q.coeff m).totalDegree ≤ submoduleDef_186 Q := by
  by_cases hm : m ∈ Q.support
  · refine ⟨?_, Finset.le_sup (f := fun m => (Q.coeff m).totalDegree) hm⟩
    have h1 : (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) =
        ((∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Finset.single_le_sum
      (f := fun m => ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm]

theorem artin_galois_le_lem_742 (n : ℕ) (hn : 1 ≤ n) : polynomialRingsDef_12 n + 1 ≤ polynomialRingsDef_480 n ^ 4 := by
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : polynomialRingsDef_12 n + 1 ≤ (9 * n) ^ 3 := by
    unfold polynomialRingsDef_12
    nlinarith
  calc polynomialRingsDef_12 n + 1 ≤ (9 * n) ^ 3 := h1
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = polynomialRingsDef_480 n ^ 4 := by unfold polynomialRingsDef_480; ring


theorem card_prod_le_of_mvpoly_poly_lem {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (M : ℕ) (hP : ∀ i, norm_integral_eq_of_measurable_lem (P i) ≤ M ∧ submoduleDef_186 (P i) ≤ 1) :
    norm_integral_eq_of_measurable_lem (∏ i ∈ s, P i) ≤ M ^ s.card ∧ submoduleDef_186 (∏ i ∈ s, P i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [norm_integral_eq_of_measurable_lem]
    · simp [submoduleDef_186]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨((artin_galois_le_of_mvpoly_poly_lem_18 _ _).2.1).trans ?_, ((artin_galois_le_of_mvpoly_poly_lem_18 _ _).2.2.2.2.1).trans ?_⟩
    · rw [pow_succ]
      calc norm_integral_eq_of_measurable_lem (P a) * norm_integral_eq_of_measurable_lem (∏ i ∈ s, P i) ≤ M * M ^ s.card := Nat.mul_le_mul (hP a).1 ih.1
        _ = M ^ s.card * M := by ring
    · have := (hP a).2; have := ih.2; omega

theorem artin_galois_mem_of_mvpoly_poly_lem_130 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (PolynomialRingsNs782 : ConvexMeasureNs1988 n r → MvPolynomial (Fin 2) ℂ)
    (IsPolyCoeffNatDegLePred6 : ∀ t, (PolynomialRingsNs782 t).totalDegree ≤ IsPrimeAbsExistsPred2 n)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : Bounded2 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (coreArithmeticDef_438 n : ℤ)) :
    ∀ p ∈ mvpolyPolyMvpolyDef_398 n r Ψ c f PolynomialRingsNs782, Sized2 (polynomialRingsDef_480 n ^ 4) ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) p := by
  intro p hp
  have hM1 : 1 ≤ (IsPrimeAbsExistsPred2 n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTm : ∀ t, norm_integral_eq_of_measurable_lem (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t) ≤ (IsPrimeAbsExistsPred2 n + 1) ^ 2 ∧ submoduleDef_186 (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t) ≤ 1 := fun t =>
    ⟨(card_supp_le_of_mvpoly_poly_lem_22 PolynomialRingsNs782 t).1.trans ((card_supp_le_of_mvpoly_poly_lem_30 _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (IsPolyCoeffNatDegLePred6 t)) 2)), (card_supp_le_of_mvpoly_poly_lem_22 PolynomialRingsNs782 t).2⟩
  have h_le_hyp_3528 : 1 ≤ polynomialRingsDef_480 n ^ 4 := by have := artin_galois_le_lem_742 n hn; omega
  have h_le_hyp_10102 : 2 ≤ polynomialRingsDef_480 n := by
    unfold polynomialRingsDef_480
    calc 2 ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_14118 : n ≤ polynomialRingsDef_480 n := by
    unfold polynomialRingsDef_480
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  set M := (IsPrimeAbsExistsPred2 n + 1) ^ 2 with h_step_hyp_22732
  set Y := IsMvpolyPolyLePred38 n M with h_step_hyp_54166
  have h_step_hyp_10654 : M ≤ Y := by
    have h_diff_on_diff_hyp_14 : Y = M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1)) := by
      rw [h_step_hyp_54166]; unfold IsMvpolyPolyLePred38; ring
    rw [h_diff_on_diff_hyp_14]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_hyp_11368 : 1 ≤ Y := hM1.trans h_step_hyp_10654
  have h_lt_hyp_424 : 2 ^ n ≤ Y := by
    have h_diff_on_diff_hyp_14 : Y = 2 ^ n * (4 * M * (6 * n ^ 2 + 1) * (coreArithmeticDef_438 n + 1)) := by
      rw [h_step_hyp_54166]; unfold IsMvpolyPolyLePred38; ring
    rw [h_diff_on_diff_hyp_14]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_hyp_18690 : Y ≤ Y ^ polynomialRingsDef_480 n := Nat.le_self_pow (by omega) _
  have h_le_hyp_6800 : M * M ≤ Y ^ polynomialRingsDef_480 n := by
    calc M * M ≤ Y * Y := Nat.mul_le_mul h_step_hyp_10654 h_step_hyp_10654
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ polynomialRingsDef_480 n := Nat.pow_le_pow_right h_le_hyp_11368 h_le_hyp_10102
  have hfin : ∀ Q : MvPolynomial (Fin 2) (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ),
      norm_integral_eq_of_measurable_lem Q ≤ (n + 91) * Y ^ polynomialRingsDef_480 n → submoduleDef_186 Q ≤ polynomialRingsDef_12 n + 1 → ∀ m,
        Sized2 (polynomialRingsDef_480 n ^ 4) ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) (Q.coeff m) := by
    intro Q h_step_hyp_9322 h_le_hyp_5894 m
    obtain ⟨hc1, norm_le_lem_26⟩ := supp_coeff_le_of_mvpoly_poly_lem_60 Q m
    refine ⟨norm_le_lem_26.trans (h_le_hyp_5894.trans (artin_galois_le_lem_742 n hn)), hc1.trans ?_⟩
    calc (norm_integral_eq_of_measurable_lem Q : ℝ) ≤ (((n + 91) * Y ^ polynomialRingsDef_480 n : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_9322
      _ ≤ _ := exp_le_lem_286 n hn
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, rfl⟩
  · obtain ⟨hS1, hS2⟩ := artin_galois_le_of_mvpoly_poly_lem_76 n c f (fun s => mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inl s))) _ hM1
      (fun s => hTm _) hn hc hf1 hf2 e
    have hR1 : norm_integral_eq_of_measurable_lem (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) * mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inr e))) ≤ M * M :=
      ((artin_galois_le_of_mvpoly_poly_lem_18 _ _).2.1).trans (Nat.mul_le_mul (hTm _).1 (hTm _).1)
    have h_le_hyp_668 : submoduleDef_186 (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) * mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inr e))) ≤ 2 :=
      ((artin_galois_le_of_mvpoly_poly_lem_18 _ _).2.2.2.2.1).trans
        (by have := (hTm (.inr j)).2; have := (hTm (.inl (j, .inr e))).2; omega)
    generalize mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) * mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inr e)) = R at hR1 h_le_hyp_668 ⊢
    generalize mvpolyPolyMvpolyDef_132 n c f _ (fun s => mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inl s))) e = S at hS1 hS2 ⊢
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (artin_galois_le_of_mvpoly_poly_lem_18 S (-R)).1
      rw [(artin_galois_le_of_mvpoly_poly_lem_18 R R).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((artin_galois_le_of_mvpoly_poly_lem_18 S (-R)).2.2.2.1).trans (max_le hS2 ?_)
      rw [(artin_galois_le_of_mvpoly_poly_lem_18 R R).2.2.2.2.2]
      have : 1 ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; omega
      omega
  · refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [totalDegree_X, totalDegree_one]; omega
    · have coeff_ne_zero_of_val_lem : (Finsupp.single (⟨mvpolyPolyDef_366 j, m⟩ : ConvexMeasureNs106 PolynomialRingsNs782) 1) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hsub : (X ⟨mvpolyPolyDef_366 j, m⟩ - 1 : MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ).support ⊆
          {Finsupp.single ⟨mvpolyPolyDef_366 j, m⟩ 1, 0} := by
        intro a ha
        rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X, coeff_one] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
        simp at ha
      calc _ ≤ ∑ a ∈ ({Finsupp.single ⟨mvpolyPolyDef_366 j, m⟩ 1, 0} : Finset (ConvexMeasureNs106 PolynomialRingsNs782 →₀ ℕ)),
            |((X ⟨mvpolyPolyDef_366 j, m⟩ - 1 : MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ).coeff a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = 2 := by
            rw [Finset.sum_pair coeff_ne_zero_of_val_lem]
            simp [coeff_X, coeff_one, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]
            norm_num
        _ ≤ _ := by
            have := Real.add_one_le_exp ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ)
            have h1 : (1 : ℝ) ≤ ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_3528
            linarith
  · obtain ⟨hP1, hP2⟩ := card_prod_le_of_mvpoly_poly_lem Finset.univ (fun j => mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j)) M (fun j => hTm _)
    obtain ⟨h_step_hyp_9322, h_le_hyp_5894⟩ := mvpoly_poly_supp_eq_zero_lem_40 (σ := ConvexMeasureNs106 PolynomialRingsNs782) Ψ
    rw [Finset.card_univ, Fintype.card_fin] at hP1 hP2
    generalize ∏ j, mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) = R at hP1 hP2 ⊢
    generalize map (Int.castRingHom (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) Ψ = T at h_step_hyp_9322 h_le_hyp_5894 ⊢
    have hMr : M ^ r ≤ Y ^ polynomialRingsDef_480 n :=
      (Nat.pow_le_pow_left h_step_hyp_10654 r).trans (Nat.pow_le_pow_right h_le_hyp_11368 (hr.trans h_le_hyp_14118))
    have hT : norm_integral_eq_of_measurable_lem T ≤ Y ^ polynomialRingsDef_480 n := (h_step_hyp_9322.trans hΨ.2).trans (h_lt_hyp_424.trans h_step_hyp_18690)
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (artin_galois_le_of_mvpoly_poly_lem_18 R (-T)).1
      rw [(artin_galois_le_of_mvpoly_poly_lem_18 T T).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((artin_galois_le_of_mvpoly_poly_lem_18 R (-T)).2.2.2.1).trans (max_le ?_ ?_)
      · have : r ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; nlinarith
        omega
      · rw [(artin_galois_le_of_mvpoly_poly_lem_18 T T).2.2.2.2.2]
        omega

theorem card_le_of_mvpoly_poly_lem_28 (n r : ℕ) (PolynomialRingsNs782 : ConvexMeasureNs1988 n r → MvPolynomial (Fin 2) ℂ)
    (IsPolyCoeffNatDegLePred6 : ∀ t, (PolynomialRingsNs782 t).totalDegree ≤ IsPrimeAbsExistsPred2 n) (hn : 1 ≤ n) (hr : r ≤ n) :
    Fintype.card (ConvexMeasureNs106 PolynomialRingsNs782) ≤ polynomialRingsDef_480 n ^ 4 := by
  have hcard : Fintype.card (ConvexMeasureNs106 PolynomialRingsNs782) = ∑ t, (PolynomialRingsNs782 t).support.card := by
    simp [ConvexMeasureNs106, Fintype.card_sigma, Fintype.card_coe]
  have hS : Fintype.card (ConvexMeasureNs1988 n r) = r * (199 * n + 489) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm : 1 ≤ 9 * n := by omega
  have h4 : 252 * (n ^ 2 + n + 1) + 1 ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    omega
  have hD : IsPrimeAbsExistsPred2 n + 1 ≤ (9 * n) ^ 11 := by
    unfold IsPrimeAbsExistsPred2 polynomialRingsDef_12 polynomialRingsDef_480
    calc 3 * (84 * (n ^ 2 + n + 1)) * (9 * n) ^ 7 + 1
        ≤ (252 * (n ^ 2 + n + 1) + 1) * (9 * n) ^ 7 := by
          have : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ hm
          nlinarith
      _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
      _ = (9 * n) ^ 11 := by ring
  have h3 : r * (199 * n + 489) ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have h5 : r * (199 * n + 489) ≤ n * (199 * n + 489) := Nat.mul_le_mul_right _ hr
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    nlinarith
  rw [hcard]
  calc ∑ t, (PolynomialRingsNs782 t).support.card ≤ ∑ _t : ConvexMeasureNs1988 n r, (IsPrimeAbsExistsPred2 n + 1) ^ 2 := by
        refine Finset.sum_le_sum fun t _ => (card_supp_le_of_mvpoly_poly_lem_30 _).trans ?_
        exact Nat.pow_le_pow_left (by have := IsPolyCoeffNatDegLePred6 t; omega) 2
    _ = r * (199 * n + 489) * (IsPrimeAbsExistsPred2 n + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul]
    _ ≤ (9 * n) ^ 4 * ((9 * n) ^ 11) ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hD 2)
    _ = (9 * n) ^ 26 := by ring
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right hm (by norm_num)
    _ = polynomialRingsDef_480 n ^ 4 := by unfold polynomialRingsDef_480; ring

theorem coeff_eq_of_mvpoly_poly_lem_366 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (h : ∀ m ∈ P.support, m 1 = 0) (d : ℕ) :
    P.coeff (Finsupp.single 0 d) = (mvpolyPolyMvpolyDef_432 P).coeff d := by
  rw [mvpolyPolyMvpolyDef_432, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two, Polynomial.coeff_C_mul]
  · intro m hm coeff_ne_zero_of_val_lem
    have h1 := h m hm
    simp only [Fin.prod_univ_two, h1, pow_zero, mul_one, Matrix.cons_val_zero]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · exact absurd (by ext i; fin_cases i <;> simp [hd, h1]) coeff_ne_zero_of_val_lem
    · simp
  · intro hnot
    rw [MvPolynomial.notMem_support_iff] at hnot
    simp [hnot]

theorem artin_galois_eq_of_mvpoly_poly_lem_254 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0)
    (φ : MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ →+* K0) (hφ : ∀ v : ConvexMeasureNs106 PolynomialRingsNs782, φ (X v) = (PolynomialRingsNs782 v.1).coeff v.2)
    (t : τ) : map φ (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t) = PolynomialRingsNs782 t := by
  rw [mvpolyPolyMvpolyDef_308, map_sum]
  conv_rhs => rw [(PolynomialRingsNs782 t).as_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, hφ]

theorem artin_galois_prop_of_mvpoly_poly_lem_208 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (PolynomialRingsNs782 : ConvexMeasureNs1988 n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, IsMvpolyPolyPropPred152 n c f ℂ (PolynomialRingsNs782 (.inr j)) (fun _ => True) (fun s => PolynomialRingsNs782 (.inl (j, .inl s))))
    (hC : ∀ j e, mvpolyPolyMvpolyDef_132 n c f ℂ (fun s => PolynomialRingsNs782 (.inl (j, .inl s))) e =
      PolynomialRingsNs782 (.inr j) * PolynomialRingsNs782 (.inl (j, .inr e)))
    (mvpoly_poly_tot_deg_le_lem_206 : ∏ j, PolynomialRingsNs782 (.inr j) = map (Int.castRingHom ℂ) Ψ) :
    MatrixLinearNs134 (mvpolyPolyMvpolyDef_398 n r Ψ c f PolynomialRingsNs782) (submoduleDef_8 PolynomialRingsNs782) := by
  have hφ : ∀ v : ConvexMeasureNs106 PolynomialRingsNs782, (aeval (R := ℤ) (submoduleDef_8 PolynomialRingsNs782)).toRingHom (X v) = (PolynomialRingsNs782 v.1).coeff v.2 :=
    fun v => by simp [submoduleDef_8]
  have hT := artin_galois_eq_of_mvpoly_poly_lem_254 PolynomialRingsNs782 _ hφ
  have hint : ((aeval (R := ℤ) (submoduleDef_8 PolynomialRingsNs782)).toRingHom).comp
      (Int.castRingHom (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  intro p hp
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, hm, rfl⟩) | ⟨m, rfl⟩
  · change (aeval (R := ℤ) (submoduleDef_8 PolynomialRingsNs782)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_mul, artin_galois_eq_of_mvpoly_poly_lem_256]
    simp only [hT]
    rw [hC, sub_self]
    simp
  · have h_step_hyp_18768 : (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).Monic := (hP j).2.2.1
    have hsupp : ∀ m ∈ (PolynomialRingsNs782 (mvpolyPolyDef_366 j)).support, m 1 = 0 :=
      (hP j).2.1 (.inr (.inr 2)) (by simp [IsMvpolyPolyEqPred124])
    have key : (PolynomialRingsNs782 (mvpolyPolyDef_366 j)).coeff (Finsupp.single 0 (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).natDegree) = 1 := by
      rw [coeff_eq_of_mvpoly_poly_lem_366 _ hsupp]; exact h_step_hyp_18768.coeff_natDegree
    simp only [map_sub, aeval_X, map_one, submoduleDef_8]
    rw [hm, key, sub_self]
  · change (aeval (R := ℤ) (submoduleDef_8 PolynomialRingsNs782)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_prod]
    simp only [hT]
    rw [MvPolynomial.map_map, hint, mvpoly_poly_tot_deg_le_lem_206, sub_self]
    simp

theorem supp_mem_of_mvpoly_poly_lem_28 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : ConvexMeasureNs106 PolynomialRingsNs782 → F) (m : Fin 2 →₀ ℕ) :
    (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t)).coeff m =
      if h : m ∈ (PolynomialRingsNs782 t).support then u ⟨t, ⟨m, h⟩⟩ else 0 := by
  rw [coeff_map, mvpolyPolyMvpolyDef_308, coeff_sum, map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun artin_galois_exists_lem_376 => hb (Subtype.ext artin_galois_exists_lem_376)), map_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (show ¬ ((b : Fin 2 →₀ ℕ) = m) from fun artin_galois_exists_lem_376 => h (artin_galois_exists_lem_376 ▸ b.2)), map_zero]

theorem supp_subset_of_mvpoly_poly_lem_12 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : ConvexMeasureNs106 PolynomialRingsNs782 → F) : (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t)).support ⊆ (PolynomialRingsNs782 t).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, supp_mem_of_mvpoly_poly_lem_28] at hm
  by_contra h
  rw [dif_neg h] at hm
  exact hm rfl

theorem coeff_eq_of_mvpoly_poly_lem_58 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) (i : ℕ) :
    (mvpolyPolyMvpolyDef_432 P).coeff i = P.coeff (Finsupp.single 0 i) := by
  have hm : ∀ m ∈ P.support, m = Finsupp.single 0 (m 0) := by
    intro m hm'
    ext j
    fin_cases j <;> simp [hP m hm']
  have h_abs_hyp_36 : ∀ m ∈ P.support, (aeval ![Polynomial.X, 0] (monomial m (P.coeff m))).coeff i =
      if m = Finsupp.single 0 i then P.coeff m else 0 := by
    intro m hm'
    rw [hm m hm', aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = m 0
    · subst hi; simp
    · rw [if_neg hi, if_neg]
      intro he
      exact hi (by simpa using (congrArg (fun x => x 0) he).symm)
  conv_lhs => rw [mvpolyPolyMvpolyDef_432, P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem tot_deg_le_of_mvpoly_poly_lem_22 {τ K0 : Type} [CommRing K0] (PolynomialRingsNs782 : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : ConvexMeasureNs106 PolynomialRingsNs782 → F) : (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 t)).totalDegree ≤ (PolynomialRingsNs782 t).totalDegree :=
  Finset.sup_mono (supp_subset_of_mvpoly_poly_lem_12 PolynomialRingsNs782 t u)


theorem prod_eq_of_mvpoly_poly_lem (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (PolynomialRingsNs782 : ConvexMeasureNs1988 n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, IsMvpolyPolyPropPred152 n c f ℂ (PolynomialRingsNs782 (.inr j)) (fun _ => True) (fun s => PolynomialRingsNs782 (.inl (j, .inl s))))
    (F : Type) [Field F] (u : ConvexMeasureNs106 PolynomialRingsNs782 → F) (hu : MatrixLinearNs134 (mvpolyPolyMvpolyDef_398 n r Ψ c f PolynomialRingsNs782) u) :
    ∏ j, map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j)) = map (Int.castRingHom F) Ψ ∧
    ∀ j, IsMvpolyPolyPropPred152 n c f F (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j)))
      (fun q => q = 0 ∨ ∃ v, q = u v)
      (fun s => map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inl s)))) := by
  have hint : ((aeval (R := ℤ) u).toRingHom).comp
      (Int.castRingHom (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) = Int.castRingHom F := RingHom.ext_int _ _
  refine ⟨?_, fun j => ?_⟩
  · have witt_subspace_eq_zero_lem_174 : map (aeval u).toRingHom
        (∏ j, mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) - map (Int.castRingHom (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ)) Ψ) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inr ⟨m, rfl⟩)).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_prod, MvPolynomial.map_map, hint] at witt_subspace_eq_zero_lem_174
    exact witt_subspace_eq_zero_lem_174
  refine ⟨fun s => ?_, fun s hs m hm => ?_, ?_, ?_, fun e => ?_⟩
  · refine ⟨(tot_deg_le_of_mvpoly_poly_lem_22 PolynomialRingsNs782 _ u).trans ((hP j).1 s).1, fun m => ?_⟩
    rw [supp_mem_of_mvpoly_poly_lem_28]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact (hP j).2.1 s hs m (supp_subset_of_mvpoly_poly_lem_12 PolynomialRingsNs782 _ u hm)
  · have huni : ∀ m ∈ (PolynomialRingsNs782 (mvpolyPolyDef_366 j)).support, m 1 = 0 := (hP j).2.1 (.inr (.inr 2)) rfl
    have h_step_hyp_18768 : (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).Monic := (hP j).2.2.1
    have core_arithmetic_eq_lem_3242 : (PolynomialRingsNs782 (mvpolyPolyDef_366 j)).coeff (Finsupp.single 0 (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).natDegree) = 1 := by
      rw [← coeff_eq_of_mvpoly_poly_lem_58 _ huni]
      exact h_step_hyp_18768.coeff_natDegree
    have hmem : Finsupp.single 0 (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).natDegree ∈ (PolynomialRingsNs782 (mvpolyPolyDef_366 j)).support := by
      rw [MvPolynomial.mem_support_iff, core_arithmetic_eq_lem_3242]
      exact one_ne_zero
    have hu1 : u ⟨mvpolyPolyDef_366 j, ⟨_, hmem⟩⟩ = 1 := by
      have := hu _ (Or.inl (Or.inr ⟨j, ⟨_, hmem⟩, rfl, rfl⟩))
      simpa [sub_eq_zero] using this
    have h_mem_hyp_582 : ∀ m ∈ (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (mvpolyPolyDef_366 j))).support, m 1 = 0 :=
      fun m hm => huni m (supp_subset_of_mvpoly_poly_lem_12 PolynomialRingsNs782 _ u hm)
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).natDegree
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      change (mvpolyPolyMvpolyDef_432 (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (mvpolyPolyDef_366 j)))).coeff i = 0
      rw [coeff_eq_of_mvpoly_poly_lem_58 _ h_mem_hyp_582, supp_mem_of_mvpoly_poly_lem_28, dif_neg]
      intro hmi
      have h0 : (mvpolyPolyMvpolyDef_432 (PolynomialRingsNs782 (mvpolyPolyDef_366 j))).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_eq_of_mvpoly_poly_lem_58 _ huni] at h0
      exact (MvPolynomial.mem_support_iff.mp hmi) h0
    · change (mvpolyPolyMvpolyDef_432 (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (mvpolyPolyDef_366 j)))).coeff _ = 1
      rw [coeff_eq_of_mvpoly_poly_lem_58 _ h_mem_hyp_582, supp_mem_of_mvpoly_poly_lem_28, dif_pos hmem]
      exact hu1
  · have hle : (map (aeval u).toRingHom (mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inl (.inr (.inr 0)))))).totalDegree ≤
        (PolynomialRingsNs782 (.inl (j, .inl (.inr (.inr 0))))).totalDegree :=
      tot_deg_le_of_mvpoly_poly_lem_22 PolynomialRingsNs782 _ u
    have hlt := (hP j).2.2.2.1
    simp only at hlt ⊢
    omega
  · have witt_subspace_eq_zero_lem_174 : map (aeval u).toRingHom
        (mvpolyPolyMvpolyDef_132 n c f (MvPolynomial (ConvexMeasureNs106 PolynomialRingsNs782) ℤ) (fun s => mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inl s))) e -
          mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inr j) * mvpolyPolyMvpolyDef_308 PolynomialRingsNs782 (.inl (j, .inr e))) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inl (Or.inl ⟨j, e, m, rfl⟩))).trans ?_
      simp
    rw [map_sub, sub_eq_zero, artin_galois_eq_of_mvpoly_poly_lem_256, map_mul] at witt_subspace_eq_zero_lem_174
    rw [witt_subspace_eq_zero_lem_174]
    exact dvd_mul_right _ _


theorem artin_galois_prop_of_mvpoly_poly_lem_446 {σ : Type} [Fintype σ] (I : Set (MvPolynomial σ ℤ)) (u : σ → ℂ)
    (hu : MatrixLinearNs134 I u) : ∃ w : σ → AlgebraicClosure ℚ, MatrixLinearNs134 I w := by
  let J : Ideal (MvPolynomial σ ℚ) := Ideal.span (map (algebraMap ℤ ℚ) '' I)
  have matrix_eq_zero_lem_168 : J ≠ ⊤ := by
    intro matrix_eq_zero_lem_168
    have hle : J ≤ RingHom.ker (aeval (R := ℚ) u).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap]
      exact hu p hp
    have h1 : (1 : MvPolynomial σ ℚ) ∈ RingHom.ker (aeval (R := ℚ) u).toRingHom :=
      hle (matrix_eq_zero_lem_168 ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, h_step_hyp_7114⟩ := Ideal.exists_le_maximal J matrix_eq_zero_lem_168
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun p hp => ?_⟩
  have h_le_hyp_14680 : map (algebraMap ℤ ℚ) p ∈ M := h_step_hyp_7114 (Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [hx] at h_le_hyp_14680
  have h2 := h_le_hyp_14680 x rfl
  rwa [aeval_map_algebraMap] at h2

theorem mvpoly_poly_ideal_exists_lem_2 {k : Type} [Field k] {a b : MvPolynomial (Fin 2) k} (h : a ∣ b) (hb : b ≠ 0) :
    a.totalDegree ≤ b.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [totalDegree_mul_of_isDomain ha hc]; omega

theorem matrix_linear_prop_of_matrix_lem (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : Bounded2 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (h_eq_hyp_3550 : Ψ ≠ 0) (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (coreArithmeticDef_438 n : ℤ))
    (Φ : Fin r → MvPolynomial (Fin 2) ℂ) (mvpoly_poly_tot_deg_le_lem_206 : ∏ j, Φ j = map (Int.castRingHom ℂ) Ψ)
    (P : Fin r → ConvexMeasureStruct n → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, IsMvpolyPolyPropPred152 n c f ℂ (Φ j) (fun _ => True) (P j)) :
    ∃ (σ : Type) (_ : Fintype σ) (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ polynomialRingsDef_480 n ^ 4 ∧
      (∀ p ∈ I, Sized2 (polynomialRingsDef_480 n ^ 4) ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) p) ∧
      (∃ u : σ → AlgebraicClosure ℚ, MatrixLinearNs134 I u) ∧
      ∀ (F : Type) [Field F] (u : σ → F), MatrixLinearNs134 I u →
        ∃ (Φ' : Fin r → MvPolynomial (Fin 2) F) (P' : Fin r → ConvexMeasureStruct n → MvPolynomial (Fin 2) F),
          ∏ j, Φ' j = map (Int.castRingHom F) Ψ ∧
          ∀ j, IsMvpolyPolyPropPred152 n c f F (Φ' j) (fun q => q = 0 ∨ ∃ v, q = u v) (P' j) := by
  have hD : polynomialRingsDef_480 n ≤ IsPrimeAbsExistsPred2 n := by
    have h1 : 1 ≤ polynomialRingsDef_12 n := by unfold polynomialRingsDef_12; omega
    unfold IsPrimeAbsExistsPred2; nlinarith
  have h_le_hyp_7018 : n ≤ polynomialRingsDef_480 n := by
    unfold polynomialRingsDef_480
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_step_hyp_50958 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h0
    apply h_eq_hyp_3550
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h0, map_zero]
  have h_step_hyp_54754 : ∀ j, (Φ j).totalDegree ≤ IsPrimeAbsExistsPred2 n := by
    intro j
    have h1 : Φ j ∣ map (Int.castRingHom ℂ) Ψ :=
      mvpoly_poly_tot_deg_le_lem_206 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := mvpoly_poly_ideal_exists_lem_2 h1 h_step_hyp_50958
    have h3 : (map (Int.castRingHom ℂ) Ψ).totalDegree ≤ Ψ.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have h4 := hΨ.1
    omega
  have h_eq_hyp_4600 : ∀ j e, ∃ C, mvpolyPolyMvpolyDef_132 n c f ℂ (P j) e = Φ j * C ∧ C.totalDegree ≤ IsPrimeAbsExistsPred2 n := by
    intro j e
    obtain ⟨C, h1, h2⟩ := mvpoly_poly_exists_lem_2 _ _ ((hP j).2.2.2.2 e)
    exact ⟨C, h1, h2.trans (tot_deg_le_of_mvpoly_poly_lem_234 n c f ℂ (P j) (fun s => ((hP j).1 s).1) hf1 hn e)⟩
  choose C val_fld_5610 val_fld_1540 using h_eq_hyp_4600
  let PolynomialRingsNs782 : ConvexMeasureNs1988 n r → MvPolynomial (Fin 2) ℂ :=
    Sum.elim (fun x => Sum.elim (P x.1) (C x.1) x.2) Φ
  have IsPolyCoeffNatDegLePred6 : ∀ t, (PolynomialRingsNs782 t).totalDegree ≤ IsPrimeAbsExistsPred2 n := by
    rintro (⟨j, s | e⟩ | j)
    · exact (((hP j).1 s).1).trans hD
    · exact val_fld_1540 j e
    · exact h_step_hyp_54754 j
  refine ⟨ConvexMeasureNs106 PolynomialRingsNs782, inferInstance, mvpolyPolyMvpolyDef_398 n r Ψ c f PolynomialRingsNs782, card_le_of_mvpoly_poly_lem_28 n r PolynomialRingsNs782 IsPolyCoeffNatDegLePred6 hn hr,
    artin_galois_mem_of_mvpoly_poly_lem_130 n r Ψ c f PolynomialRingsNs782 IsPolyCoeffNatDegLePred6 hn hr hΨ hc hf1 hf2,
    artin_galois_prop_of_mvpoly_poly_lem_446 _ (submoduleDef_8 PolynomialRingsNs782) (artin_galois_prop_of_mvpoly_poly_lem_208 n r Ψ c f PolynomialRingsNs782 hP val_fld_5610 mvpoly_poly_tot_deg_le_lem_206), fun F _ u hu => ?_⟩
  obtain ⟨h1, h2⟩ := prod_eq_of_mvpoly_poly_lem n r Ψ c f PolynomialRingsNs782 hP F u hu
  exact ⟨_, _, h1, h2⟩


end MatrixLinearNs1170


theorem MatrixLinearNs1170 : IsWittSubspaceExistsPred2 := by
  intro F _ _ n Ψ c s b x y hF G f hG hf h_step_hyp_5896
  have hn := MatrixLinearNs1170.artin_galois_le_of_mvpoly_poly_lem_34 hF
  have h_eq_hyp_3550 : Ψ ≠ 0 := by
    intro h0
    have hirr := hF.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
    rw [h0, map_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨r, hr, Φ, mvpoly_poly_tot_deg_le_lem_206, h_eq_hyp_6184⟩ := h_step_hyp_5896
  have hA : ∀ j, ∃ P, MatrixLinearNs1170.IsMvpolyPolyPropPred152 n c f ℂ (Φ j) (fun _ => True) P :=
    fun j => MatrixLinearNs1170.artin_galois_exists_of_mvpoly_poly_lem_14 n c f ℂ (Φ j) _ (h_eq_hyp_6184 j)
  choose P hP using hA
  obtain ⟨σ, hσ, I, hcard, log_height_finrank_log_le_lem_8, hz, h_step_hyp_16948⟩ :=
    MatrixLinearNs1170.matrix_linear_prop_of_matrix_lem n r Ψ c f hn hr hF.size.1 hF.size.2 h_eq_hyp_3550 hf.2.1 hf.2.2 Φ mvpoly_poly_tot_deg_le_lem_206 P hP
  obtain ⟨E, val_fld_2826, val_fld_1674, u, ⟨IsPolyCoeffNatDegLePred6, hdisc⟩, hu, hh⟩ :=
    hG (polynomialRingsDef_480 n ^ 4) ((polynomialRingsDef_480 n ^ 4 : ℕ) : ℝ) σ I hcard (by positivity) log_height_finrank_log_le_lem_8 hz
  obtain ⟨Φ', P', h_step_hyp_43992, hP'⟩ := h_step_hyp_16948 E u hu
  refine ⟨E, val_fld_2826, val_fld_1674, ⟨?_, ?_⟩, r, hr, Φ', h_step_hyp_43992, fun j =>
    MatrixLinearNs1170.artin_galois_prop_of_mvpoly_poly_lem_176 n c f E (Φ' j) _ (P' j) (MatrixLinearNs1170.tensor_liouville_le_lem_128 (hP' j) ?_)⟩
  · unfold polynomialRingsDef_988; exact IsPolyCoeffNatDegLePred6.trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine hdisc.trans (le_of_eq ?_); unfold polynomialRingsDef_988; push_cast; ring
  · rintro q (rfl | ⟨v, rfl⟩)
    · rw [logHeight₁_zero]; positivity
    · exact (hh v).trans (le_of_eq (by unfold polynomialRingsDef_988; push_cast; ring))


end Arithmetic2.LevelSeven.Field
