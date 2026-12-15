import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable [PolynomialRingsNs10]

section lists

private theorem matrix_linear_eq_lem_13330 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_mem_lem_1096 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [matrix_linear_eq_lem_13330, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_le_lem_984 (hn : 0 < n) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) : CoreArithmeticNs200.primeDef_182 ι κ φ n s l
    ≤ n := by
  rcases l with m | c | detDef_26 | matrix_linear_ne_zero_lem_760 | u <;> simp [CoreArithmeticNs200.primeDef_182] <;> omega

theorem matrix_linear_mem_lem_2324 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) ∈ (CoreArithmeticNs200.IsAbsLePred146 κ i : Finset
        (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s)) := by
  simp [CoreArithmeticNs200.IsAbsLePred146]

theorem abs_lt_lem_134 {i j : Fin s} (h : j ≤ i) : (CoreArithmeticNs200.IsAbsLePred146 κ j : Finset (CoreArithmeticNs200.PolynomialRingsNs2322 ι
    κ φ s)) ⊆ CoreArithmeticNs200.IsAbsLePred146 κ i := by
  intro l hl
  rcases l with m | c | detDef_26 | ⟨j', m⟩ | u <;> simp [CoreArithmeticNs200.IsAbsLePred146] at hl ⊢
  exact hl.trans h

theorem mvpoly_poly_abs_le_lem_34 (i : Fin s) : (CoreArithmeticNs200.absDef_566 κ : Finset (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s)) ⊆
    CoreArithmeticNs200.IsAbsLePred146 κ i := by
  intro l hl
  rcases l with m | c | detDef_26 | ⟨j', m⟩ | u
      <;> simp [CoreArithmeticNs200.IsAbsLePred146, CoreArithmeticNs200.absDef_566] at hl ⊢

def absMvpolyPolyDef_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def mvpolyPolyDef_418 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem matrix_linear_eq_of_mvpoly_poly_lem_350 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) :
    eval (fun a => w (e.symm a)) (absMvpolyPolyDef_2 e ρ u i l) = mvpolyPolyDef_418 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [absMvpolyPolyDef_2, mvpolyPolyDef_418] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem matrix_linear_prop_of_mvpoly_poly_lem_36 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k + 1)) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) :
    CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = mvpolyPolyDef_418 ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [artinGaloisDef_864, mvpolyPolyDef_418]; split_ifs <;> rfl)

theorem matrix_linear_prop_of_mvpoly_poly_lem_214 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) :
    mvpolyPolyDef_418 ρ u i z l ≡ CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [mvpolyPolyDef_418, CoreArithmeticNs200.matrixDef_224]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem matrix_linear_prop_of_mvpoly_poly_lem_110 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) (hl : l ∈ (CoreArithmeticNs200.IsAbsLePred146 κ j :
        Finset (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s))) :
    CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inl j)) l = CoreArithmeticNs200.matrixDef_224 (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [CoreArithmeticNs200.IsAbsLePred146] at hl; simp [CoreArithmeticNs200.matrixDef_224, hl, hl.trans h])

theorem matrix_linear_prop_of_mvpoly_poly_lem_426 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) (hl : l ∈ (CoreArithmeticNs200.absDef_566 κ : Finset
        (CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s))) :
    CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u (.inl ()) l = CoreArithmeticNs200.matrixDef_224 (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [CoreArithmeticNs200.absDef_566] at hl <;> rfl

theorem matrix_linear_prop_of_mvpoly_poly_lem_188 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ} (hy :
        CoreArithmeticNs200.IsSubmodulePrimeEqPred p n y' (CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u))
    {v w : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)} {l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s}
    (h : CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u v l = CoreArithmeticNs200.matrixDef_224 (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ CoreArithmeticNs200.primeDef_182 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l))

end spec

section log_card_le_lem_176

private theorem polynomial_rings_le_lem_1282 {k : ℕ} (hk : 1 ≤ k) : 0 < CoreArithmeticNs200.polynomialRingsDef_1178 k := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold CoreArithmeticNs200.polynomialRingsDef_1178
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos core_arithmetic_exists_lem_758 2))

private theorem matrix_linear_le_lem_2024 {k : ℕ} (hk : 1 ≤ k) : CoreArithmeticNs200.polynomialRingsDef_1178 k / (k : ℝ) ^ 2 ≤ 1 := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ schemes_curves_mem_lem_272
  rw [div_le_one (by linarith)]
  unfold CoreArithmeticNs200.polynomialRingsDef_1178
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem matrix_linear_le_lem_602 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : CoreArithmeticNs200.polynomialRingsDef_958 k s 1 ≤
    CoreArithmeticNs200.polynomialRingsDef_958 k s j := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold CoreArithmeticNs200.polynomialRingsDef_958
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold CoreArithmeticNs200.polynomialRingsDef_1106; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (polynomial_rings_le_lem_1282 hk).le (sq_nonneg _)) (matrix_linear_le_lem_2024 hk) (by omega)

end log_card_le_lem_176

end ExplicitBounds.MatrixLinearNs2654
