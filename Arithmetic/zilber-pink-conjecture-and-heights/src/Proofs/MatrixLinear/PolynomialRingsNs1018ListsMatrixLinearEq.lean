import Proofs.PolynomialRings.PolynomialRingsNs1018ArtinGaloisNs674
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable [PolynomialRingsNs10]

section lists

theorem matrix_linear_eq_lem_13974 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem matrix_linear_eq_lem_13330 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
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

section generic
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem matrix_linear_eq_zero_lem_740 (h1 : SchemesCurvesNs34) (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : 0 ≤ IsConvexMeasureLePred102 p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem matrix_linear_eq_zero_lem_40 (h1 : SchemesCurvesNs34) {x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)} (h : submoduleAbsDef_12 p dep N y x' ≤ submoduleAbsDef_12 p dep N y x) :
    IsConvexMeasureLePred102 p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem matrix_linear_le_lem_2100 (h1 : SchemesCurvesNs34) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    IsConvexMeasureLePred102 p dep N y x x'' ≤ IsConvexMeasureLePred102 p dep N y x x' + IsConvexMeasureLePred102 p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem matrix_linear_le_lem_1974 (h1 : SchemesCurvesNs34) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    IsConvexMeasureLePred102 p dep N y x (x' ⊓ x'') ≤ IsConvexMeasureLePred102 p dep N y x x' + IsConvexMeasureLePred102 p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem matrix_linear_le_lem_674 (h1f : PrimeStruct64) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    submoduleAbsDef_12 p dep N y (.atom (.t v T θ)) ≤ submoduleAbsDef_12 p dep N y (.atom (.t w T' θ)) := by
  show (submoduleDef_36 dep _ (wittDef_82 p _ (y v)) (wittSubspaceDef_564 T) (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype ≤
    (submoduleDef_36 dep _ (wittDef_82 p _ (y w)) (wittSubspaceDef_564 T') (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem matrix_linear_le_lem_458 {x₀ b : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)} {l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V))} (hb : b ∈ l) :
    submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) ≤ submoduleAbsDef_12 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submoduleAbsDef_12 p dep N y a ⊓ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ t) ≤ submoduleAbsDef_12 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem matrix_linear_eq_lem_9232 {r : WittSubspaceNs74 ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * IsConvexMeasureLePred102 p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (IsConvexMeasureLePred102 p dep N y r.S f.P + IsConvexMeasureLePred102 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, IsConvexMeasureLePred102 p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, IsConvexMeasureLePred102 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * IsConvexMeasureLePred102 p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (IsConvexMeasureLePred102 p dep N y r.S f.P + IsConvexMeasureLePred102 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    matrix_linear_eq_lem_13974 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => IsConvexMeasureLePred102 p dep N y r.S f.P + IsConvexMeasureLePred102 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end generic

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_le_lem_984 (hn : 0 < n) (l : CombinatoricsGraphNs618 ι κ φ s) : absDef_140 ι κ φ n s l ≤ n := by
  rcases l with m | c | detDef_26 | matrix_linear_ne_zero_lem_760 | u <;> simp [absDef_140] <;> omega

theorem matrix_linear_mem_lem_2324 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : CombinatoricsGraphNs618 ι κ φ s) ∈ (IsAbsLePred118 κ i : Finset (CombinatoricsGraphNs618 ι κ φ s)) := by
  simp [IsAbsLePred118]

theorem abs_lt_lem_134 {i j : Fin s} (h : j ≤ i) : (IsAbsLePred118 κ j : Finset (CombinatoricsGraphNs618 ι κ φ s)) ⊆ IsAbsLePred118 κ i := by
  intro l hl
  rcases l with m | c | detDef_26 | ⟨j', m⟩ | u <;> simp [IsAbsLePred118] at hl ⊢
  exact hl.trans h

theorem mvpoly_poly_abs_le_lem_34 (i : Fin s) : (absDef_418 κ : Finset (CombinatoricsGraphNs618 ι κ φ s)) ⊆ IsAbsLePred118 κ i := by
  intro l hl
  rcases l with m | c | detDef_26 | ⟨j', m⟩ | u <;> simp [IsAbsLePred118, absDef_418] at hl ⊢

def absMvpolyPolyDef_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    CombinatoricsGraphNs618 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def mvpolyPolyDef_418 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    CombinatoricsGraphNs618 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem matrix_linear_eq_of_mvpoly_poly_lem_350 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : CombinatoricsGraphNs618 ι κ φ s) :
    eval (fun a => w (e.symm a)) (absMvpolyPolyDef_2 e ρ u i l) = mvpolyPolyDef_418 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [absMvpolyPolyDef_2, mvpolyPolyDef_418] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem matrix_linear_prop_of_mvpoly_poly_lem_36 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (l : CombinatoricsGraphNs618 ι κ φ s) :
    artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = mvpolyPolyDef_418 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [artinGaloisDef_864, mvpolyPolyDef_418]; split_ifs <;> rfl)

theorem matrix_linear_prop_of_mvpoly_poly_lem_214 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : CombinatoricsGraphNs618 ι κ φ s) :
    mvpolyPolyDef_418 ρ u i z l ≡ artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [mvpolyPolyDef_418, artinGaloisDef_864]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem matrix_linear_prop_of_mvpoly_poly_lem_110 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : CombinatoricsGraphNs618 ι κ φ s) (hl : l ∈ (IsAbsLePred118 κ j : Finset (CombinatoricsGraphNs618 ι κ φ s))) :
    artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl j)) l = artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [IsAbsLePred118] at hl; simp [artinGaloisDef_864, hl, hl.trans h])

theorem matrix_linear_prop_of_mvpoly_poly_lem_426 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : CombinatoricsGraphNs618 ι κ φ s) (hl : l ∈ (absDef_418 κ : Finset (CombinatoricsGraphNs618 ι κ φ s))) :
    artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inl ()) l = artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [absDef_418] at hl <;> rfl

theorem matrix_linear_prop_of_mvpoly_poly_lem_188 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ} (hy : TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u))
    {v w : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)} {l : CombinatoricsGraphNs618 ι κ φ s}
    (h : artinGaloisDef_864 (s := s) (k := k) n z ρ u v l = artinGaloisDef_864 (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_of_mvpoly_poly_lem_90 (h1f : PrimeStruct64) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ}
    (hy : TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u)) (i : Fin s) :
    submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (absDef_304 (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 (ι := ι) (φ := φ) (k := k) κ n i) :=
  matrix_linear_le_lem_674 h1f (mvpoly_poly_abs_le_lem_34 i) (fun l hl => matrix_linear_prop_of_mvpoly_poly_lem_188 hn hy (matrix_linear_prop_of_mvpoly_poly_lem_426 z ρ u i l hl))

theorem matrix_linear_prop_of_mvpoly_poly_lem_172 (h1f : PrimeStruct64) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ}
    (hy : TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 (ι := ι) (φ := φ) (k := k) κ n i) :=
  matrix_linear_le_lem_674 h1f (abs_lt_lem_134 h) (fun l hl => matrix_linear_prop_of_mvpoly_poly_lem_188 hn hy (matrix_linear_prop_of_mvpoly_poly_lem_110 z ρ u h l hl))

theorem matrix_linear_prop_of_mvpoly_poly_lem_344 (h1f : PrimeStruct64) (h2 : ArtinGaloisNs674) (hL : ConvexMeasureConeNs24 ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : PolynomialRingsNs10.sz k < p) {N : ℝ} (hN : (PolynomialRingsNs10.sz k : ℝ) ≤ N)
    {y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ} (hy : TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_1168 (ι := ι) (φ := φ) (k := k) κ n i) ≤
      submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < PolynomialRingsNs10.sz k := by exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  have h_le_hyp_1950 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_step_hyp_31558 : PolynomialRingsNs10.measurableDef_6 (Fintype.card ι) n (polynomialRingsDef_390 k s) < p := lt_trans hL.measurableDef_6 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((polynomialRingsDef_390 k s : ℕ) : ℝ) * (artinGaloisDef_1422 k s * N) := by
    have h0 : (k : ℝ) / artinGaloisDef_1422 k s ≤ polynomialRingsDef_390 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have IsPolyCoeffNatDegLePred6 : ∀ l, (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [absMvpolyPolyDef_2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [absMvpolyPolyDef_2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [absMvpolyPolyDef_2]
  intro q hq
  change (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) ∈ submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
    (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inr (.inl i)))) (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (artinGaloisDef_1422 k s * N)
  have hQ : (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 N :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_40.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ PolynomialRingsNs10.measurableDef_6 (Fintype.card ι) n (polynomialRingsDef_390 k s)) →
      (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) ∈ submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) fun l => eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l)) (wittSubspaceDef_564 (IsAbsLePred118 κ i))
        (artinGaloisDef_1422 k s * N + artinGaloisDef_1422 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (fourCycleEndpoints ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (matrixLinearDef_164 ι n s k + 1) := polynomialRingsDef_1156 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_step_hyp_25444 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ l, eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l) =
        artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [matrix_linear_prop_of_mvpoly_poly_lem_36, h_step_hyp_25444]
      exact matrix_linear_eq_of_mvpoly_poly_lem_350 (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold polynomialRingsDef_1168 at hq
    have hmem := matrix_linear_le_lem_458 (p := p) (dep := absDef_140 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) ∈ submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
      (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inr (.inr (i, g))))) (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (2 * artinGaloisDef_1422 k s * N) at hmem
    have h3 := h1f p (absDef_140 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l)) (IsAbsLePred118 κ i) (IsAbsLePred118 κ i) (2 * artinGaloisDef_1422 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ absDef_140 ι κ φ n s l]
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l))) subset_rfl hmem
    rwa [show 2 * artinGaloisDef_1422 k s * N = artinGaloisDef_1422 k s * N + artinGaloisDef_1422 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (polynomialRingsDef_390 k s) p h_step_hyp_31558 (MatrixLinearNs370.AlgClosureLoc6 p) (CombinatoricsGraphNs618 ι κ φ s) (absDef_140 ι κ φ n s)
    (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i) k (IsAbsLePred118 κ i) N (artinGaloisDef_1422 k s * N) (artinGaloisDef_1422 k s * N) q (witt_subspace_le_lem_984 hn) IsPolyCoeffNatDegLePred6
    (mul_pos hθ h_le_hyp_1950) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (absDef_140 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (IsAbsLePred118 κ i) (IsAbsLePred118 κ i) (artinGaloisDef_1422 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ n s l]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_350]
  exact ((matrix_linear_prop_of_mvpoly_poly_lem_214 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l))

end main

section IsValIffPred12

def matrixLinearDef_978 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k)
def coreArithmeticDef_1016 (k s : ℕ) : ℝ := 1 / ((PolynomialRingsNs10.sz k : ℝ) * (mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k))

private theorem polynomial_rings_le_lem_1282 {k : ℕ} (hk : 1 ≤ k) : 0 < polynomialRingsDef_244 k := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold polynomialRingsDef_244
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos core_arithmetic_exists_lem_758 2))

theorem matrix_linear_le_lem_2024 {k : ℕ} (hk : 1 ≤ k) : polynomialRingsDef_244 k / (k : ℝ) ^ 2 ≤ 1 := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ schemes_curves_mem_lem_272
  rw [div_le_one (by linarith)]
  unfold polynomialRingsDef_244
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem matrix_linear_lt_lem_214 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvpoly_poly_coeff_le_lem_92 k s j := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvpoly_poly_coeff_le_lem_92
  rw [if_neg hj]
  apply mul_pos
  · unfold mvpoly_poly_tot_deg_eq_lem_16
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) core_arithmetic_exists_lem_758))
  · exact pow_pos (div_pos (polynomial_rings_le_lem_1282 hk) (pow_pos core_arithmetic_exists_lem_758 2)) _

theorem matrix_linear_le_lem_602 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvpoly_poly_coeff_le_lem_92 k s 1 ≤ mvpoly_poly_coeff_le_lem_92 k s j := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvpoly_poly_coeff_le_lem_92
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvpoly_poly_tot_deg_eq_lem_16; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (polynomial_rings_le_lem_1282 hk).le (sq_nonneg _)) (matrix_linear_le_lem_2024 hk) (by omega)

end IsValIffPred12

theorem matrix_linear_le_lem_1420 : IsMvpolyPolyPrimeLePred54 := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN prop_fld_854 hy core_arithmetic_prop_of_abs_lem_6
    val_fld_2332 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := polynomial_rings_le_lem_1282 hk
  have hc1 : 0 < mvpoly_poly_coeff_le_lem_92 k s 1 := matrix_linear_lt_lem_214 hk one_ne_zero
  have h_step_hyp_14068 : (0 : ℝ) < PolynomialRingsNs10.sz k := by exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  have hA : 0 ≤ matrixLinearDef_978 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ coreArithmeticDef_1016 k s := (one_div_pos.2 (mul_pos h_step_hyp_14068 (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n ⟨j, h⟩) (polynomialRingsDef_194 κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact matrix_linear_eq_zero_lem_740 h1 _ _
    · exact le_rfl
  have h_sum_eq_hyp_14 : ∀ i : Fin s, IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (absDef_304 κ n) = 0 :=
    fun i => matrix_linear_eq_zero_lem_40 h1 (matrix_linear_prop_of_mvpoly_poly_lem_90 h1f hn hy i)
  have val_fld_6544 : ∀ i j : Fin s, j ≤ i → IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (MatrixLinearNs2734 κ n j) = 0 :=
    fun i j h => matrix_linear_eq_zero_lem_40 h1 (matrix_linear_prop_of_mvpoly_poly_lem_172 h1f hn hy h)
  have h_step_hyp_57512 : ∀ i : Fin s, IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (polynomialRingsDef_1168 κ n i) = 0 :=
    fun i => matrix_linear_eq_zero_lem_40 h1 (matrix_linear_prop_of_mvpoly_poly_lem_344 h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (absDef_298 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (h_sum_eq_hyp_14 i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [absDef_298, dif_pos hjs, Finset.sum_range_succ]
      refine (matrix_linear_le_lem_1974 h1 _ _ _).trans ?_
      have h2' := matrix_linear_le_lem_2100 (p := p) (dep := absDef_140 ι κ φ n s) (N := N) (y := y') h1 (MatrixLinearNs2734 κ n i)
        (MatrixLinearNs2734 κ n ⟨j, hjs⟩) (polynomialRingsDef_194 κ n x ⟨j, hjs⟩)
      rw [val_fld_6544 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have core_arithmetic_exists_lem_630 : ∀ i : Fin s, r i ≤ matrixLinearDef_978 k * ∑ j ∈ Finset.range i, r j + coreArithmeticDef_1016 k s := by
    intro i
    rw [hrj i]
    have h_sum_le_hyp_90 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (matrix_linear_le_lem_1974 h1 _ _ _).trans ?_
      rw [h_sum_eq_hyp_14 i, add_zero]
      refine (matrix_linear_le_lem_1974 h1 _ _ _).trans ?_
      rw [h_step_hyp_57512 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := matrix_linear_eq_zero_lem_740 (p := p) (dep := absDef_140 ι κ φ n s) (N := N) (y := y') h1 (MatrixLinearNs2734 κ n i)
      (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)
    have h_step_hyp_61424 := matrix_linear_eq_zero_lem_740 (p := p) (dep := absDef_140 ι κ φ n s) (N := N) (y := y') h1 (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i)
    have hmem : polynomialRingsDef_996 κ n x i (absDef_298 κ n x i) ∈ (polynomialRingsDef_1060 ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)).pl.map fun f =>
        dp (polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) := by
      simp only [polynomialRingsDef_996, List.map_map, Function.comp_def, core_arithmetic_prop_of_abs_lem_6]
      exact sum_mem_lem_1096 _ _
    have h_eq_hyp_6812 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) - polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i)) *
          IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) *
          IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n) + 1 / (PolynomialRingsNs10.sz k : ℝ) := by
      have h := matrix_linear_eq_lem_9232 (dep := absDef_140 ι κ φ n s) (N := N) (y := y') (o := (.inl () : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))
        (dp := dp) (R := (PolynomialRingsNs10.sz k : ℝ))
        (D := IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨linear_recurrence_eq_lem_96, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨linear_recurrence_eq_lem_96, -, rfl⟩ := List.mem_map.1 hf
          exact matrix_linear_eq_zero_lem_40 h1 (matrix_linear_le_lem_674 h1f (Finset.singleton_subset_iff.2 (matrix_linear_mem_lem_2324 i i linear_recurrence_eq_lem_96))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have h_eq_hyp_1440 := val_fld_2332.2.1 i
    have h_eq_hyp_3058 := val_fld_2332.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (val_fld_2332.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : mvpoly_poly_coeff_le_lem_92 k s 1 ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) := matrix_linear_le_lem_602 hk (by omega)
    have hcpos : 0 < mvpoly_poly_coeff_le_lem_92 k s (i + 1) := matrix_linear_lt_lem_214 hk (by omega)
    have matrix_linear_eq_zero_lem_1192 : polynomialRingsDef_244 k ≠ 0 := he.ne'
    have h_ne_zero_hyp_1604 : mvpoly_poly_coeff_le_lem_92 k s 1 ≠ 0 := hc1.ne'
    have hR' : (PolynomialRingsNs10.sz k : ℝ) ≠ 0 := h_step_hyp_14068.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)
    set X := IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i)
    set D := IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)
    set CoreArithmeticNs3798 := ∑ j ∈ Finset.range i, r j
    set c := mvpoly_poly_coeff_le_lem_92 k s (i + 1)
    have h3 : c * polynomialRingsDef_244 k * X ≤ c * (k : ℝ) ^ 2 / 3 * CoreArithmeticNs3798 + 1 / (PolynomialRingsNs10.sz k : ℝ) := by
      have h4 : c * polynomialRingsDef_244 k * X ≤ (S0 - polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_61424
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * CoreArithmeticNs3798 := mul_le_mul h_eq_hyp_3058 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * polynomialRingsDef_244 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * polynomialRingsDef_244 k * (matrixLinearDef_978 k * CoreArithmeticNs3798 + coreArithmeticDef_1016 k s) = c * (k : ℝ) ^ 2 / 3 * CoreArithmeticNs3798 + c / ((PolynomialRingsNs10.sz k : ℝ) * mvpoly_poly_coeff_le_lem_92 k s 1) := by
      unfold matrixLinearDef_978 coreArithmeticDef_1016
      field_simp
    have e2 : 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ c / ((PolynomialRingsNs10.sz k : ℝ) * mvpoly_poly_coeff_le_lem_92 k s 1) := by
      rw [div_le_div_iff₀ h_step_hyp_14068 (mul_pos h_step_hyp_14068 hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_eq_hyp_6910 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + coreArithmeticDef_1016 k s ≤ (matrixLinearDef_978 k + 2) ^ j * coreArithmeticDef_1016 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ matrixLinearDef_978 k * ∑ j' ∈ Finset.range j, r j' + coreArithmeticDef_1016 k s := core_arithmetic_exists_lem_630 ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ matrixLinearDef_978 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := core_arithmetic_exists_lem_630 i
  have core_arithmetic_eq_lem_23628 := h_eq_hyp_6910 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by linarith : (0 : ℝ) ≤ matrixLinearDef_978 k + 2)
  have h_step_hyp_18696 : polynomialRingsDef_984 k s i / (PolynomialRingsNs10.sz k : ℝ) = (matrixLinearDef_978 k + 2) ^ ((i : ℕ) + 1) * coreArithmeticDef_1016 k s := by
    unfold polynomialRingsDef_984 matrixLinearDef_978 coreArithmeticDef_1016
    rw [mul_one_div, div_div]
    ring
  rw [h_step_hyp_18696, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
