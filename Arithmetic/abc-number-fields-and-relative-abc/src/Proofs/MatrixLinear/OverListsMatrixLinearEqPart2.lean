import Proofs.WittSubspace.OverWittSubspaceGen

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
variable [PolynomialRingsNs10]

namespace MatrixLinearListsNs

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
  {y : V → ι → WittSubspaceNs46 p}

theorem matrix_linear_eq_zero_lem_802 (h1 : MatrixLinearLinNs2) (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : 0 ≤ finrankDef_26 p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem matrix_linear_eq_zero_lem_882 (h1 : MatrixLinearLinNs2) {x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)}
    (h : submoduleAbsDef_22 p dep N y x' ≤ submoduleAbsDef_22 p dep N y x) :
    finrankDef_26 p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem matrix_linear_le_lem_2034 (h1 : MatrixLinearLinNs2) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    finrankDef_26 p dep N y x x'' ≤ finrankDef_26 p dep N y x x' + finrankDef_26 p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem matrix_linear_le_lem_1724 (h1 : MatrixLinearLinNs2) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    finrankDef_26 p dep N y x (x' ⊓ x'') ≤ finrankDef_26 p dep N y x x' + finrankDef_26 p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem matrix_linear_le_lem_1118 (hloc : PolynomialRingsNs1518) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    submoduleAbsDef_22 p dep N y (.atom (.t v T θ)) ≤ submoduleAbsDef_22 p dep N y (.atom (.t w T' θ)) := by
  show (submoduleDef_36 dep _ (y v) (wittSubspaceDef_564 T) (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype ≤
    (submoduleDef_36 dep _ (y w) (wittSubspaceDef_564 T') (θ * N)).comap (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem matrix_linear_le_lem_1576 {x₀ b : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)} {l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V))} (hb : b ∈ l) :
    submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) ≤ submoduleAbsDef_22 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submoduleAbsDef_22 p dep N y a ⊓ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ t) ≤ submoduleAbsDef_22 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end generic

theorem matrix_linear_eq_lem_9232 {ι V : Type} {len : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → ℝ} {r : WittSubspaceNs74 ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    matrix_linear_eq_lem_13974 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem witt_subspace_le_lem_984 (hn : 0 < n) (l : CombinatoricsGraphNs618 ι κ φ s) : absDef_140 ι κ φ n s l ≤ n := by
  rcases l with m | c | detDef_26 | matrix_linear_ne_zero_lem_760 | u <;> simp [absDef_140]; omega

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

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem matrix_linear_prop_of_mvpoly_poly_lem_96 {z : ι → WittSubspaceNs46 p} {ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)} {pl : ℕ → ι}
    {v w : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)} {l : CombinatoricsGraphNs618 ι κ Unit s}
    (h : IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl v l = IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl w l) :
    mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl v l = mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl w l := by
  simp only [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, h]

theorem matrix_linear_prop_of_mvpoly_poly_lem_126 (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : CombinatoricsGraphNs618 ι κ Unit s) (hl : l ∈ (IsAbsLePred118 κ j : Finset (CombinatoricsGraphNs618 ι κ Unit s))) :
    IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [IsAbsLePred118] at hl; simp [IsAbsMvpolyPolyLePred4, hl, hl.trans h])

theorem matrix_linear_prop_of_mvpoly_poly_lem_216 (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : CombinatoricsGraphNs618 ι κ Unit s) (hl : l ∈ (absDef_418 κ : Finset (CombinatoricsGraphNs618 ι κ Unit s))) :
    IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inl ()) l =
        IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [absDef_418] at hl <;> rfl

def IsMvpolyPolyAbsLePred12 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (i : Fin s) :
    CombinatoricsGraphNs618 ι κ Unit s → MvPolynomial (Fin d) (WittSubspaceNs46 p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_492 {d : ℕ} (e : ι ≃ Fin d) (z : ι → WittSubspaceNs46 p)
    (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (l : CombinatoricsGraphNs618 ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : WittSubspaceNs46 p)) (IsMvpolyPolyAbsLePred12 e ρ pl i l) =
      IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [IsMvpolyPolyAbsLePred12, IsAbsMvpolyPolyLePred4] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_478 {d : ℕ} (e : ι ≃ Fin d) {z : ι → WittSubspaceNs46 p}
    {ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : CombinatoricsGraphNs618 ι κ Unit s) :
    eval (fun a => z (e.symm a)) (IsMvpolyPolyAbsLePred12 e ρ pl i l) =
      IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [IsMvpolyPolyAbsLePred12, IsAbsMvpolyPolyLePred4] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_of_mvpoly_poly_lem_310 (hloc : PolynomialRingsNs1518) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
        (absDef_304 (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
          (MatrixLinearNs2734 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  matrix_linear_le_lem_1118 hloc (mvpoly_poly_abs_le_lem_34 i) (fun l hl => matrix_linear_prop_of_mvpoly_poly_lem_96 (matrix_linear_prop_of_mvpoly_poly_lem_216 z ρ pl i l hl))

theorem matrix_linear_prop_of_mvpoly_poly_lem_380 (hloc : PolynomialRingsNs1518) (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
        (MatrixLinearNs2734 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
          (MatrixLinearNs2734 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  matrix_linear_le_lem_1118 hloc (abs_lt_lem_134 h) (fun l hl => matrix_linear_prop_of_mvpoly_poly_lem_96 (matrix_linear_prop_of_mvpoly_poly_lem_126 z ρ pl h l hl))

theorem matrix_linear_prop_of_mvpoly_poly_lem_294 (h_mem_hyp_2074 : IsMvpolyPolyPrimeLePred12 PolynomialRingsNs10.measurableDef_6) (hL : ConvexMeasureConeNs24 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → WittSubspaceNs46 p} {ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : PolynomialRingsNs10.sz k < p) {N : ℝ}
    (hN : (PolynomialRingsNs10.sz k : ℝ) ≤ N)
    (i : Fin s) :
    submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
        (polynomialRingsDef_1168 (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
          (MatrixLinearNs2734 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < PolynomialRingsNs10.sz k := by exact_mod_cast
                                                       (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  have h_le_hyp_1950 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_step_hyp_31558 : PolynomialRingsNs10.measurableDef_6 (Fintype.card ι) n (polynomialRingsDef_390 k s) < p := lt_trans hL.measurableDef_6 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((polynomialRingsDef_390 k s : ℕ) : ℝ) * (artinGaloisDef_1422 k s * N) := by
    have h0 : (k : ℝ) / artinGaloisDef_1422 k s ≤ polynomialRingsDef_390 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have IsPolyCoeffNatDegLePred6 : ∀ l, (IsMvpolyPolyAbsLePred12 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [IsMvpolyPolyAbsLePred12, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [IsMvpolyPolyAbsLePred12, totalDegree_X]; exact hk
    · simp only [IsMvpolyPolyAbsLePred12]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [IsMvpolyPolyAbsLePred12]
  intro q hq
  change (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) ∈ submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p)
    (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inl i))) (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (artinGaloisDef_1422 k s * N)
  have hQ : (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ Unit n s)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 N :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_40.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ PolynomialRingsNs10.measurableDef_6 (Fintype.card ι) n (polynomialRingsDef_390 k s)) →
      (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) ∈ submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - absDef_140 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : WittSubspaceNs46 p)) (IsMvpolyPolyAbsLePred12 e ρ pl i l))
        (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (artinGaloisDef_1422 k s * N + artinGaloisDef_1422 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (fourCycleEndpoints ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (matrixLinearDef_164 ι n s k + 1) := polynomialRingsDef_1156 g₀
    have hg : ∀ a, ((ω a : ℤ) : WittSubspaceNs46 p) = ((g (e.symm a) : ℕ) : WittSubspaceNs46 p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun l => eval (fun a => ((ω a : ℤ) : WittSubspaceNs46 p)) (IsMvpolyPolyAbsLePred12 e ρ pl i l)) =
        IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact matrix_linear_eq_of_mvpoly_poly_lem_492 e z ρ pl i g l
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    unfold polynomialRingsDef_1168 at hq
    have hmem := matrix_linear_le_lem_1576 (p := p) (dep := absDef_140 ι κ Unit n s) (N := N)
      (y := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) ∈ submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p)
      (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (wittSubspaceDef_564 (IsAbsLePred118 κ i))
          (2 * artinGaloisDef_1422 k s * N) at hmem
    rwa [show 2 * artinGaloisDef_1422 k s * N = artinGaloisDef_1422 k s * N + artinGaloisDef_1422 k s * N by ring] at hmem
  have key := h_mem_hyp_2074 (Fintype.card ι) n (polynomialRingsDef_390 k s) p h_step_hyp_31558 (CombinatoricsGraphNs618 ι κ Unit s) (absDef_140 ι κ Unit n s)
    (IsMvpolyPolyAbsLePred12 e ρ pl i) k (IsAbsLePred118 κ i) N (artinGaloisDef_1422 k s * N) (artinGaloisDef_1422 k s * N) q (witt_subspace_le_lem_984 hn) IsPolyCoeffNatDegLePred6
    (mul_pos hθ h_le_hyp_1950) hM hQ hgr (fun a => z (e.symm a))
  have h_eq_hyp_2876 : (fun l => eval (fun a => z (e.symm a)) (IsMvpolyPolyAbsLePred12 e ρ pl i l)) =
      IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (matrix_linear_eq_of_mvpoly_poly_lem_478 e pl i fun c => (hρ c).2)
  rw [h_eq_hyp_2876] at key
  exact key

end main

section IsValIffPred12

def matrixLinearDef_94 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k)

def IsMatrixLinearLePred58 (k s : ℕ) : ℝ := 1 / ((PolynomialRingsNs10.sz k : ℝ) * (mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k))

theorem polynomial_rings_le_lem_1282 {k : ℕ} (hk : 1 ≤ k) : 0 < polynomialRingsDef_244 k := by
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

theorem matrix_linear_lt_lem_214 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvpoly_poly_coeff_le_lem_92 k s j := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvpoly_poly_coeff_le_lem_92
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold mvpoly_poly_tot_deg_eq_lem_16
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) core_arithmetic_exists_lem_758))
  · exact pow_pos (div_pos (polynomial_rings_le_lem_1282 hk) (pow_pos core_arithmetic_exists_lem_758 2)) _

theorem matrix_linear_le_lem_602 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvpoly_poly_coeff_le_lem_92 k s 1 ≤ mvpoly_poly_coeff_le_lem_92 k s j := by
  unfold mvpoly_poly_coeff_le_lem_92
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvpoly_poly_tot_deg_eq_lem_16; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (polynomial_rings_le_lem_1282 hk).le (sq_nonneg _)) (matrix_linear_le_lem_2024 hk) (by omega)

end IsValIffPred12

end MatrixLinearListsNs

open MatrixLinearListsNs in
theorem matrix_linear_eq_lem_8052 : MatrixLinearListsNs := by
  intro h1 hloc h_mem_hyp_2074 ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN prop_fld_854 core_arithmetic_prop_of_abs_lem_6 val_fld_2332 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := polynomial_rings_le_lem_1282 hk
  have hc1 : 0 < mvpoly_poly_coeff_le_lem_92 k s 1 := matrix_linear_lt_lem_214 hk one_ne_zero
  have h_step_hyp_14068 : (0 : ℝ) < PolynomialRingsNs10.sz k := by exact_mod_cast
                                                                     (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  have hA : 0 ≤ matrixLinearDef_94 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ IsMatrixLinearLePred58 k s := (one_div_pos.2 (mul_pos h_step_hyp_14068 (mul_pos hc1 he))).le
  set Y := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl
  have h_step_hyp_29074 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact core_arithmetic_prop_of_abs_lem_6 i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n ⟨j, h⟩) (polynomialRingsDef_194 κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact matrix_linear_eq_zero_lem_802 h1 _ _
    · exact le_rfl
  have h_sum_eq_hyp_14 : ∀ i : Fin s, finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (absDef_304 κ n) = 0 :=
    fun i => matrix_linear_eq_zero_lem_882 h1 (matrix_linear_prop_of_mvpoly_poly_lem_310 hloc z ρ pl N i)
  have val_fld_6544 : ∀ i j : Fin s, j ≤ i → finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (MatrixLinearNs2734 κ n j) = 0 :=
    fun i j h => matrix_linear_eq_zero_lem_882 h1 (matrix_linear_prop_of_mvpoly_poly_lem_380 hloc z ρ pl N h)
  have h_step_hyp_57512 : ∀ i : Fin s, finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (polynomialRingsDef_1168 κ n i) = 0 :=
    fun i => matrix_linear_eq_zero_lem_882 h1 (matrix_linear_prop_of_mvpoly_poly_lem_294 h_mem_hyp_2074 hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (absDef_298 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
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
      rw [absDef_298]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (matrix_linear_le_lem_1724 h1 _ _ _).trans ?_
      have h2' := matrix_linear_le_lem_2034 (p := p) (dep := absDef_140 ι κ Unit n s) (N := N) (y := Y) h1
          (MatrixLinearNs2734 κ n i)
        (MatrixLinearNs2734 κ n ⟨j, hjs⟩) (polynomialRingsDef_194 κ n x ⟨j, hjs⟩)
      rw [val_fld_6544 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have core_arithmetic_exists_lem_630 : ∀ i : Fin s, r i ≤ matrixLinearDef_94 k * ∑ j ∈ Finset.range i, r j + IsMatrixLinearLePred58 k s := by
    intro i
    rw [hrj i]
    have hD : finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (matrix_linear_le_lem_1724 h1 _ _ _).trans ?_
      rw [h_sum_eq_hyp_14 i, add_zero]
      refine (matrix_linear_le_lem_1724 h1 _ _ _).trans ?_
      rw [h_step_hyp_57512 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := matrix_linear_eq_zero_lem_802 (p := p) (dep := absDef_140 ι κ Unit n s) (N := N) (y := Y) h1 (MatrixLinearNs2734 κ n i)
      (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)
    have h_step_hyp_61424 := matrix_linear_eq_zero_lem_802 (p := p) (dep := absDef_140 ι κ Unit n s) (N := N) (y := Y) h1 (MatrixLinearNs2734 κ n i)
        (polynomialRingsDef_194 κ n x i)
    have hmem : polynomialRingsDef_996 κ n x i (absDef_298 κ n x i) ∈ (polynomialRingsDef_1060 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)).pl.map fun f =>
        dp (polynomialRingsDef_996 κ n x i (absDef_298 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) := by
      simp only [polynomialRingsDef_996, List.map_map, Function.comp_def, h_step_hyp_29074]
      exact sum_mem_lem_1096 _ _
    have h_eq_hyp_6812 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) - polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i)) *
          finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) *
          finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n) + 1 /
              (PolynomialRingsNs10.sz k : ℝ) := by
      have h := matrix_linear_eq_lem_9232 (len := finrankDef_26 p (absDef_140 ι κ Unit n s) N Y)
          (o := (.inl () : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))
        (dp := dp) (e := 1 / (PolynomialRingsNs10.sz k : ℝ))
        (D := finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨linear_recurrence_eq_lem_96, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨linear_recurrence_eq_lem_96, -, rfl⟩ := List.mem_map.1 hf
          exact matrix_linear_eq_zero_lem_882 h1 (matrix_linear_le_lem_1118 hloc
              (Finset.singleton_subset_iff.2 (matrix_linear_mem_lem_2324 i i linear_recurrence_eq_lem_96))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have h_eq_hyp_3058 := val_fld_2332.2.2 i
    have hc : mvpoly_poly_coeff_le_lem_92 k s 1 ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) := matrix_linear_le_lem_602 hk (by omega)
    have hcpos : 0 < mvpoly_poly_coeff_le_lem_92 k s (i + 1) := matrix_linear_lt_lem_214 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)
    set X := finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i)
    set D := finrankDef_26 p (absDef_140 ι κ Unit n s) N Y (MatrixLinearNs2734 κ n i) (absDef_298 κ n x i ⊓ polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)
    set CoreArithmeticNs3798 := ∑ j ∈ Finset.range i, r j
    set c := mvpoly_poly_coeff_le_lem_92 k s (i + 1)
    have h3 : c * polynomialRingsDef_244 k * X ≤ c * (k : ℝ) ^ 2 / 3 * CoreArithmeticNs3798 + 1 / (PolynomialRingsNs10.sz k : ℝ) := by
      have h4 : c * polynomialRingsDef_244 k * X ≤ (S0 - polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [val_fld_2332.2.1 i]) h_step_hyp_61424
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * CoreArithmeticNs3798 :=
          mul_le_mul h_eq_hyp_3058 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * polynomialRingsDef_244 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * polynomialRingsDef_244 k * (matrixLinearDef_94 k * CoreArithmeticNs3798 + IsMatrixLinearLePred58 k s) =
        c * (k : ℝ) ^ 2 / 3 * CoreArithmeticNs3798 + c / ((PolynomialRingsNs10.sz k : ℝ) * mvpoly_poly_coeff_le_lem_92 k s 1) := by
      have matrix_linear_eq_zero_lem_1192 : polynomialRingsDef_244 k ≠ 0 := he.ne'
      have h_ne_zero_hyp_1604 : mvpoly_poly_coeff_le_lem_92 k s 1 ≠ 0 := hc1.ne'
      have hR' : (PolynomialRingsNs10.sz k : ℝ) ≠ 0 := h_step_hyp_14068.ne'
      unfold matrixLinearDef_94 IsMatrixLinearLePred58
      field_simp
    have e2 : 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ c / ((PolynomialRingsNs10.sz k : ℝ) * mvpoly_poly_coeff_le_lem_92 k s 1) := by
      rw [div_le_div_iff₀ h_step_hyp_14068 (mul_pos h_step_hyp_14068 hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_eq_hyp_6910 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + IsMatrixLinearLePred58 k s ≤
      (matrixLinearDef_94 k + 2) ^ j * IsMatrixLinearLePred58 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ matrixLinearDef_94 k * ∑ j' ∈ Finset.range j, r j' + IsMatrixLinearLePred58 k s := core_arithmetic_exists_lem_630 ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ matrixLinearDef_94 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := core_arithmetic_exists_lem_630 i
  have core_arithmetic_eq_lem_23628 := h_eq_hyp_6910 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by linarith : (0 : ℝ) ≤ matrixLinearDef_94 k + 2)
  have h_step_hyp_18696 : polynomialRingsDef_984 k s i / (PolynomialRingsNs10.sz k : ℝ) = (matrixLinearDef_94 k + 2) ^ ((i : ℕ) + 1) * IsMatrixLinearLePred58 k s := by
    unfold polynomialRingsDef_984 matrixLinearDef_94 IsMatrixLinearLePred58
    rw [mul_one_div, div_div]
    ring
  rw [h_step_hyp_18696, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
