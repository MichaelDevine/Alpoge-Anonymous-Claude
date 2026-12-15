import Proofs.PolynomialRings.MatrixLinearNs2654ListsMatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearNs2654PolynomialRingsEq
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic2584Part2
import Proofs.CoreArithmetic.CoreArithmeticNs200CoreArithmeticNe
import Proofs.PolynomialRings.CoreArithmeticNs200IndexPolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2 Arithmetic2.ConstantTuple CoreArithmeticNs200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial EffectiveAbcEngine
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem polynomial_rings_le_lem_116 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ)
    (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem sum_le_lem_364 {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section General
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem polynomial_rings_eq_zero_lem_298 {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : CoreArithmeticNs16 (AlgClosureLoc6 p) dep} (hx : 0 ≤ x)
    (polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l])
    (hF : F ∈ submoduleDef_36 dep (AlgClosureLoc6 p) (wittDef_82 p (AlgClosureLoc6 p) y) (wittSubspaceDef_564 T) x) :
    ev (AlgClosureLoc6 p) dep (wittDef_82 p (AlgClosureLoc6 p) y') F = 0 := by
  have h := witt_subspace_eq_zero_lem_66.1 (mvpoly_poly_eq_lem_744 p dep y y' T T x polynomial_rings_prop_of_mvpoly_poly_lem_702 subset_rfl hF) 0
      (by simpa [deg_ne_lem] using hx)
  rwa [witt_subspace_eq_lem_1384, Module.End.one_apply] at h

theorem polynomial_rings_le_lem_1666 {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → ℝ}
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : PrimePrimeStruct8 p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ}
    (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (polynomial_rings_prop_of_mvpoly_poly_lem_702 : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  witt_subspace_eq_of_mvpoly_poly_lem_350.upper z w [] T T' a c hT sub fun _ _ h =>
    polynomial_rings_eq_zero_lem_298 (mul_nonneg (by linarith) hN) polynomial_rings_prop_of_mvpoly_poly_lem_702 (h w List.mem_cons_self)
end General

def IsAbsLePred192 {ι : Type} {s B : ℕ} (e : ℝ) : PointBounds ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem polynomial_rings_le_lem_60 {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ IsAbsLePred192 e (.inr (.inl i) : PointBounds ι s B) ∧
        IsAbsLePred192 e (.inr (.inl i) : PointBounds ι s B) ≤
        (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [PolynomialRingsNs10] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℤ}
  {len : ArtinGaloisJoinNs (CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k))) →
      ArtinGaloisJoinNs (CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k))) → ℝ}

theorem polynomial_rings_prop_of_tot_deg_lem_4 (span : WittSubspaceNs738) (hL : IsMatrixExpNormExistsPred10 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : PolynomialRingsNs10.sz k < p) (hN : 0 < N) (hy : IsSubmodulePrimeEqPred p n y'
        (matrixDef_224 (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : PrimePrimeStruct8 p (primeDef_182 ι κ φ n s) N e (PolynomialRingsNs10.sz k) y' len) (i : Fin s) {a : ℝ}
    (ha : a + 5 * e ≤ polynomialRingsDef_56 k s) :
    len (.atom (.t (.inr (.inl i)) (IsAbsLePred146 κ i) a)) (polynomialRingsDef_216 κ n i) ≤
        1 / (PolynomialRingsNs10.sz k : ℕ) := by
  have hθ := hL.pos
  have h_le_hyp_10488 := PolynomialRingsNs98.polynomial_rings_le_lem_152 (s := s) hk
  have dep : ∀ l, primeDef_182 ι κ φ n s l ≤ n := fun l => by unfold primeDef_182; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (polynomialRingsDef_216 κ n i :
      ArtinGaloisJoinNs (CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)))) =
      convexMeasureDef_214 (.inr (.inr (i, fun _ => 0))) ws (IsAbsLePred146 κ i) (2 * polynomialRingsDef_56 k s) ∧ ∀ g,
          .inr (.inr (i, polynomialRingsDef_1216 g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (wittSubspaceDef_388 ι n s k + 1))).toList.map fun g =>
        .inr (.inr (i, polynomialRingsDef_1216 g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold polynomialRingsDef_216 convexMeasureDef_214
    rw [List.map_map]
    rfl
  rw [hws]
  refine witt_subspace_eq_of_mvpoly_poly_lem_350.upper _ _ ws _ _ a _ ⟨_, PolynomialRingsNs98.polynomial_rings_mem_lem_46 i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * polynomialRingsDef_56 k s ≤ 2 * polynomialRingsDef_56 k s - a - 2 * e := by nlinarith
  generalize 2 * polynomialRingsDef_56 k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((polynomialRingsDef_436 k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / polynomialRingsDef_56 k s ≤ polynomialRingsDef_436 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ polynomialRingsDef_436 k s * polynomialRingsDef_56 k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = polynomialRingsDef_436 k s * ((1 + 3 * e) * polynomialRingsDef_56 k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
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
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      PolynomialRingsNs10.measurableDef_6 (Fintype.card ι) n (polynomialRingsDef_436 k s)) →
      q ∈ submoduleDef_36 (primeDef_182 ι κ φ n s) (AlgClosureLoc6 p) (wittDef_82 p (AlgClosureLoc6 p) fun l =>
          eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l))
        (wittSubspaceDef_564 (IsAbsLePred146 κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (wittSubspaceDef_388 ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k + 1) := polynomialRingsDef_1216 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_step_hyp_25444 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ l, eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l) =
        matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [matrix_linear_prop_of_mvpoly_poly_lem_36, h_step_hyp_25444]
      exact matrix_linear_eq_of_mvpoly_poly_lem_350 (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine mvpoly_poly_eq_lem_744 p (primeDef_182 ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (IsAbsLePred146 κ i)
        (IsAbsLePred146 κ i) (x * N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p : ℤ) ^ primeDef_182 ι κ φ n s l]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (polynomialRingsDef_436 k s) p (lt_trans hL.measurableDef_6 hp) (AlgClosureLoc6 p)
      (PolynomialRingsNs2322 ι κ φ s)
      (primeDef_182 ι κ φ n s)
    (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i) k (IsAbsLePred146 κ i) ((1 + 3 * e) * N) (x * N) 0 q dep IsPolyCoeffNatDegLePred6
        (mul_pos hx0 hN) hM
    (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_40.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine polynomial_rings_eq_zero_lem_298 le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (absMvpolyPolyDef_2 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ primeDef_182 ι κ φ n s l]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_350]
  exact ((matrix_linear_prop_of_mvpoly_poly_lem_214 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))

theorem polynomial_rings_prop_of_tot_deg_lem (span : WittSubspaceNs738) (hL : IsMatrixExpNormExistsPred10 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : PolynomialRingsNs10.sz k < p) (hN : 0 < N) (hy : IsSubmodulePrimeEqPred p n y'
        (matrixDef_224 (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (abelian_heights_eq_lem_3072 : (2 * s + 8) * e ≤ polynomialRingsDef_56 k s) (coreArithmeticDef_1230 :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / polynomialRingsDef_56 k s) ≤ PolynomialRingsNs10.sz k)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : PrimePrimeStruct8 p (primeDef_182 ι κ φ n s) N e (PolynomialRingsNs10.sz k) y' len) {x : PolynomialRingsStruct64 ι φ s k}
    {dp : PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (core_arithmetic_prop_of_abs_lem_6 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (val_fld_2332 : IsSumLePred82 x dq)
    (hR : IsCoreArithmeticLePred464 (polynomialRingsDef_602 ι κ φ n s k x) (IsAbsLePred192 e) len dp (2 * e) (1 / (PolynomialRingsNs10.sz k : ℕ)))
    (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (IsAbsLePred146 κ i)
        (IsAbsLePred192 e (.inr (.inl i) : PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)))))
        (polynomialRingsDef_1240 κ n x i) < 1 := by
  have hθ := hL.pos
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_hyp_14068 : (0 : ℝ) < PolynomialRingsNs10.sz k := by
    exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (PolynomialRingsNs10.sz k : ℕ) := ⟨_, rfl⟩
  have val_fld_3528 : 0 < η := hη ▸ one_div_pos.2 h_step_hyp_14068
  let S : Fin s → ArtinGaloisJoinNs (CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (IsAbsLePred146 κ i)
        (IsAbsLePred192 e (.inr (.inl i) : PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k))))
  have top : ∀ i : Fin s, IsAbsLePred192 e (.inr (.inl i) :
      PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k)) + 5 * e ≤
      polynomialRingsDef_56 k s :=
      fun i => by
    linarith [(polynomial_rings_le_lem_60 (ι := ι) (B := CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (polynomialRingsDef_1240 κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (polynomialRingsDef_1240 κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg _ _) val_fld_3528.le
    · exact le_rfl
  have h_sum_eq_hyp_14 : ∀ i : Fin s, len (S i) (mvpolyPolyAbsDef_40 κ n) ≤ η := fun i => hη ▸
    polynomial_rings_le_lem_1666 witt_subspace_eq_of_mvpoly_poly_lem_350 hN.le ⟨_, PolynomialRingsNs98.polynomial_rings_le_lem_118⟩ (mvpoly_poly_abs_le_lem_34 i) (by linarith [top i])
      fun l hl => matrix_linear_prop_of_mvpoly_poly_lem_188 hn hy (matrix_linear_prop_of_mvpoly_poly_lem_426 z ρ u i l hl)
  have val_fld_6544 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine polynomial_rings_le_lem_1666 witt_subspace_eq_of_mvpoly_poly_lem_350 hN.le ⟨_, PolynomialRingsNs98.polynomial_rings_mem_lem_46 j⟩ (abs_lt_lem_134 h.le) ?_
      fun l hl => matrix_linear_prop_of_mvpoly_poly_lem_188 hn hy (matrix_linear_prop_of_mvpoly_poly_lem_110 z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have h_step_hyp_57512 : ∀ i : Fin s, len (S i) (polynomialRingsDef_216 κ n i) ≤ η := fun i => hη ▸
    polynomial_rings_prop_of_tot_deg_lem_4 span hL hk hn hρ hu hp hN hy he witt_subspace_eq_of_mvpoly_poly_lem_350 i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (absDef_392 κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact h_sum_eq_hyp_14 i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [absDef_392, dif_pos hjs, Finset.sum_range_succ]
      refine (witt_subspace_eq_of_mvpoly_poly_lem_350.inf_le _ _ _).trans ?_
      have h₁ := witt_subspace_eq_of_mvpoly_poly_lem_350.triangle (S i) (S ⟨j, hjs⟩) (polynomialRingsDef_1240 κ n x ⟨j, hjs⟩)
      have h₂ := val_fld_6544 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (polynomialRingsDef_1240 κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have core_arithmetic_exists_lem_630 : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i,
      r j + (32 * k ^ 4 + 1 + 1 / polynomialRingsDef_56 k s) * η := by
    intro i
    rw [hrj i]
    have h_sum_le_hyp_90 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (absDef_392 κ n x i ⊓ polynomialRingsDef_216 κ n i ⊓ mvpolyPolyAbsDef_40 κ n) ≤
        ∑ j ∈ Finset.range i,
        r j + 3 * η := by
      linarith [witt_subspace_eq_of_mvpoly_poly_lem_350.inf_le (S i) (absDef_392 κ n x i ⊓ polynomialRingsDef_216 κ n i) (mvpolyPolyAbsDef_40 κ n),
          witt_subspace_eq_of_mvpoly_poly_lem_350.inf_le (S i) (absDef_392 κ n x i) (polynomialRingsDef_216 κ n i),
        h_sum_eq_hyp_14 i, h_step_hyp_57512 i, hpre i i le_rfl]
    have h_step_hyp_61424 := witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg (S i) (polynomialRingsDef_1240 κ n x i)
    have hsum : ((polynomialRingsDef_116 κ n x i (absDef_392 κ n x i)).pl.map fun f =>
        dp (polynomialRingsDef_116 κ n x i (absDef_392 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * polynomialRingsDef_986 k s (i + 1) (x.2.2.1 i f) := by
      simp only [polynomialRingsDef_116, List.map_map, Function.comp_def, core_arithmetic_prop_of_abs_lem_6]
      exact sum_mem_lem_1096 _ _
    have h_eq_hyp_6812 := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (polynomial_rings_le_lem_116 _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((val_fld_2332.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (core_arithmetic_prop_of_abs_lem_6 i f₀).symm)
            (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact polynomial_rings_le_lem_1666 witt_subspace_eq_of_mvpoly_poly_lem_350 hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (matrix_linear_mem_lem_2324 i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at h_eq_hyp_6812
    change (_ - polynomialRingsDef_110 k s (i + 1) (polynomialRingsDef_1094 x i) - 2 * e) * len (S i)
        (polynomialRingsDef_1240 κ n x i) ≤ _ at h_eq_hyp_6812
    have h_eq_hyp_1440 := val_fld_2332.2.1 i
    have h_eq_hyp_3058 := val_fld_2332.2.2 i
    have hc1 : polynomialRingsDef_958 k s 1 * polynomialRingsDef_1178 k = 20 * (k : ℝ) ^ 2 * polynomialRingsDef_56 k s := by
      unfold polynomialRingsDef_56; field_simp
    have hc : 20 * polynomialRingsDef_56 k s ≤ polynomialRingsDef_958 k s (i + 1) * polynomialRingsDef_1178 k :=
      calc 20 * polynomialRingsDef_56 k s ≤ 20 * (k : ℝ) ^ 2 * polynomialRingsDef_56 k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (matrix_linear_le_lem_602 hk (by omega)) (core_arithmetic_le_lem_1894 k)
    have h_le_hyp_14932 : polynomialRingsDef_958 k s (i + 1) * (k : ℝ) ^ 2 / 3 =
        polynomialRingsDef_958 k s (i + 1) * polynomialRingsDef_1178 k / 2 * (8 * k ^ 4) := by
      unfold polynomialRingsDef_1178; field_simp; ring
    rw [h_le_hyp_14932] at h_eq_hyp_3058
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * polynomialRingsDef_986 k s (i + 1) (x.2.2.1 i f) = S₀
      at h_eq_hyp_6812 h_eq_hyp_1440 h_eq_hyp_3058
    generalize len (S i) (polynomialRingsDef_1240 κ n x i) = X at h_eq_hyp_6812 h_step_hyp_61424
    generalize ∑ j ∈ Finset.range i, r j = CoreArithmeticNs3798 at h_eq_hyp_6812 h_sum_le_hyp_90
    generalize polynomialRingsDef_958 k s (i + 1) * polynomialRingsDef_1178 k = c at hc h_eq_hyp_1440 h_eq_hyp_3058
    have h₁ : c / 2 * X ≤ (S₀ - polynomialRingsDef_110 k s (i + 1) (polynomialRingsDef_1094 x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_step_hyp_61424
    have h₂ : S₀ * (CoreArithmeticNs3798 + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (CoreArithmeticNs3798 + 3 * η + η) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_3058 (by linarith)
    have h₃ : η ≤ c / 2 * (1 / polynomialRingsDef_56 k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left val_fld_3528.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (CoreArithmeticNs3798 + 3 * η + η) + 1 / polynomialRingsDef_56 k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / polynomialRingsDef_56 k s) * η := by positivity
  have polynomial_rings_eq_lem_2166 := sum_le_lem_364 hr0 (by positivity) hB.le (fun j hj => core_arithmetic_exists_lem_630 ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / polynomialRingsDef_56 k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one h_step_hyp_14068]
    exact coreArithmeticDef_1230
  have := hrj i
  change len (S i) (polynomialRingsDef_1240 κ n x i) < 1
  linarith

end ExplicitBounds.MatrixLinearNs2654
