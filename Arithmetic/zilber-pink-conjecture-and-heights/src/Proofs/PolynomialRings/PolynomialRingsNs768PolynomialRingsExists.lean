import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq
import Proofs.ArtinGalois.PolynomialRingsNs220ArtinGaloisLe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs768
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H PureShimura.H.PolynomialRingsNs2178
open CoreArithmeticNs1418 hiding polynomial_rings_eq_lem_1320
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260 mvpolyPolyDef_766 mvpoly_poly_mem_lem_118 polynomial_rings_mem_of_mvpoly_poly_lem_4
attribute [local irreducible] CoreArithmeticNs1418.E

theorem polynomial_rings_exists_lem_274 : ∀ (m k : ℕ) (S : Fin m → ℂ) (P : ℕ), CoreArithmeticNs1418.ContainsSpecialLinear P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (T : Fin r → L) (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ E ((k + m + 2) * m) P ∧
      ArtinGaloisNs80 S X (E k X) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := MvpolyPolyStruct110 ArtinGaloisNs678.submoduleAbsDef_2 CoreArithmeticNs186.wittSubspaceDef_454 CombinatoricsGraphNs720.tensorLiouvilleDef_12 CoreArithmeticNs186.core_arithmetic_eq_lem_138
  intro m
  induction m with
  | zero =>
    intro k S P hP
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic CombinatoricsGraphNs720.tensorLiouvilleDef_12 S (Z := E k P) (show 2 ≤ P by have := coreArithmeticDef_306 hP; omega) fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, core_arithmetic_le_lem_4468 _ _, M⟩
  | succ m ih =>
    intro k S P hP
    by_cases h : Indep S (E k P)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic CombinatoricsGraphNs720.tensorLiouvilleDef_12 S (show 2 ≤ P by have := coreArithmeticDef_306 hP; omega) h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, core_arithmetic_le_lem_4468 _ _, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, linear_recurrence_eq_lem_96⟩ := h
    obtain ⟨S', st⟩ := st m ℂ S f _ linear_recurrence_eq_lem_96 hf e0
    obtain ⟨r, X, L, _, _, _, T, val_fld_48, ev, N, core_arithmetic_eq_lem_13686, complexAnalyticDef_64, MatrixLinearNs2232, M⟩ := ih (k + 1) S' (E 1 (E k P)) ((hP.E k).E 1)
    have hX := ((hP.E k).E 1).mono complexAnalyticDef_64
    obtain ⟨h_step_hyp_12612, ξ, N', M'⟩ := st _ L T val_fld_48 ev N X _ (by have := coreArithmeticDef_306 hX; omega) (le_trans (abelian_heights_eq_lem_14 (hP.E k)) complexAnalyticDef_64) M
    have zmodDef_180 : e ≤ X := b₀.trans (le_trans (by norm_num) hX)
    have l : X ^ e ≤ E 1 X := abelian_heights_eq_lem_14 hX
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, ((core_arithmetic_le_lem_4468 k P).trans (core_arithmetic_le_lem_4468 1 _)).trans (complexAnalyticDef_64.trans h_step_hyp_12612),
      l.trans ((matrix_linear_le_lem_1746 1 MatrixLinearNs2232).trans ?_), {M' with indep := polynomial_rings_le_lem_1684 M'.indep ((matrix_linear_le_lem_1746 k l).trans_eq (abs_le_lem_1444 _ _ _))}⟩
    simp only [abs_le_lem_1444]
    exact core_arithmetic_le_lem_5820 (by nlinarith) P

variable {σ L : Type} [Field L] {T : σ → L} {X Y : ℕ} {z : L}
theorem polynomial_rings_le_lem_1476 (h : PolynomialRingsNs410 X z) (l : X ≤ Y) : PolynomialRingsNs410 Y z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem polynomial_rings_ne_zero_lem_466 (T : σ → L) (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) (h : PolynomialRingsNs410 X z) : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ X ∧ CoreArithmeticNs3798 T (c * z) (E 1 X) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  replace h : ∀ k, (P.coeff k).natAbs ≤ X := fun k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k))
  have := lead (T := T) (a := z) hX (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => by
    rw [Polynomial.coeff_map]; exact abs_lt_of_mvpoly_poly_lem (h k)) (by
    rw [Polynomial.eval₂_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  rw [Polynomial.leadingCoeff_map_of_injective (C_injective _ _), eq_intCast, map_intCast] at this
  exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 P0, h _, this⟩
theorem mvpoly_poly_le_of_deg_lem {μ : σ →₀ ℕ} (h : μ.sum (fun _ e => e) ≤ Y) : PolynomialRingsNs220.PolynomialRingsNs8 (monomial μ (1 : ℤ)) Y := fun t ρ u v => by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (v i) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ u h).trans (le_mul_of_one_le_left (by positivity) (polynomial_rings_le_lem_1470 _))
variable [CharZero L] [IsAlgClosed L]
theorem polynomial_rings_exists_lem_744 (j : L →+* ℂ) {z : ℂ} (h : PolynomialRingsNs410 X z) : ∃ y, j y = z ∧ PolynomialRingsNs410 X y ∧ IsAlgebraic ℚ y := by
  obtain ⟨P, P0, d, h, e⟩ := h
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom L))).mem_range_of_isRoot
    ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0) (show ((P.map (Int.castRingHom L)).map j).IsRoot z by
      rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  have : Polynomial.aeval y P = 0 := j.injective (by rw [map_zero, ← e]; exact (Polynomial.aeval_algHom_apply j.toIntAlgHom y P).symm)
  exact ⟨y, rfl, ⟨P, P0, d, h, this⟩, IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, P0, this⟩⟩
theorem card_mem_lem_36 {n : ℕ} {T : Fin n → L} (hT : IsTranscendenceBasis ℚ T) (pt : mvpolyPolyDef_588 T →+* ℂ) :
    ∃ j : L →+* ℂ, ∀ a, IsAlgebraic ℚ a → j a = val pt a := by
  obtain ⟨t, ht⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := IsCoreArithmeticEqPred10 hT (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have := U.card_le_of_mvpoly_poly_lem_20 hT
  let B := (algebraicClosure ℚ L).toSubfield
  have hB : ∀ a : B, B.subtype a ∈ mvpolyPolyDef_588 T := fun a => artin_galois_mem_lem_256.2 fun O _ q =>
    (artin_galois_iff_lem_806 (algebraMap ℚ L)).1 (mem_algebraicClosure_iff.1 a.2).isIntegral O q
  let e := RingEquiv.ofBijective _ (j.comp B.subtype).rangeRestrictField_bijective
  obtain ⟨s, hs⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 (j.comp B.subtype).fieldRange (Set.countable_range (j.comp B.subtype)).to_subtype).1
    ((pt.comp (B.subtype.codRestrict _ hB)).comp e.symm.toRingHom)
  exact ⟨s.toRingHom.comp j, fun a h => (hs (e ⟨a, mem_algebraicClosure_iff.2 h⟩)).trans
    ((congrArg (pt.comp (B.subtype.codRestrict _ hB)) (e.symm_apply_apply _)).trans
      (artin_galois_eq_lem_2930 pt (hB ⟨a, mem_algebraicClosure_iff.2 h⟩)).symm)⟩

section
variable {n Z : ℕ} {T : Fin n → L} {ev : mvpolyPolyDef_588 T →+* ℂ}
theorem matrix_linear_mem_of_mvpoly_poly_lem_142 (IsConvexMeasureExistsPred82 : CoreArithmeticNs1418.ContainsSpecialLinear Z) (ind : Indep (fun j => val ev (T j)) (E 1 Z)) (a : L) (h : CoreArithmeticNs3798 T a Z) (z : val ev a = 0) : a = 0 :=
  by_contra fun a0 => by
    obtain ⟨F, artinGaloisDef_144, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := discr_finrank_dvd_lem (T := T) IsConvexMeasureExistsPred82 {a} (le_trans (by simp) (coreArithmeticDef_306 IsConvexMeasureExistsPred82)) (by simpa using h)
    exact artinGaloisDef_144 (ind F PolynomialRingsNs1186 (by rw [← mvpoly_poly_mem_lem_304 ev (artin_galois_mem_lem_198 T), ← div_mul_cancel₀ (aeval T F) a0]; exact
      (artin_galois_mem_lem_24 ev (artin_galois_mem_lem_1018 (MatrixLinearNs1124   a (Finset.mem_singleton_self a)).matrixLinearDef_44) (artin_galois_mem_lem_1018 h.matrixLinearDef_44)).trans (by rw [z, mul_zero])))
theorem sum_eq_lem_20 (IsConvexMeasureExistsPred82 : CoreArithmeticNs1418.ContainsSpecialLinear Z) (gp : ∀ a, CoreArithmeticNs3798 T a (E 1 Z) → val ev a = 0 → a = 0) {τ : Type} [Fintype τ] {w : τ → L} {ν : ℕ}
    {f : MvPolynomial τ ℤ} (a : Fintype.card τ ≤ Z) (b : 0 < ν) (c : ν ≤ Z) (d : ∀ i, CoreArithmeticNs3798 T (ν * w i) Z) (g : PolynomialRingsNs220.PolynomialRingsNs8 f Z)
    (z : aeval (fun i => val ev (w i)) f = 0) : aeval w f = 0 := by
  have q : ∀ i, w i ∈ mvpolyPolyDef_588 T := fun i => polynomial_rings_mem_lem_74 b (artin_galois_mem_lem_1018 (d i).matrixLinearDef_44)
  exact (mul_eq_zero.1 (gp _ (polynomial_rings_le_lem_176 _ τ L T w _ _ ν IsConvexMeasureExistsPred82 a b c d (poly_nat_deg_eq_lem_34 IsConvexMeasureExistsPred82 g)) (by
    rw [artin_galois_mem_lem_24 ev (pow_mem (natCast_mem _ _) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ q f), mvpoly_poly_mem_lem_304 ev q, z, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 b.ne'))
theorem matrix_card_le_lem_2 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ X) : P.support.card ≤ (X + 1) ^ Fintype.card κ := by
  classical
  exact (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (X + 1)) (fun μ : κ →₀ ℕ => (μ : κ → ℕ))
    (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans
      ((degreeOf_le_totalDegree P i).trans h)))) fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem polynomial_rings_prop_lem_1290 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) {N : ℕ} (MatrixLinearNs996 : 0 < N) (val_fld_3136 : N * X.factorial ≤ E 1 X) (h : PolynomialRingsNs410 X z) :
    CoreArithmeticNs3798 T ((N * X.factorial : ℕ) * z) (E 1 (E 1 (E 1 X))) := by
  obtain ⟨c, c0, c1, c2⟩ := polynomial_rings_ne_zero_lem_466 T hX h
  obtain ⟨d, hd⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1).mul_left N))
  have := c2.matrix_linear_prop_of_mvpoly_poly_lem_16 (hX.E 1) c2 d 0 (le_trans (Nat.le_of_dvd (mul_pos MatrixLinearNs996 X.factorial_pos)
    (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 (Dvd.intro_left c hd.symm)))) val_fld_3136) (Nat.zero_le _)
  rwa [Int.cast_zero, zero_mul, sub_zero, ← mul_assoc, ← Int.cast_mul, mul_comm d, ← hd, Int.cast_natCast] at this
theorem mvpoly_poly_ne_zero_lem_258 (hX : CoreArithmeticNs1418.ContainsSpecialLinear X) {κ : Type} [Fintype κ] (mvpoly_poly_coeff_le_lem_128 : Fintype.card κ ≤ X) {ξ : κ → L} {N : ℕ} (MatrixLinearNs996 : 0 < N) (WittSubspaceWeightNs10 : N ≤ X)
    (int : ∀ i, CoreArithmeticNs3798 T (N * ξ i) X) (gp : ∀ a, CoreArithmeticNs3798 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) {j : L →+* ℂ}
    (hj : ∀ a, IsAlgebraic ℚ a → j a = val ev a) {P : MvPolynomial κ ℂ} (hP : PolynomialRingsNs8 X P) (z : eval (fun i => val ev (ξ i)) P = 0) :
    eval (fun i => j (ξ i)) P = 0 := by
  have val_fld_3136 : N * X.factorial ≤ E 1 X := abelian_heights_eq_lem_14 hX
  have f1 : X.factorial ≤ E 1 X := abelian_heights_eq_lem_14 hX
  have c1 : Fintype.card κ + (X + 1) ^ Fintype.card κ ≤ E 1 X := abelian_heights_eq_lem_14 hX
  have l1 := core_arithmetic_le_lem_4468 1 X
  have c2 : E 1 X + (1 + X) ≤ E 1 (E 1 X) := abelian_heights_eq_lem_14 (hX.E 1)
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_4468 1 (E 1 (E 1 X))
  have cs := matrix_card_le_lem_2 hP.1
  choose y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 using fun μ => polynomial_rings_exists_lem_744 j (hP.2 μ)
  obtain ⟨f, f2, v⟩ : ∃ f : MvPolynomial (κ ⊕ P.support) ℤ, PolynomialRingsNs220.PolynomialRingsNs8 f (E 1 X + (1 + X)) ∧ ∀ φ : L → ℂ, (∀ μ, φ (y μ) = P.coeff μ) →
      aeval (fun i => φ (Sum.elim ξ (fun μ : P.support => y μ.1) i)) f = eval (fun i => φ (ξ i)) P :=
    ⟨∑ μ : P.support, MvPolynomial.X (.inr μ) * rename .inl (monomial μ.1 (1 : ℤ)), mvpoly_poly_card_le_lem_42 (fun μ _ =>
      polynomial_rings_eq_lem_1784 (mvpoly_poly_eq_lem_2430 _) (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 _ (mvpoly_poly_le_of_deg_lem ((le_totalDegree μ.2).trans hP.1)))) (by
        rw [Finset.card_univ, Fintype.card_coe]; exact le_trans (by omega) Nat.lt_two_pow_self.le), fun φ h => by
      rw [eval_eq, map_sum, ← Finset.sum_coe_sort P.support]
      exact Finset.sum_congr rfl fun μ _ => by simp [aeval_rename, aeval_monomial, h, Finsupp.prod]⟩
  have := sum_eq_lem_20 (((hX.E 1).E 1).E 1) gp (w := Sum.elim ξ fun μ : P.support => y μ.1) (f := f)
    (by rw [Fintype.card_sum, Fintype.card_coe]; omega) (mul_pos MatrixLinearNs996 X.factorial_pos) (by omega) (Sum.forall.2 ⟨fun i => by
      rw [Nat.cast_mul, mul_right_comm]
      exact (((int i).up 1).mul (hX.E 1) (witt_subspace_eq_lem_3558 (hX.E 1) f1)).up 1, fun μ => polynomial_rings_prop_lem_1290 hX MatrixLinearNs996 val_fld_3136 (y2 μ)⟩) (polynomial_rings_eq_lem_1320 f2 (c2.trans core_arithmetic_le_lem_1308))
    ((v _ fun μ => (hj _ (h_val_hyp_172 μ)).symm.trans (core_arithmetic_le_lem_1694 μ)).trans z)
  rw [← v j core_arithmetic_le_lem_1694, ← PolynomialRingsNs296.matrix_linear_eq_lem_3166, this, map_zero]
end

theorem polynomial_rings_le_of_abs_lem_8 {c : ℤ} (h : |c| ≤ 1) (l : 1 ≤ Y) : PolynomialRingsNs410 Y (c : ℂ) := polynomial_rings_le_lem_1476 ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c,
  (Polynomial.natDegree_X_sub_C c).le, fun i => by
    rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, h, -eq_intCast], by simp⟩ l
theorem tot_deg_exists_of_mvpoly_poly_lem {τ : Type} {e : σ → τ} (inj : Function.Injective e) {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 Y P) (l : 1 ≤ Y) : PolynomialRingsNs8 Y (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases q : ∃ u, Finsupp.mapDomain e u = m
    · obtain ⟨u, rfl⟩ := q
      rw [coeff_rename_mapDomain e inj]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (q ⟨u, hu⟩).elim]
      simpa using polynomial_rings_le_of_abs_lem_8 (c := 0) (by simp) l⟩
variable {D : PureShimura.PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {ζ : ℂ} {R Z : ℕ}
theorem PolynomialRingsNs1590.mono {m c c' : ℕ} (h : PolynomialRingsNs1590 𝒞 ζ m c) (l : c ≤ c') : PolynomialRingsNs1590 𝒞 ζ m c' := fun p Y Λ y x a c₀ b => (h p Y Λ y x a c₀ b).imp
  fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) l)), h.2.2⟩
theorem matrix_linear_eq_lem_8760 (h : MatrixLinearNs942 𝒞 ζ R) (l : R ≤ Y) {κ : Type} {s : κ → ℂ} {G : MatrixLinearNs556 κ} {pt} (g : HeightGap s G pt Y Z) {e : Option (Fin (𝒞.r 3)) → κ}
    (inj : Function.Injective e) {x c₀} (hx : x ∈ D.X) (x0 : 𝒞.θ 3 x c₀ ≠ 0) (hs : ∀ o, s (e o) = o.elim ζ (MatrixLinearNs2372.F.linear_recurrence_le_lem (𝒞.θ 3) c₀ x)) :
    ∃ p ∈ D.X, 𝒞.θ 3 p c₀ ≠ 0 ∧ ∀ o, G.j (G.ξ (e o)) = o.elim ζ (MatrixLinearNs2372.F.linear_recurrence_le_lem (𝒞.θ 3) c₀ p) := by
  classical
  obtain ⟨-, r, z, h⟩ := h
  obtain ⟨𝓟, p1, p2⟩ := h c₀
  have MatrixLinearNs1718 : 1 ≤ Y := by omega
  obtain ⟨U, u, t0⟩ := (𝒞.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hx
  have t : ∀ c ∈ U, MatrixLinearNs2372.F.linear_recurrence_le_lem (𝒞.θ 3) c₀ x c ≠ 0 := fun c m => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 c m) x0
  obtain ⟨p, a, b, d⟩ := (p2 (fun c => G.j (G.ξ (e (some c)))) ⟨U, u, Finset.prod_ne_zero_iff.2 fun c m q => t c m
    ((hs (some c)).symm.trans (by rw [← g.ev, (map_eq_zero G.j).1 q, artin_galois_eq_zero_lem_6]))⟩).1 fun P m => (eval_rename (e ∘ some) (fun i => G.j (G.ξ i)) P).symm.trans
      (g.alg _ (tot_deg_exists_of_mvpoly_poly_lem (inj.comp (Option.some_injective _)) ⟨(p1 P m).1.trans l, fun μ => polynomial_rings_le_lem_1476 ((p1 P m).2 μ) l⟩ MatrixLinearNs1718) (by
        rw [eval_rename, show s ∘ e ∘ some = _ from _root_.funext fun c => hs (some c)]
        exact (p2 _ ⟨U, u, Finset.prod_ne_zero_iff.2 t⟩).2 ⟨x, hx, x0, rfl⟩ P m))
  refine ⟨p, a, b, Option.forall.2 ⟨?_, fun c => (congrFun d c).symm⟩⟩
  have := g.alg (C ζ - MvPolynomial.X (e none)) ⟨(totalDegree_sub _ _).trans (by simpa using MatrixLinearNs1718), fun m => by
    rw [coeff_sub, coeff_C, MvPolynomial.X, coeff_monomial]
    split_ifs with a b
    · exact absurd (b.trans a.symm) (by simp)
    · simpa using polynomial_rings_le_lem_1476 z l
    · simpa using polynomial_rings_le_of_abs_lem_8 (c := -1) (by simp) MatrixLinearNs1718
    · simpa using polynomial_rings_le_of_abs_lem_8 (c := 0) (by simp) MatrixLinearNs1718⟩ (by simp [hs])
  rw [map_sub, eval_C, eval_X, sub_eq_zero] at this
  exact this.symm

end PureShimuraBounds.PolynomialRingsNs768
