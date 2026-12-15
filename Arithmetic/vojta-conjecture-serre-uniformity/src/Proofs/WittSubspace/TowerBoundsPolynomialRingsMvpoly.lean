import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart13
import Proofs.CoreArithmetic.TowerBoundsLogEq154
import Proofs.CoreArithmetic.TowerBoundsCoreArithmeticEqPart3
import Proofs.PolynomialRings.TowerBoundsData2

noncomputable section
namespace Arithmetic2.TowerBounds
open NumberField Module TopologicalSpace Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open Arithmetic2.V.SchemeSetting (PolynomialRingsNs314 InjStruct16)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_240 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : Bounded2 e H) : Bounded2 e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem mvpoly_poly_abs_eq_lem_46 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' h_lt_hyp_1960 statement_type_bridge
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun statement_type_bridge fun i => ⟨s i, hs.elim (low hH · i) (low h_lt_hyp_1960 · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

theorem mvpoly_poly_supp_exists_lem_4 {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, PolynomialRingsNs314 P.pt (τ j)) (H : MvPolynomial σ ℤ) : PolynomialRingsNs314 P.pt (MvPolynomial.aeval τ H) ∧
      P.value_2 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value_2 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ schemes_curves_eq_lem_3922 _ _, ?_⟩
    rw [h, P.polynomial_rings_eq_zero_lem_12]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.schemes_curves_eq_lem_556 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.core_arithmetic_ne_zero_lem_250 hp.1 (hτ j), hp.2]
    exact ⟨(localRing P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem abs_eq_lem_708 (f : V.K) : IsOpen {x : V.X | IsUnitAt x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := schemes_curves_mem_lem_404 hx.2.1
  obtain ⟨U', hU', h'⟩ := schemes_curves_mem_lem_404 hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem closed_eq_lem (D : V.SchemesCurvesNs8) : IsClosed D.supp_eventually_lem :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | IsUnitAt y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (abs_eq_lem_708 _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).core_arithmetic_eq_lem_90.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.schemes_curves_ne_zero_lem_142 x)] at unit⟩

theorem witt_subspace_exists_lem_170 {f : V.K} (h : f ≠ 0) : IsUnitAt (genericPoint V.X) f :=
  ⟨h, schemes_curves_mem_lem_336 _, schemes_curves_mem_lem_336 _⟩

variable [NumberField k] {K D A : V.SchemesCurvesNs8} {g : ℕ}

theorem card_eq_of_inj_zmod_lem (atlas : PolynomialRingsStruct268) (matrix_linear_mem_of_mvpoly_poly_lem_134 : PolynomialRingsStruct338) (dual : AbelianHeightsStruct226) (rank : SchemesCurvesNs884)
    (form : InjStruct16) (hK : K.WittSubspaceNs614) (hA : A.MatrixLinearNs2662) : ∃ g, Nonempty (Data2 K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := CoreArithmeticNs504.matrix_linear_prop_lem_276 rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz log_height_finrank_log_le_lem_8 using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : AlgOfSize (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := log_height_finrank_log_le_lem_8 y
    exact ⟨H, ne, polynomial_rings_prop_of_mvpoly_poly_lem_240 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem ideal_abs_mem_of_fin_place_lem (S : Finset (Place k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.logNorm := by
  let p : Place k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : Place k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p core_arithmetic_eq_lem_15176).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, Place.logNorm]
    | inr _ => rfl

namespace Data2
variable (Δ : Data2 K D A g)

theorem closed_abs_mem_lem (e : ℕ) : IsClosed (Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e) := by
  refine (((closed_eq_lem K).union (closed_eq_lem D)).union (closed_eq_lem A)).union
    ((IsClosed.union ?_ (abs_eq_lem_708 _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((mvpoly_poly_abs_eq_lem_46 (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ Bounded2 e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (abs_eq_lem_708 (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem witt_subspace_ne_lem (e : ℕ) : Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (witt_subspace_exists_lem_170 (K.schemes_curves_ne_zero_lem_142 _))
  · exact h (witt_subspace_exists_lem_170 (D.schemes_curves_ne_zero_lem_142 _))
  · exact h (witt_subspace_exists_lem_170 (A.schemes_curves_ne_zero_lem_142 _))
  · exact h (schemes_curves_exists_lem_304 (Δ.nonempty i).choose_spec)
  · exact h (witt_subspace_exists_lem_170 Δ.sections.1.2.1)
  · refine h (witt_subspace_exists_lem_170 fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e ⊆ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, polynomial_rings_prop_of_mvpoly_poly_lem_240 le size, h⟩)

theorem witt_subspace_le_lem_588 {F : Type} [Field F] [Algebra k F] {P : V.CoreArithmeticNs62 F} {e : ℕ} (off : P.pt ∉ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.supp_eventually_lem ∧ P.pt ∉ D.supp_eventually_lem ∧ P.pt ∉ A.supp_eventually_lem ∧
      IsUnitAt P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ Exceptional e' (P.value_2 ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, polynomial_rings_prop_of_mvpoly_poly_lem_240 le size, fun unit => P.schemes_curves_iff_lem_154.2 unit ?_⟩))⟩
  exact (mvpoly_poly_supp_exists_lem_4 P Δ.atlas.τ (fun l => (Δ.atlas.mvpolyPolyDef_1202 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem nat_deg_sum_iff_lem {G : ℕ → ℕ} (matrix_linear_mem_of_val_lem_10 : IsCoreArithmeticLePred46 G) (ε : ℝ) {h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790}
    (hK : K.IsLogAbsExistsPred14 h_step_hyp_62784) (hD : D.IsLogAbsExistsPred14 discrLogAbsDef_6) (hA : A.IsLogAbsExistsPred14 abelianHeightsDef_64) :
    ∃ N, Δ.IsAbelianHeightsNeZeroPred52 (G g) ε h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 N := by
  obtain ⟨DerivStruct22, injDef_44⟩ := core_arithmetic_eq_lem_12064 k V _ _ Δ.atlas K Δ.κ h_step_hyp_62784 (factorial_2 (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨WittSubspaceNs386, coreArithmeticDef_1244⟩ := core_arithmetic_eq_lem_12064 k V _ _ Δ.atlas D Δ.h discrLogAbsDef_6 (factorial_2 (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨CombinatoricsGraphGenNs, polynomial_rings_le_lem_1280⟩ := core_arithmetic_eq_lem_12064 k V _ _ Δ.atlas A Δ.a abelianHeightsDef_64 (factorial_2 (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := CoreArithmeticNs504.CoreArithmeticStruct92 core_arithmetic_eq_lem_14218 (abs_eq_lem_1114 core_arithmetic_eq_lem_14218) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (factorial_2 (G g))
  refine ⟨DerivStruct22 * (WittSubspaceNs386 * (CombinatoricsGraphGenNs * (CombinatoricsGraphGenNs * (M * M)))), injDef_44 _, mul_left_comm WittSubspaceNs386 DerivStruct22 _ ▸ coreArithmeticDef_1244 _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm WittSubspaceNs386, mul_left_comm DerivStruct22]
    exact polynomial_rings_le_lem_1280 _
  obtain ⟨all, -, -, h_step_hyp_20620, unit, generic⟩ := Δ.witt_subspace_le_lem_588 off
  have small := (matrix_linear_mem_of_val_lem_10 g k V _ _ Δ.atlas Δ.size F P all).resolve_left (generic _ le_rfl)
  choose c hc using CoreArithmeticNs504.core_arithmetic_exists_lem_534 Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) h_step_hyp_20620 unit fun w => small w _ (hc w)
  have sum_ne_zero_of_abs_lem := (abs_le.1 (CoreArithmeticNs504.finrank_log_supp_le_lem core_arithmetic_eq_lem_14218 CombinatoricsGraphGenNs (abelianHeightsDef_64 F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using polynomial_rings_le_lem_1280 1 F P w (c w) (all _) h_step_hyp_20620 (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (Δ.a (c w)))) = x at low sum_ne_zero_of_abs_lem
  have coeff_exists_of_mvpoly_poly_lem_32 : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold SchemesCurvesNs790.height_2
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg DerivStruct22) pos.le, mul_nonneg (nonneg WittSubspaceNs386) pos.le]

theorem schemes_curves_eq_lem_3826 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : IsCoreArithmeticLePred272 G e err)
    (hD : D.IsClosedExistsPred2) {ε : ℝ} (pos : 0 < ε) {h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : V.SchemesCurvesNs790} {N : ℕ+}
    (hN : Δ.IsAbelianHeightsNeZeroPred52 (G g) ε h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 N) (S : Finset (Place k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.CoreArithmeticNs62 F} {B : ℕ} (off : P.pt ∉ Δ.mvpoly_poly_tot_deg_ne_zero_lem_28 (max (G g) B)) {X Y : ℝ} (last : X + weilTerm S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : IsPrimeSpectrumFinrankLogExistsPred h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S ε P Y := by
  obtain ⟨all, h_step_hyp_29470, h_step_hyp_48422, h_step_hyp_20620, -, generic⟩ := Δ.witt_subspace_le_lem_588 off
  obtain ⟨R, unit, hR⟩ := ideal_abs_mem_of_fin_place_lem S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, combinatorics_graph_le_lem_538⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (abelianHeightsDef_64.height_2 P / finrank ℚ k) ≤
      ε * (abelianHeightsDef_64.height_2 P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize abelianHeightsDef_64.height_2 P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all h_step_hyp_29470 h_step_hyp_48422 h_step_hyp_20620).resolve_left
      (generic _ (le_max_left _ _))).resolve_left (generic _ ((le j hj).1.trans (le_max_right _ _)))
    h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold weilTerm at last
  unfold IsPrimeSpectrumFinrankLogExistsPred
  linarith
end Data2

theorem log_le_lem_216 (S : Finset (Place k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ weilTerm S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((core_arithmetic_eq_lem_14218 k).2.1 v 1 1).2.2.1)))
end

theorem log_le_lem_116 {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le matrix_linear_mem_of_mvpoly_poly_lem_134
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 matrix_linear_mem_of_mvpoly_poly_lem_134) hc,
    mul_nonneg (sub_nonneg.2 matrix_linear_mem_of_mvpoly_poly_lem_134) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans matrix_linear_mem_of_mvpoly_poly_lem_134) (mul_nonneg hc hx)]

theorem witt_subspace_prop_of_log_lem_2 (atlas : PolynomialRingsStruct268) (matrix_linear_mem_of_mvpoly_poly_lem_134 : PolynomialRingsStruct338) (dual : AbelianHeightsStruct226) (rank : SchemesCurvesNs884)
    (form : InjStruct16) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (matrix_linear_mem_of_val_lem_10 : IsCoreArithmeticLePred46 G)
    (core_arithmetic_eq_lem_20108 : IsCoreArithmeticLePred272 G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : IsCoreArithmeticLePred272 G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    ClosedStruct4 G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨card_eq_of_inj_zmod_lem atlas matrix_linear_mem_of_mvpoly_poly_lem_134 dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.closed_abs_mem_lem e, Δ.witt_subspace_ne_lem e⟩,
    fun ε pos h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 => ⟨Δ.nat_deg_sum_iff_lem matrix_linear_mem_of_val_lem_10 ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * logRoot F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.schemes_curves_eq_lem_3826 core_arithmetic_eq_lem_20108 hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.schemes_curves_eq_lem_3826 all hD pos hN S off (log_le_lem_116 B one (div_nonneg L (by positivity)) (log_le_lem_216 S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem witt_subspace_eq_lem_1842 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : ClosedStruct4 G T) : PolynomialRingsStruct450 := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 wK wittSubspaceDef_192 h_step_hyp_23128 => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 wK wittSubspaceDef_192 h_step_hyp_23128 => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64).1 wK wittSubspaceDef_192 h_step_hyp_23128
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64).2 N hN S F P _ off).2 rfl⟩

open Arithmetic2.V.SharpForm

theorem witt_subspace_le_lem_1116 (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : threeFold b j ≤ threeFold b' j' := by
  have tower (h : ℕ) {x y : ℕ} (le : x ≤ y) : AbcStatement.tower h x ≤ AbcStatement.tower h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact tower 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open Arithmetic2.V.SchemeSetting in
theorem witt_subspace_eq_lem_2492 : ClosedStruct4 fiveExponentials threeFold :=
  have atlas := schemes_curves_eq_lem_3776 artin_galois_eq_lem_9918 schemes_curves_eq_lem_668 schemes_curves_eq_lem_132
    (schemes_curves_eq_lem_2096 schemes_curves_eq_lem_132)
  witt_subspace_prop_of_log_lem_2 atlas (core_arithmetic_eq_lem_9320 (artin_galois_eq_lem_9092 polynomial_rings_eq_lem_5108 val_le_lem_260) atlas
    core_arithmetic_eq_lem_10670.dual scheme_mem_lem_2) core_arithmetic_eq_lem_10670.dual schemes_curves_eq_lem_2596 matrix_linear_eq_lem_948 witt_subspace_le_lem_1116
    core_arithmetic_eq_lem_7868.2 core_arithmetic_eq_lem_15114 log_eq_lem_154

theorem witt_subspace_eq_lem_1210 : PolynomialRingsStruct450 := witt_subspace_eq_lem_1842 witt_subspace_eq_lem_2492

end Arithmetic2.TowerBounds
