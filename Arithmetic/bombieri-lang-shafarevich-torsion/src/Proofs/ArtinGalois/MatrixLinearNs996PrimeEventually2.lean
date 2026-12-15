import Proofs.MatrixLinear.MatrixLinearNs996AbelianHeightsNs314Part2
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ArtinGaloisNs3042 Submodule
noncomputable section
instance polynomial_rings_mem_lem_342 : PolynomialRingsNs1660 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem prime_eventually_lem_2 : ∀ᶠ p in CombinatoricsGraphNs812, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem artin_galois_eq_lem_930 : CombinatoricsGraphNs812.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem matrix_linear_mem_lem_1402 : matrixLinearDef_666 W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem val_iff_lem_400 : Function.Surjective (matrixLinearDef_666 W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem submodule_prod_eventually_lem [Algebra K K'] [o : ArtinGaloisNs2824 W W'] (a : K) : algebraMap (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') (matrixLinearDef_666 W a) = matrixLinearDef_666 W' (algebraMap K K' a) := o.mvpoly_poly_le_lem_86.2 a
end

variable {W : CoreArithmeticNs2910 𝕜} (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 𝕜) (hW : PolynomialRingsNs6 W)
include matrix_linear_eq_lem_7804 hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [PolynomialRingsNs1660 𝕜 K] [Algebra 𝕜 K'] [PolynomialRingsNs1660 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem prod_eventually_of_submodule_lem (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)],
    IsPolynomialRingsExistsPred102 (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, IsPolynomialRingsExistsPred102 (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(matrix_linear_eq_lem_7804 W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, matrix_linear_mem_lem_1402, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((matrix_linear_eq_lem_7804 W hW K K').2.2.2 _ _ (f i) (submodule_val_prod_le_lem s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem matrix_linear_eventually_of_submodule_lem_2 {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)],
    IsPolynomialRingsExistsPred102 (W K p) (W K' p) (span K s ^ j) = span _ (matrixLinearDef_666 (W K' p) '' s) ^ j := by
  filter_upwards [prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW (Finset.range j) fun _ => fg_span (R := K) f, (matrix_linear_eq_lem_7804 W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : MatrixLinearNs1586} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [PolynomialRingsNs1660 𝕜 Ω] [Algebra 𝕜 Y] [PolynomialRingsNs1660 𝕜 Y] [Algebra 𝕜 R] [PolynomialRingsNs1660 𝕜 R] [Algebra 𝕜 L] [PolynomialRingsNs1660 𝕜 L] {S : ArtinGaloisNs818 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [PolynomialRingsNs1660 𝕜 Ω] [Algebra 𝕜 Y] [PolynomialRingsNs1660 𝕜 Y] [Algebra 𝕜 R] [PolynomialRingsNs1660 𝕜 R] in
variable (S) in
theorem prod_eventually_lem_4 (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W 𝕜 p) (W L p)], IsPolynomialRingsExistsPred102 (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (matrixLinearDef_666 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (matrixLinearDef_666 (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((matrix_linear_eq_lem_7804 W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (submodule_val_prod_le_lem Finset.univ g)).1, matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW 𝕜 f j,
    prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW Finset.univ g, eventually_all.2 fun i => matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [ArtinGaloisNs818.G, a.1, b, c, Set.image_insert_eq, matrix_linear_mem_lem_1402, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem zmodZmodDef [IsScalarTower 𝕜 Ω L] (rat : MvpolyPolyAnalyticStruct4) (sec : IsMatrixEventuallyPred2) (mvpoly_poly_ideal_mem_lem_2 : IsMatrixLinearEventuallyPred32 𝕜) (h : S.ConvexMeasureSitesNs2 𝕜) {a n e s c r : ℕ} (f : S.Full a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W 𝕜 p) (W L p)] [ArtinGaloisNs2824 (W Ω p) (W L p)] C, MatrixLinearNs240 p (matrixLinearDef_666 (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (PolynomialRingsNs1156 (W Ω p)) (C '' (IsPolynomialRingsExistsPred102 (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        IsPolynomialRingsExistsPred102 (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      IsPolynomialRingsExistsPred102 (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.absDef_436
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in CombinatoricsGraphNs812, ∃ β, MatrixLinearNs540 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (matrix_linear_eq_lem_7804 W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.mvpoly_poly_le_lem_86⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (matrix_linear_eq_lem_7804 W hW Ω R).1, (matrix_linear_eq_lem_7804 W hW Ω Y).1, (matrix_linear_eq_lem_7804 W hW Y R).1, (matrix_linear_eq_lem_7804 W hW 𝕜 Ω).1, (matrix_linear_eq_lem_7804 W hW 𝕜 Y).1,
    (matrix_linear_eq_lem_7804 W hW 𝕜 R).1, mvpoly_poly_ideal_mem_lem_2 W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop), prime_eventually_lem_2,
    prod_eventually_lem_4 matrix_linear_eq_lem_7804 hW S ι X (ν.q * s) a, prod_eventually_lem_4 matrix_linear_eq_lem_7804 hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW Finset.univ fun i => (abs_mem_lem_200 (S := S) n a).map (ι i).toLinearMap,
    ((matrix_linear_eq_lem_7804 W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (Set.finite_range X),
    matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW Ω fx c, matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW Ω fx (s + c)] with p hβ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 core_arithmetic_le_lem_1704 core_arithmetic_le_lem_6436 sp IsMvpolyPolyCoeffNeZeroPred hp g1 g2 coreArithmeticDef_2204 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨⟨_⟩, -⟩ := core_arithmetic_le_lem_1400
  obtain ⟨⟨_⟩, -⟩ := core_arithmetic_le_lem_2942
  obtain ⟨⟨_⟩, -⟩ := core_arithmetic_le_lem_1704
  obtain ⟨⟨_⟩, _, _⟩ := core_arithmetic_le_lem_6436
  obtain ⟨S', ok, matrixLinearDef_580, measurableDef_2, mvpolyPolyMvpolyDef_202, ex, coreArithmeticDef_222⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → PolynomialRingsNs1156 (W R p) →ₐ[PolynomialRingsNs1156 (W Ω p)] PolynomialRingsNs1156 (W L p), ∀ i g, ι' i (matrixLinearDef_666 _ g) = matrixLinearDef_666 _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := val_iff_lem_400 _ c
      rw [submodule_prod_eventually_lem, submodule_prod_eventually_lem]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (PolynomialRingsNs1156 (W 𝕜 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := val_iff_lem_400 _ c
    rw [submodule_prod_eventually_lem, submodule_prod_eventually_lem, submodule_prod_eventually_lem, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (PolynomialRingsNs1156 (W L p)) ∘ S'.t = matrixLinearDef_666 _ ∘ algebraMap Ω L ∘ S.t := by
    rw [measurableDef_2]
    exact funext fun i => submodule_prod_eventually_lem _ _
  have h_le_hyp_10430 : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (PolynomialRingsNs1156 (W 𝕜 p)) (matrixLinearDef_666 _ ∘ X) j j' =
      span _ (insert 1 (Set.range (matrixLinearDef_666 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (matrixLinearDef_666 (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ matrixLinearDef_666 _ ∘ X = matrixLinearDef_666 _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [ArtinGaloisNs818.G, e1, e2]
  have eZ : matrixLinearDef_666 (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change matrixLinearDef_666 _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [mvpolyPolyMvpolyDef_202, Function.comp_apply, submodule_prod_eventually_lem, hι']
  have coreArithmeticDef_2818 : S'.V = span _ (matrixLinearDef_666 (W R p) '' Set.range S.x) := by rw [ArtinGaloisNs818.V, ex, Set.range_comp]
  have := sec ν p a n hp (PolynomialRingsNs1156 (W 𝕜 p)) _ _ _ S' ok (IsMvpolyPolyCoeffNeZeroPred hp _ _ _ _ S' ok matrixLinearDef_580) (PolynomialRingsNs1156 (W L p)) m ι' l (matrixLinearDef_666 _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [coreArithmeticDef_2818, Set.range_comp, ← polynomial_rings_eq_lem_4406.1, ← polynomial_rings_eq_lem_3516, ← polynomial_rings_exists_lem_690, ← mvpoly_poly_eq_lem_1986.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← h_le_hyp_10430, ← h_le_hyp_10430, ← ex, this, coreArithmeticDef_2204]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coreArithmeticDef_222, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996

namespace MatrixLinearNs2160.MatrixLinearNs2412
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ArtinGaloisNs3042 Submodule MatrixLinearNs996
theorem artin_galois_le_lem_3098 : IsMatrixLinearEqPred730 𝕜 := by
  rintro matrix_linear_eq_lem_536 rat sec ⟨W, hW⟩ matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648 mvpoly_poly_ideal_mem_lem_2 con val cut matrix_linear_eq_lem_8048 ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, h_step_hyp_40608⟩ hs hX
    hb matrix_linear_eq_of_mvpoly_poly_lem_274
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have matrix_linear_exists_lem_470 := (eventually_all_finset _).2 fun r hr => zmodZmodDef matrix_linear_eq_lem_7804 hW ι rat sec mvpoly_poly_ideal_mem_lem_2 h f hX (hI r hr)
  have fU := submodule_val_prod_le_lem Finset.univ fun i => (abs_mem_lem_200 (S := S) n a).map (ι i).toLinearMap
  have mvpolyPolyAbsDef_50 := val_prod_le_lem_2 (k := 𝕜) (S := S) ι X (ν.q * s) a
  have IsAbsSumIffPred2 := fun r => val_prod_le_lem_2 (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have matrix_linear_ne_zero_lem_686 := fun O u i D fr val_iff_lem_160 w e => det_sum_eq_of_matrix_lem (O := O) (u := u) (D := D) (i := i) ι matrix_linear_eq_lem_8048 h fr val_iff_lem_160 hs hb matrix_linear_eq_of_mvpoly_poly_lem_274 (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in CombinatoricsGraphNs812, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have h_step_hyp_25160 : CoreArithmeticNs3170 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [matrix_linear_exists_lem_470, (matrix_linear_eq_lem_7804 W hW Ω L).1] with p IsMvpolyPolyCoeffEventuallyPred o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((matrix_linear_eq_lem_7804 W hW Ω L).2.1 p U (C g)).1 ((IsMvpolyPolyCoeffEventuallyPred r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ h_step_hyp_40608 hs mvpolyPolyAbsDef_50 IsAbsSumIffPred2
  obtain ⟨M, ⟨⟨combinatoricsGraphDef_404, MvpolyPolyCardStruct14, polynomialRingsDef_390⟩, mvpolyPolySumDef_62⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    CoreArithmeticNs3170 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ h_step_hyp_40608 hs mvpolyPolyAbsDef_50 IsAbsSumIffPred2 M₀ Ω U f₀ fU g₀ h_step_hyp_25160⟩
  refine ⟨M, le_antisymm (span_le.2 MvpolyPolyCardStruct14) ?_, fun g hg O u i D fr val_iff_lem_160 => ?_⟩
  · have h_eq_hyp_4888 : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := combinatoricsGraphDef_404
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := artin_galois_eq_lem_930
    obtain ⟨p, IsMvpolyPolyCoeffEventuallyPred, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, pp, gp, j, r, hr, hj⟩ := (matrix_linear_exists_lem_470.and ((matrix_linear_eq_lem_7804 W hW Ω L).1.and ((matrix_linear_eq_lem_7804 W hW 𝕜 L).1.and
      (((matrix_linear_eq_lem_7804 W hW Ω L).2.2.2 _ _ fU h_eq_hyp_4888).1.and (((matrix_linear_eq_lem_8648 W hW L L).2 _ _ D₀ h_step_hyp_40608).and (prime_eventually_lem_2.and (Eventually.and polynomialRingsDef_390 hp))))))).exists
    obtain ⟨D', fr', -⟩ := linear_recurrence_eq_lem_500
    obtain ⟨C, hC⟩ := matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W 𝕜 p)) _ _ _ D' pp fr'
    refine linear_recurrence_eq_lem_486.2.2 ((IsMvpolyPolyCoeffEventuallyPred r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valDef_34 O (ι j ∘ X) ^ a)
    obtain ⟨polynomial_rings_lt_lem_158, al⟩ := matrix_linear_ne_zero_lem_686 O u i D fr val_iff_lem_160 w e
    refine (val W hW L _ _ D₀ s _ I _ h_step_hyp_40608 hs mvpolyPolyAbsDef_50 IsAbsSumIffPred2 M O u i D w combinatoricsGraphDef_404 polynomialRingsDef_390 fr val_iff_lem_160 polynomial_rings_lt_lem_158 al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 combinatoricsGraphDef_404
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (mvpolyPolySumDef_62 ⟨combinatoricsGraphDef_404.of_le lt.le, Set.Subset.trans lt.le MvpolyPolyCardStruct14, g'⟩ a1.le) a1.not_ge
end MatrixLinearNs2160.MatrixLinearNs2412
