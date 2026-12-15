import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.ArtinGalois.UCoeffTotDeg
import Proofs.ArtinGalois.UArtinGaloisEqPart4
import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGalois1980

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
def artinGaloisDef_474 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsEqPred1450 ∧ IsArtinGaloisMemPred14 C ζ ∧ PolynomialRingsNs2324 C => h.1 D C ζ h.2.1 m n h.2.2
theorem artin_galois_exists_lem_880 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (ζ : ℂ) (z : IsArtinGaloisMemPred14 C ζ) (m n : ℕ) : ∃ c ≤ 3, artinGaloisDef_474 C ζ m n c := ⟨3, le_rfl, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G mvpolyPolyDef_182 PolynomialRingsNs1210 ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩, e⟩ := matrix_linear_exists_of_poly_lem ok
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := poly_coeff_eq_zero_of_mvpoly_lem p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast mvpolyPolyDef_182.le
    have convexMeasureDef_106 := witt_subspace_le_lem_932 (Y := Y) PolynomialRingsNs1210
    refine ((CoreArithmeticNs186.core_arithmetic_eq_lem_138 _ L T mvpolyPolyDef_182.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q witt_subspace_eq_lem_336 matrix_linear_ne_zero_lem_334 fun k h => ?_).mono (by omega) ?_
    · rw [core_arithmetic_exists_lem_1208 k h]
      refine ((polynomial_rings_eq_of_mvpoly_poly_lem_1140 mvpolyPolyDef_182 (I.u j) (core_arithmetic_ne_zero_lem_70 k)).mul (((CoreArithmeticNs1650.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (core_arithmetic_exists_lem_182.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two convexMeasureDef_106
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have artinGaloisDef_1328 := card_le_of_mvpoly_poly_lem_20 mvpolyPolyDef_182.basis
  have linear_recurrence_eq_lem_228 := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (CoreArithmeticNs98 T) := by
    rw [IntermediateField.adjoin_adjoin_left, CoreArithmeticNs3620.K, ← Set.union_assoc]
  have IsConvexMeasureEqPred148 : FiniteDimensional (CoreArithmeticNs98 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have abelianHeightsDef_568 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := MatrixLinearNs2372.CoreArithmeticNs1376.mvpoly_poly_finrank_exists_lem (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.absDef_436 (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := MatrixLinearNs2372.CoreArithmeticNs1376.artin_galois_eq_lem_6674 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using polynomial_rings_exists_lem_210 artin_galois_eq_lem_6502 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (CoreArithmeticNs98 T) E K, (Module.finrank_mul_finrank (CoreArithmeticNs98 T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul mvpolyPolyDef_182.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩
end PureShimura.H.U
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds.A
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {ζ : ℂ}
theorem combinatorics_graph_eq_lem_6300 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (r : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238) (m : ℕ) (mvpoly_poly_eq_lem_1986 : m ≤ submoduleAbsDef_18) (polynomial_rings_eq_lem_4406 : C.r 3 ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 3 submoduleAbsDef_18,
    ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : CoreArithmeticNs30 C m), ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, q, H⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (r m submoduleAbsDef_18 abs_lt_lem_418 mvpoly_poly_eq_lem_1986)
  refine ⟨(C.r 3 + 1) * c, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun σ _ L _ _ _ S X Z T ξ ev N I h core_arithmetic_le_lem_5742 IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self core_arithmetic_le_lem_5742).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ IsConvexMeasureExistsPred82⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 h_val_hyp_172
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, MatrixLinearNs1270 f D B → MatrixLinearNs1270 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).core_arithmetic_prop_lem_12 (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := MatrixLinearNs1270.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (MatrixLinearNs2372.ComplexAnalyticNs108.I.card_prod_mem_lem_46 Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).core_arithmetic_prop_lem_12 (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).core_arithmetic_prop_lem_12 (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (MatrixLinearNs2372.ComplexAnalyticNs108.I.card_prod_mem_lem_46 Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)
theorem artin_galois_le_lem_46 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (h_log_hyp_334 : IsMvpolyPolyFinrankExistsPred52) (hST : PolynomialRingsStruct424) (h_step_hyp_12670 : MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78) (h_step_hyp_4426 : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred) (h_step_hyp_13920 : MatrixLinearNs2372.ComplexAnalyticNs108.IsPrimeValNormExistsPred) (val_lt_lem_128 : ArtinGaloisStruct128) (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170)
    (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (z : IsArtinGaloisMemPred14 C ζ) (m₀ m c₁ n : ℕ) (matrix_linear_eq_lem_4104 : m₀ ≤ submoduleAbsDef_18) (mvpoly_poly_eq_lem_1986 : m ≤ submoduleAbsDef_18) (polynomial_rings_eq_lem_4406 : c₁ ≤ submoduleAbsDef_18) (polynomial_rings_eq_lem_3516 : n ≤ submoduleAbsDef_18)
    (h_step_hyp_53104 : ∃ c ≤ PureShimuraBounds.A 260 submoduleAbsDef_18, PureShimuraBounds.H.coreArithmeticDef_754 C ζ m n c) (matrix_linear_le_lem_2338 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.H.coreArithmeticDef_2344 C ζ m₀ c) : ∃ c ≤ PureShimuraBounds.A 261 submoduleAbsDef_18,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CoreArithmeticNs30 C m) x (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, ArtinGaloisNs2300 I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    IsComplexAnalyticMemPred8 D U (x false) → D.MatrixLinearNs80 U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    IsArtinGaloisPropPred134 I ζ m₀ c₁ P x y v 𝒬 w → ConvexMeasurePermNs D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, core_arithmetic_exists_lem_182, h_step_hyp_53104⟩ := h_step_hyp_53104
  obtain ⟨matrix_linear_eq_lem_12938, matrix_linear_ne_zero_lem_334, hH⟩ := artin_galois_exists_lem_880 artin_galois_eq_lem_6502 aut D C ζ z m n
  obtain ⟨combinatoricsGraphDef_290, polynomial_rings_eq_lem_2634, h_log_hyp_334⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (h_log_hyp_334 n submoduleAbsDef_18 abs_lt_lem_418 polynomial_rings_eq_lem_3516)
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_8902, matrix_linear_le_lem_2338⟩ := matrix_linear_le_lem_2338
  obtain ⟨matrix_linear_prop_lem_1382, h_le_hyp_9824, h7⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow polynomial_rings_prop_lem_1164)).pow c₁).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow polynomial_rings_prop_lem_1164)).add
    ((CoreArithmeticNs1418.ArtinGaloisNs394.const m).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul ((CoreArithmeticNs1418.ArtinGaloisNs394.const m₀).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow polynomial_rings_prop_lem_1164))))
  obtain ⟨c, q, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 261) (PureShimuraBounds.H.abelianHeightsDef_230 (artin_galois_le_lem_2284 n c2 (matrix_linear_eq_lem_12938 + 1) 3 combinatoricsGraphDef_290 matrix_linear_prop_lem_1382 (PureShimuraBounds.A 260 submoduleAbsDef_18) (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred polynomial_rings_eq_lem_3516) core_arithmetic_exists_lem_182 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega))
    (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) (PureShimuraBounds.ArtinGaloisNs2270.up polynomial_rings_eq_lem_2634) (by
      subst h_le_hyp_9824
      exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd IsConvexMeasureExistsPred82 hz matrix_det_le_of_cont_lem hpr hk hN₀ complexAnalyticDef_64 rel hQ => ?_⟩
  clear q core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902 h_le_hyp_9824 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have PolynomialRingsNs1210 := hd.two
  have norm_le_lem_26 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X PolynomialRingsNs1210 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_hyp_53104 L I x _ X Z T ξ ev N U N₀ v (artinGaloisDef_710 n c2 X) hd (norm_le_lem_26.trans IsConvexMeasureExistsPred82) matrix_det_le_of_cont_lem hpr hN₀ with h | ⟨J, CoreArithmeticNs1070, matrix_eq_zero_lem_168, h_disjoint_hyp_26, h_step_hyp_13798, h_le_hyp_4398, hl⟩
  · exact .inl (polynomial_rings_eq_lem_1980 h (by exact_mod_cast norm_le_lem_26))
  right
  have SchemesCurvesNs536 : X ≤ artinGaloisDef_670 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, abelianHeightsDef_498, val_fld_2586, idealNormIdealDiscrDef_2, ⟨Λ⟩⟩ := matrix_linear_le_lem_2338 (artinGaloisDef_670 n c2 X) CoreArithmeticNs1070 (PolynomialRingsNs1210.trans SchemesCurvesNs536) h_step_hyp_13798
    (h_le_hyp_4398.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (PolynomialRingsNs1210.trans SchemesCurvesNs536)
  replace hc := fun N => hc X PolynomialRingsNs1210 _ N le_rfl
  beta_reduce at h7
  generalize artinGaloisDef_670 n c2 X ^ polynomial_rings_prop_lem_1164 = Y at val_fld_2586 Λ h7
  generalize artinGaloisDef_670 n c2 X ^ matrix_linear_prop_lem_1382 = b at h7 hc
  obtain ⟨G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, O, hd', ok, hto, sep, matrix_linear_eventually_lem_124, hex, hB⟩ := hl m₀ l Y Λ lp idealNormIdealDiscrDef_2 (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ artinGaloisDef_670 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N m₀ l Y Λ G hd'.mod PolynomialRingsNs1210 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have MatrixLinearNs996 : 0 < Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := Module.finrank_pos
  have CoreArithmeticNs2152 : 0 < (X + b) ^ (matrix_linear_eq_lem_12938 + 1) := pow_pos (by omega) _
  have CoreArithmeticNs1616 : X + b ≤ (X + b) ^ (matrix_linear_eq_lem_12938 + 1) := Nat.le_self_pow (by omega) _
  have CoreArithmeticNs3740 : (X + Y) ^ matrix_linear_eq_lem_12938 ≤ (X + b) ^ (matrix_linear_eq_lem_12938 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (CoreArithmeticNs98 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have artin_galois_le_lem_2234 := IntermediateField.subset_adjoin (CoreArithmeticNs98 T) (E := L)
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, hψ, h_step_hyp_15252⟩ := h_log_hyp_334 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (matrix_linear_eq_lem_12938 + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (artin_galois_le_lem_2234 _ ⟨.inl i, rfl⟩), (un _ Y _).1 (artin_galois_le_lem_2234 _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (artin_galois_le_lem_2234 _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (artin_galois_le_lem_2234 _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (artin_galois_le_lem_2234 _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (artin_galois_le_lem_2234 _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono CoreArithmeticNs3740 (pow_le_pow_right₀ one_le_two CoreArithmeticNs3740)) matrix_eq_zero_lem_168 h_disjoint_hyp_26 sep matrix_linear_eventually_lem_124 sat (artin_galois_lt_lem_474 MatrixLinearNs996 CoreArithmeticNs2152 hBc)
  clear hc CoreArithmeticNs1616 CoreArithmeticNs3740
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem T (ψ : L) ≤ Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := convex_measure_le_lem_1108 _ ψ
  generalize Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) = N₁ at hF MatrixLinearNs996 hψ h_step_hyp_15252 IsPolyCoeffNatDegLePred6
  generalize (X + b) ^ (matrix_linear_eq_lem_12938 + 1) = W at hF CoreArithmeticNs2152 hψ h_step_hyp_15252
  have coreArithmeticDef_430 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have core_arithmetic_le_lem_5014 : N₁ * W * artinGaloisDef_1580 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold artinGaloisDef_1580; ring
  rw [coreArithmeticDef_430] at hψ
  change CoreArithmeticNs1650 T (ψ : L) _ (2 ^ artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁) at hψ
  rw [core_arithmetic_le_lem_5014] at h_step_hyp_15252
  unfold IsArtinGaloisExistsPred252 at hF
  have CoreArithmeticNs646 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_hyp_15252 CoreArithmeticNs646
  generalize artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁ = E at hF hψ
  have x0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (ψ : L) ≠ 0 := fun e => polynomial_rings_eq_lem_1186 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ D E N₁ Z hd'.mod.indep hψ IsPolyCoeffNatDegLePred6 (by omega) (by omega) e))
  have WittSubspaceNs1172 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_hyp_4426 m _ L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ψ D _ hd'.mod WittSubspaceNs1172 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have main := h_step_hyp_13920 k (Fin m) y (y I.z) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, matrix_linear_eq_lem_1198⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, wittSubspaceDef_1018, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp wittSubspaceDef_1018
      have finrank_log_ne_zero_of_inf_place_lem := val_eq_of_prime_lem_42 O' (by simpa using (val_iff_lem_312 _ O' _).1 wp) pp fun h : p ∣ N => matrix_linear_eq_lem_1198 (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := artin_galois_lt_lem_884 val_lt_lem_128 hd'.mod ok hto finrank_log_ne_zero_of_inf_place_lem (fun f a => rel f (a.mono complexAnalyticDef_64 (pow_le_pow_right₀ one_le_two complexAnalyticDef_64))) _
        (hM p hp (fun h => matrix_linear_eq_lem_1198 (h.mul_left _)) O' e)
      refine h_step_hyp_12670 m n L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N I.z Q F O O' ψ _ hd'.mod hT (le (artin_galois_le_lem_2234 _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 matrix_linear_eventually_lem_124 finrank_log_ne_zero_of_inf_place_lem wittSubspaceDef_1018
        fun σ h1 h2 => h_step_hyp_15252 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [mvpolyPolyDef_146] using (polynomial_rings_prop_lem_1022 matrix_linear_eventually_lem_124 σ (MvPolynomial.X i)).1)
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sqrtNormIntegralDef
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := artin_galois_le_lem_3794 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) CoreArithmeticNs646)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := log_sum_le_of_prime_lem_58 (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have witt_subspace_eq_lem_2272 := log_le_lem_1356 (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have witt_subspace_eq_lem_3180 : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith
theorem artin_galois_eq_lem_6644 : PureShimuraBounds.H.IsArtinGaloisEqPred2000 := by
  intro h2 h_log_hyp_334 hST h_step_hyp_28308 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_13920 val_lt_lem_128 artin_galois_eq_lem_6502 aut h_step_hyp_53104 D K ζ submoduleAbsDef_18 m₀ m c₁ submoduleDef_248 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 matrix_linear_le_lem_2338
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  choose! cn hC core_arithmetic_mem_lem_832 using fun n (h : n < m) => artin_galois_le_lem_46 K abs_lt_lem_418 h_log_hyp_334 hST h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_13920 val_lt_lem_128 artin_galois_eq_lem_6502 aut submoduleDef_248.hasDerivDef_8 m₀ m c₁ n matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (h.le.trans mvpoly_poly_eq_lem_1986)
    (h_step_hyp_53104 D K ζ submoduleAbsDef_18 m n submoduleDef_248 mvpoly_poly_eq_lem_1986 (h.le.trans mvpoly_poly_eq_lem_1986)) matrix_linear_le_lem_2338
  obtain ⟨c1, witt_subspace_eq_lem_336, hR⟩ := combinatorics_graph_eq_lem_6300 K abs_lt_lem_418 h_step_hyp_28308 m mvpoly_poly_eq_lem_1986 (le_self_add.trans submoduleDef_248.submoduleDef_248.2.1)
  obtain ⟨C, q, val_fld_5610, hC⟩ : ∃ C ≤ PureShimuraBounds.A 261 submoduleAbsDef_18, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PureShimuraBounds.ArtinGaloisNs2270.up witt_subspace_eq_lem_336, hC⟩
  obtain ⟨C', q', h2⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 266) (PureShimuraBounds.H.abelianHeightsDef_230 (h2 m C _ (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred mvpoly_poly_eq_lem_1986) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun I x k _ y U N P v 𝒬 w hat his hz matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial with ⟨G, Q, MatrixLinearNs1222, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, complexAnalyticDef_64, MatrixLinearNs2232, mod, log_height_le_lem_26⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have CoreArithmeticNs3954 : 0 < G.natAbs := Int.natAbs_pos.2 MatrixLinearNs1222
    have s1 := log_sum_le_of_prime_lem_58 𝒬 CoreArithmeticNs3954 fun p hp => by
      obtain ⟨pp, wp, wittSubspaceDef_1018, wz⟩ := hQ.1 p hp
      generalize w p = w at wp wittSubspaceDef_1018 wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := val_eq_of_prime_lem_42 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 w wittSubspaceDef_1018 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_lem_1356 (a := P ^ C') CoreArithmeticNs3954 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have witt_subspace_eq_lem_2272 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have PolynomialRingsNs1210 : 2 ≤ X := BinaryPolynomial.trans complexAnalyticDef_64
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixLinearNs2232 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod PolynomialRingsNs1210 (up _ val_fld_5610)
  rcases core_arithmetic_mem_lem_832 n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨PolynomialRingsNs1210, mod, log_height_le_lem_26, hat, r2 (polynomial_rings_eq_lem_5760 (algebraMap k ℂ) his complexAnalyticDef_64)⟩
    (up _ (hC n nm)) hz matrix_det_le_of_cont_lem hpr (hk.trans complexAnalyticDef_64) (hN.trans (Nat.pow_le_pow_right two_pos complexAnalyticDef_64)) complexAnalyticDef_64 r1 hQ with h | h
  · exact .inl (polynomial_rings_eq_lem_1980 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 complexAnalyticDef_64)) top))
end PureShimura.H.U
