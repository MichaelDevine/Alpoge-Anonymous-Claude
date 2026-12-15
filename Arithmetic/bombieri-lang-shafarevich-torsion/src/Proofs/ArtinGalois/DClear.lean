import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.WittSubspace.BinaryPolynomialWittSubspaceEq
import Proofs.ArtinGalois.ArtinGaloisHNsHMatrixLinearLe
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace ProjectiveVarieties.D

namespace BinaryPolynomial
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using ArtinGaloisHNs.mvpoly_poly_ne_zero_lem_320 t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : ConvexMeasureNs1308 x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : IsPolynomialRingsExistsPred234 B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), IsPolynomialRingsExistsPred234 A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : ArtinGaloisHNs.core_arithmetic_eq_lem_236 x u →+* K, ∀ a : ArtinGaloisHNs.core_arithmetic_eq_lem_236 x u, ArtinGaloisHNs.ev x y a = φ a := ⟨ArtinGaloisHNs.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ ArtinGaloisHNs.core_arithmetic_eq_lem_236 x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : ArtinGaloisHNs.ev x y g = v := ArtinGaloisHNs.mvpoly_poly_eq_lem_994 s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := sum_mem_lem_154 k (l g P e) (l _ P' e')
    exact (d (ArtinGaloisHNs.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end BinaryPolynomial

open BinaryPolynomial in
theorem artin_galois_eq_lem_5488 : CoreArithmeticStruct316 → LogHeightFinrankSumStruct4 → LogHeightDiscrFinrankStruct2 → MvpolyPolyMatrixStruct32 := by
  intro _ logHeightFinrankDef_2 no E ι _ _ _ s p x ψ τ t absDef_232 K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, absDef_232⟩ := absDef_232 r
  obtain ⟨T', c', s', τ', l', h_ne_zero_hyp_170, h'⟩ := logHeightFinrankDef_2 E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := logHeightFinrankDef_2 K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, matrixLinearDef_1552, matrixMatrixDef_208, IsSchemesCurvesNeZeroPred10⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have sum_eq_lem_1310 : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (matrixMatrixDef_208 i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← sum_eq_lem_1310, matrixLinearDef_1552], fun i => by
    rw [← sum_eq_lem_1310, mul_div_cancel_left₀ _ u0]; exact l' _ (matrixMatrixDef_208 i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v core_arithmetic_eq_lem_15176 F _ _ B ev fr core_arithmetic_iff_lem_206 dec core_arithmetic_le_lem_3520 h_step_hyp_53762
  have supp_coeff_eq_lem_16 : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have CoreArithmeticNs646 := matrix_linear_eq_lem_10600 (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have abelianHeightsDef_526 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have UniformBounds : (U : Set K) ⊆ B := fun g m => h_step_hyp_53762 (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev UniformBounds core_arithmetic_iff_lem_206 g m).trans (polynomial_rings_le_lem_468 d0 abelianHeightsDef_526 fr' CoreArithmeticNs646 S0)
  obtain ⟨M, M0, MvpolyPolyCardStruct14, hM⟩ := den T ev
  have h_log_card_le_hyp_20 : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine MvpolyPolyCardStruct14.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, ConvexMeasureNs1308 x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      IsPolynomialRingsExistsPred234 A e ∧ CoreArithmeticNs518 A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y IsMatrixSumEqPred2 ny mvpolyPolyMvpolyDef_202 => by
    obtain ⟨A, e, i, f, g⟩ := lift IsMatrixSumEqPred2 ny core_arithmetic_iff_lem_206 supp_coeff_eq_lem_16
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (sum_eq_lem_1310 j) (mvpolyPolyMvpolyDef_202 j) (h_step_hyp_53762 (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := core_arithmetic_eq_lem_15176 ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, h_step_hyp_7790, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have combinatoricsGraphDef_604 : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := IsSchemesCurvesNeZeroPred10 g m
    exact (z₀ i).1
  have hτ := absDef_232 F M A₀ h_step_hyp_7790 fr M0 (fun g m => combinatoricsGraphDef_604 (s' m)) i₀ fun w e => by
    obtain ⟨O, h_mem_hyp_4180, wittSubspaceDef_448⟩ := ring core_arithmetic_iff_lem_206 supp_coeff_eq_lem_16 w
    obtain ⟨y, IsMatrixSumEqPred2, ny, ⟨gy, l, convexMeasureDef_662⟩, mvpolyPolyMvpolyDef_202⟩ := core_arithmetic_eq_lem_15176 O fun g m => (h_mem_hyp_4180 g).2 ⟨UniformBounds (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, zmodZmodDef_140, xA⟩ := L y IsMatrixSumEqPred2 ny mvpolyPolyMvpolyDef_202
    have core_arithmetic_lt_lem_170 := fun i => (h_mem_hyp_4180 _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (core_arithmetic_lt_lem_170 i).1).1, by rw [(xA i (core_arithmetic_lt_lem_170 i).1).2]; exact (core_arithmetic_lt_lem_170 i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := IsSchemesCurvesNeZeroPred10 g (s' m)
      exact ⟨(zmodZmodDef_140 i).1, (zmodZmodDef_140 i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (core_arithmetic_lt_lem_170 i).1).2
      rw [o, ← (artin_galois_mem_of_mvpoly_poly_lem_72 core_arithmetic_iff_lem_206 (fun i => (core_arithmetic_lt_lem_170 i).1) _).2]
      exact wittSubspaceDef_448 _ convexMeasureDef_662
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ h_step_hyp_7790 combinatoricsGraphDef_604 i₀ _ (matrixMatrixDef_208 i))).trans
      ((witt_subspace_le_lem_932 h_ne_zero_hyp_170 abelianHeightsDef_526 fr' CoreArithmeticNs646 S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (polynomial_rings_le_lem_48 (Real.log_natCast_nonneg M) CoreArithmeticNs646 S0 h_log_card_le_hyp_20)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end ProjectiveVarieties.D
