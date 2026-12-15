module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurable
public import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574
public import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoin

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}

private def absDef_440 (n : ℕ) : WittSubspaceNs122 n → MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)
  | none => MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_448 n
  | some q => MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_596 q

private theorem bij_lt_lem_2 (β : WittSubspaceNs122 n) : (absDef_440 n β).1 = (β.core_arithmetic_mem_lem_6, β.coreArithmeticDef_96) := by cases β <;> rfl

private theorem bij_eq_lem_14 (n : ℕ) : Function.Bijective (absDef_440 n) := by
  constructor
  · intro β β' h
    have h' : (β.core_arithmetic_mem_lem_6, β.coreArithmeticDef_96) = (β'.core_arithmetic_mem_lem_6, β'.coreArithmeticDef_96) := by rw [← bij_lt_lem_2, ← bij_lt_lem_2, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006, hl] using hj⟩), rfl⟩

theorem bij_eq_lem_52 (n : ℕ) : ∃ e : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) ≃ WittSubspaceNs122 n, ∀ β, (e β).core_arithmetic_mem_lem_6 = β.1.1 ∧ (e β).coreArithmeticDef_96 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bij_eq_lem_14 n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bij_eq_lem_14 n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, bij_lt_lem_2]
  exact ⟨rfl, rfl⟩
def sum_eq_lem_4 (n : ℕ) : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) ≃ WittSubspaceNs122 n := (bij_eq_lem_52 n).choose
theorem convex_measure_eq_lem_458 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) : (sum_eq_lem_4 n β).core_arithmetic_mem_lem_6 = β.1.1 := ((bij_eq_lem_52 n).choose_spec β).1
theorem zmod_eq_lem_726 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) : (sum_eq_lem_4 n β).coreArithmeticDef_96 = β.1.2 := ((bij_eq_lem_52 n).choose_spec β).2
def zmodZmodDef_30 (E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)) : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) × Bool → towerBound → ZMod (p ^ n) :=
  fun q => E (sum_eq_lem_4 n q.1, q.2)
private def primeZmodDef_18 (n : ℕ) : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) × Bool ≃ MatrixLinearNs1586 n := (sum_eq_lem_4 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem convex_measure_eq_of_zmod_lem_220 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω α => E (i α) ω :=
  h.comp (convex_measure_eq_lem_4216 (i.symm.arrowCongr (Equiv.refl _)))
theorem convex_measure_lt_of_zmod_lem_24 {E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun ω α => E α ω) : MatrixLinearNs1134 fun ω α => zmodZmodDef_30 E α ω :=
  convex_measure_eq_of_zmod_lem_220 (primeZmodDef_18 n) h
theorem convex_measure_exists_lem_32 (hn : 0 < n) (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) : artinGaloisDef_1574 _ β < n := by
  refine β.2.trans_le ?_
  unfold MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006
  split_ifs
  exacts [hn, le_rfl]
theorem core_arithmetic_le_lem_6356 (hn : 0 < n) (l : Fin 7) : ∃ β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006
  split_ifs
  exacts [one_pos, hn]
theorem convex_measure_eq_lem_1958 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := core_arithmetic_le_lem_6356 hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem card_le_lem_1030 (T : Finset (Fin 7)) : absDef n T = (InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).card :=
  (Finset.card_equiv (sum_eq_lem_4 n) fun β => by simp [InjSurjStruct, convex_measure_eq_lem_458]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 Ω L) {F : B → Set Ω}

private theorem convex_measure_mem_of_measurable_lem_4 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.prop_fld_1436
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.measurable_eq_fld _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem convex_measure_mem_of_measurable_lem_6 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.measurable_le_lem_26
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.measurable_eq_fld_2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem abs_iff_of_measurable_lem_4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, convex_measure_mem_of_measurable_lem_4 C hF]
  simp

private theorem abs_iff_of_measurable_lem (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, convex_measure_mem_of_measurable_lem_6 C hF]
  simp
end Finite

section WittSubspaceWeightsNs4
variable (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (ω : ConvexMeasureSitesNs (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)))

private theorem convex_measure_eq_lem_6818 : (Pi.single (sum_eq_lem_4 n β) 1 : WittSubspaceNs122 n → ℝ≥0) ∘ sum_eq_lem_4 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem convex_measure_eq_lem_3914 : matrix_linear_prop_of_mvpoly_poly_lem_16 (Pi.single β 1) (Pi.single β 1) ω = polynomial_rings_eq_lem_2610 ω β := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, polynomial_rings_eq_lem_2610, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem sum_eq_lem_242 : matrix_linear_prop_of_mvpoly_poly_lem_16 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply, apply_ite NNReal.toReal]

private theorem measurable_abs_sum_le_lem_2 : matrix_linear_prop_of_mvpoly_poly_lem_16 0 1 ω = ∑ β, (ω β).2 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
end WittSubspaceWeightsNs4

variable {E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)} (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem convex_measure_eq_of_zmod_lem_412 (y : ArtinGaloisNs1088 (ZMod (p ^ n))) (E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)) :
    matrix_linear_exists_lem y E ∘ primeZmodDef_18 n = absZmodDef_16 (fun β => ((y β.1.1).val : ℤ)) (zmodZmodDef_30 E) := by
  funext ⟨β, b⟩
  cases b
  · simp [primeZmodDef_18, matrix_linear_exists_lem, absZmodDef_16, zmodZmodDef_30, convex_measure_eq_lem_458]
  · rfl
include d in
theorem convex_measure_eq_of_zmod_lem_106 (x : CoreArithmeticModNs (ArtinGaloisNs1088 (ZMod (p ^ n))) n) : primeZmodDef_38 ζ E σ x =
    d.polynomial_rings_eq_lem_2166.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ sum_eq_lem_4 n) (x.t ∘ sum_eq_lem_4 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => matrix_linear_exists_lem x.y E α ω := by
    have h := convex_measure_eq_of_zmod_lem_220 (primeZmodDef_18 n).symm (d.zmod_eq_lem_374 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← convex_measure_eq_of_zmod_lem_412, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (matrix_linear_exists_lem x.y E) (primeZmodDef_18 n).toEmbedding (wt x.s x.t) deriv_norm_eventually_lem
    fun q hq => absurd ((primeZmodDef_18 n).surjective q.1) hq
  have weights : (fun q : (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) × Bool) × Fin n => wt x.s x.t (primeZmodDef_18 n q.1, q.2)) =
      zmodDef_136 n (artinGaloisDef_1574 _) (x.s ∘ sum_eq_lem_4 n) (x.t ∘ sum_eq_lem_4 n) := by
    funext q
    simp [wt, zmodDef_136, primeZmodDef_18, zmod_eq_lem_726]
  rw [Equiv.coe_toEmbedding, convex_measure_eq_of_zmod_lem_412, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem abs_le_lem_1722 (s t : WittSubspaceNs122 n → ℝ≥0) (c : ℝ) :
    primeZmodDef_38 ζ E σ ⟨0, s, t, c⟩ = d.polynomial_rings_eq_lem_2166.C.cell {ω | c * σ ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (s ∘ sum_eq_lem_4 n) (t ∘ sum_eq_lem_4 n) ω} := by
  rw [convex_measure_eq_of_zmod_lem_106 d, ← d.polynomial_rings_eq_lem_2166.matrix_lt_lem_96]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem abs_le_lem_1664 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (α : ℝ) :
    primeZmodDef_38 ζ E σ (CoreArithmeticNs3364.convex_measure_eq_lem_7024 n (sum_eq_lem_4 n β) α) = d.polynomial_rings_eq_lem_2166.C.cell {ω | α * σ ≤ polynomial_rings_eq_lem_2610 ω β} := by
  simp only [CoreArithmeticNs3364.convex_measure_eq_lem_7024, abs_le_lem_1722 d, convex_measure_eq_lem_6818, convex_measure_eq_lem_3914]
private theorem abs_le_lem_1256 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) :
    primeZmodDef_38 ζ E σ ⟨0, 0, Pi.single (sum_eq_lem_4 n β) 1, 0⟩ = d.polynomial_rings_eq_lem_2166.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [abs_le_lem_1722 d, convex_measure_eq_lem_6818, Pi.zero_comp, sum_eq_lem_242, zero_mul]
private theorem measurable_abs_le_lem_8 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (a : ℝ) : MeasurableSet {ω : ConvexMeasureSitesNs _ | a ≤ polynomial_rings_eq_lem_2610 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_abs_eq_lem)
private theorem measurable_abs_le_lem_24 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) : MeasurableSet {ω : ConvexMeasureSitesNs _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem zmod_eq_lem_286 : (s.M n).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := abs_iff_of_measurable_lem_4 d.polynomial_rings_eq_lem_2166.C (S := S) fun β => (measurable_abs_le_lem_8 (n := n) β P.A).inter (measurable_abs_le_lem_24 β)
  simp only [d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld _ _ (measurable_abs_le_lem_8 _ _) (measurable_abs_le_lem_24 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [CoreArithmeticNs3364.M, ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, le_inf_iff, (sum_eq_lem_4 n).forall_congr_right.symm, abs_le_lem_1664 d, abs_le_lem_1256 d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (sum_eq_lem_4 n).apply_symm_apply none, abs_le_lem_1664 d]
  exact (h _).1
include hA hN hΔ
theorem measurable_abs_zmod_exists_lem : (s.CoreArithmeticNs16 n).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  have h_measurable_hyp_92 : MeasurableSet {ω : ConvexMeasureSitesNs (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) | ∃ β, P.A + P.Δ ≤ polynomial_rings_eq_lem_2610 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_abs_le_lem_8 β _
  have h_measurable_hyp_46 : MeasurableSet {ω : ConvexMeasureSitesNs (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : primeZmodDef_38 ζ E σ (s.core_arithmetic_prop_lem_2 n 1 1) = d.polynomial_rings_eq_lem_2166.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [CoreArithmeticNs3364.core_arithmetic_prop_lem_2, abs_le_lem_1722 d, ← measurable_abs_sum_le_lem_2, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, zmod_eq_lem_286 d hA, CoreArithmeticNs1034.CoreArithmeticNs16, ConvexMeasureNs1122.IsAbsSumExistsPred4, d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld _ _ P.measurable_eq_lem_112 (h_measurable_hyp_92.union h_measurable_hyp_46),
    d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld_2 _ _ h_measurable_hyp_92 h_measurable_hyp_46]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (abs_iff_of_measurable_lem d.polynomial_rings_eq_lem_2166.C fun β => measurable_abs_le_lem_8 (n := n) β (P.A + P.Δ)).symm)
  simp only [ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836,
    (sum_eq_lem_4 n).forall_congr_right.symm, abs_le_lem_1664 d, cut, scale]
theorem card_eq_of_zmod_lem_24 (z : ArtinGaloisNs1088 (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (primeZmodDef_38 ζ E σ) =
    d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y (fun β => ((z β.1.1).val : ℤ)) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct _ T)) 0
      ((InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).card * P.A - θ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  have weight : (fun β : WittSubspaceNs122 n => if β.core_arithmetic_mem_lem_6 ∈ T then (1 : ℝ≥0) else 0) ∘ sum_eq_lem_4 n = polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct _ T) := by
    funext β
    simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, InjSurjStruct, convex_measure_eq_lem_458]
  have scale : (absDef n T * s.A - θ * s.N) * σ = (InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).card * P.A - θ * P.N := by
    rw [card_le_lem_1030, hA, hN]; ring
  simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmod_eq_lem_286 d hA, measurable_abs_zmod_exists_lem d hA hN hΔ, convex_measure_eq_of_zmod_lem_106 d, CoreArithmeticNs3364.sum_ne_zero_of_abs_lem,
    weight, scale, Pi.zero_comp]
theorem convex_measure_prop_lem_432 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (primeZmodDef_38 ζ E σ) =
    d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  have weight : (fun β : WittSubspaceNs122 n => ω β.core_arithmetic_mem_lem_6) ∘ sum_eq_lem_4 n = fun β => ω β.1.1 := funext fun β => congrArg ω (convex_measure_eq_lem_458 β)
  simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmod_eq_lem_286 d hA, measurable_abs_zmod_exists_lem d hA hN hΔ, CoreArithmeticNs3364.core_arithmetic_prop_lem_2, abs_le_lem_1722 d,
    d.polynomial_rings_eq_lem_2166.matrix_lt_lem_96, weight, Pi.zero_comp, hN, mul_assoc]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
