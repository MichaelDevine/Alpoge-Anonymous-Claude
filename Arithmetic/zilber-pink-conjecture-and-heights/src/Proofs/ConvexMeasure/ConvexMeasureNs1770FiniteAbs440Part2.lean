module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurablePart2
public import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoinPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n}
  {κ : ℝ}

private def absDef_440 (n : ℕ) :
    WittSubspaceNs122 n → MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)
  | none => MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_448 n
  | some q => MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_596 q

private theorem bij_lt_lem_2 (β : WittSubspaceNs122 n) : (absDef_440 n β).1 = (β.core_arithmetic_mem_lem_6, β.coreArithmeticDef_96) := by
  cases β <;> rfl
private theorem bij_eq_lem_14 (n : ℕ) : Function.Bijective (absDef_440 n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [bij_lt_lem_2, bij_lt_lem_2] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [WittSubspaceNs122.core_arithmetic_mem_lem_6, WittSubspaceNs122.coreArithmeticDef_96, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006, hl] using hk⟩),
    Subtype.ext (by rw [bij_lt_lem_2]; rfl)⟩
theorem bij_eq_lem_52 (n : ℕ) :
    ∃ e : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) ≃ WittSubspaceNs122 n,
    ∀ β, (e β).core_arithmetic_mem_lem_6 = β.1.1 ∧ (e β).coreArithmeticDef_96 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bij_eq_lem_14 n)).symm, fun β => ?_⟩
  have h := bij_lt_lem_2 ((Equiv.ofBijective _ (bij_eq_lem_14 n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (bij_eq_lem_14 n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def sum_eq_lem_4 (n : ℕ) : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) ≃ WittSubspaceNs122 n :=
  (bij_eq_lem_52 n).choose
theorem convex_measure_eq_lem_458 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) :
    (sum_eq_lem_4 n β).core_arithmetic_mem_lem_6 = β.1.1 :=
  ((bij_eq_lem_52 n).choose_spec β).1
theorem zmod_eq_lem_726 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) :
    (sum_eq_lem_4 n β).coreArithmeticDef_96 = β.1.2 :=
  ((bij_eq_lem_52 n).choose_spec β).2
def zmodZmodDef_30 (E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)) :
    MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) × Bool → towerBound → ZMod (p ^ n) :=
  fun q => E (sum_eq_lem_4 n q.1, q.2)
private def primeZmodDef_18 (n : ℕ) :
    MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) × Bool ≃ MatrixLinearNs1586 n :=
  (sum_eq_lem_4 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem convex_measure_eq_of_zmod_lem_220 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun ω α => E α ω) :
    MatrixLinearNs1134 fun ω α => E (i α) ω :=
  h.comp (convex_measure_eq_lem_4216 (i.symm.arrowCongr (Equiv.refl _)))
theorem convex_measure_lt_of_zmod_lem_24 {E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun ω α => E α ω) :
    MatrixLinearNs1134 fun ω α => zmodZmodDef_30 E α ω :=
  convex_measure_eq_of_zmod_lem_220 (primeZmodDef_18 n) h
theorem convex_measure_exists_lem_32 (hn : 0 < n) (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) :
    artinGaloisDef_1574 _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 at h
  split_ifs at h <;> omega
theorem core_arithmetic_le_lem_6356 (hn : 0 < n) (l : Fin 7) :
    ∃ β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n l
  unfold MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006
  split_ifs <;> omega
theorem convex_measure_eq_lem_1958 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := core_arithmetic_le_lem_6356 hn l
  exact ⟨β, by simp [InjSurjStruct, hl]⟩
private theorem card_le_lem_1030 (T : Finset (Fin 7)) :
    absDef n T = (InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).card := by
  unfold absDef InjSurjStruct
  refine Finset.card_equiv (sum_eq_lem_4 n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← convex_measure_eq_lem_458 ((sum_eq_lem_4 n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem abs_iff_of_measurable_lem_2 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.measurable_eq_lem_28 fun k => hq (e k), le_iInf_iff, he.forall]
private theorem abs_iff_of_measurable_lem_6 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.measurable_eq_lem_168 fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section WittSubspaceWeightsNs4
variable (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n))
  (ω : ConvexMeasureSitesNs (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)))

private theorem convex_measure_eq_lem_6818 :
    (Pi.single (sum_eq_lem_4 n β) 1 : WittSubspaceNs122 n → ℝ≥0) ∘ sum_eq_lem_4 n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (sum_eq_lem_4 n).injective.eq_iff]
private theorem convex_measure_eq_lem_3914 : matrix_linear_prop_of_mvpoly_poly_lem_16 (Pi.single β 1) (Pi.single β 1) ω = polynomial_rings_eq_lem_2610 ω β := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [polynomial_rings_eq_lem_2610]
private theorem sum_eq_lem_242 : matrix_linear_prop_of_mvpoly_poly_lem_16 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem measurable_abs_sum_le_lem_2 : matrix_linear_prop_of_mvpoly_poly_lem_16 0 1 ω = ∑ β, (ω β).2 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
end WittSubspaceWeightsNs4

variable {E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)}
  (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) (zmodZmodDef_30 E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem convex_measure_eq_of_zmod_lem_412 (y : ArtinGaloisNs1088 (ZMod (p ^ n))) (E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)) :
    matrix_linear_exists_lem y E ∘ primeZmodDef_18 n = absZmodDef_16 (fun β => ((y β.1.1).val : ℤ)) (zmodZmodDef_30 E) := by
  funext ⟨β, b⟩
  cases b <;> simp [matrix_linear_exists_lem, absZmodDef_16, zmodZmodDef_30, primeZmodDef_18, convex_measure_eq_lem_458]
include d in
theorem convex_measure_eq_of_zmod_lem_106 (x : CoreArithmeticModNs (ArtinGaloisNs1088 (ZMod (p ^ n))) n) : primeZmodDef_38 ζ E σ x =
    d.polynomial_rings_eq_lem_2166.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ sum_eq_lem_4 n) (x.t ∘ sum_eq_lem_4 n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (primeZmodDef_18 n).symm.toEmbedding _ (d.zmod_eq_lem_374 _) fun q hq => (hq ⟨primeZmodDef_18 n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← convex_measure_eq_of_zmod_lem_412 x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, zmodDef_136, primeZmodDef_18, artinGaloisDef_1574, ← zmod_eq_lem_726]
private theorem abs_le_lem_1722 (s t : WittSubspaceNs122 n → ℝ≥0) (c : ℝ) :
    primeZmodDef_38 ζ E σ ⟨0, s, t, c⟩ = d.polynomial_rings_eq_lem_2166.C.cell {ω | c * σ ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (s ∘ sum_eq_lem_4 n) (t ∘ sum_eq_lem_4 n) ω} := by
  rw [convex_measure_eq_of_zmod_lem_106 d, ← d.polynomial_rings_eq_lem_2166.matrix_lt_lem_96]
  congr 1
  funext β
  simp
private theorem abs_le_lem_1664 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n))
    (α : ℝ) :
    primeZmodDef_38 ζ E σ (CoreArithmeticNs3364.convex_measure_eq_lem_7024 n (sum_eq_lem_4 n β) α) = d.polynomial_rings_eq_lem_2166.C.cell {ω | α * σ ≤ polynomial_rings_eq_lem_2610 ω β} := by
  rw [CoreArithmeticNs3364.convex_measure_eq_lem_7024, abs_le_lem_1722 d, convex_measure_eq_lem_6818]
  simp only [convex_measure_eq_lem_3914]
private theorem abs_le_lem_1256 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) :
    primeZmodDef_38 ζ E σ ⟨0, 0, Pi.single (sum_eq_lem_4 n β) 1, 0⟩ = d.polynomial_rings_eq_lem_2166.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [abs_le_lem_1722 d, convex_measure_eq_lem_6818]
  simp only [Pi.zero_comp, zero_mul, sum_eq_lem_242]
private theorem measurable_abs_le_lem_8 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n))
    (a : ℝ) :
    MeasurableSet {ω : ConvexMeasureSitesNs _ | a ≤ polynomial_rings_eq_lem_2610 ω β} :=
  measurableSet_le measurable_const (by unfold polynomial_rings_eq_lem_2610; fun_prop)
private theorem measurable_abs_le_lem_24 (β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n)) :
    MeasurableSet {ω : ConvexMeasureSitesNs _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem zmod_eq_lem_286 : (s.M n).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.M P := by
  have key : ∀ β, primeZmodDef_38 ζ E σ (CoreArithmeticNs3364.convex_measure_eq_lem_7024 n (sum_eq_lem_4 n β) s.A) ⊓ primeZmodDef_38 ζ E σ
      ⟨0, 0, Pi.single (sum_eq_lem_4 n β) 1, 0⟩ =
      d.polynomial_rings_eq_lem_2166.C.cell {ω | P.A ≤ polynomial_rings_eq_lem_2610 ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [abs_le_lem_1664 d, abs_le_lem_1256 d, ← d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld _ _ (measurable_abs_le_lem_8 β _) (measurable_abs_le_lem_24 β), hA]
    rfl
  have := (sum_eq_lem_4 n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold CoreArithmeticNs1034.M ConvexMeasureNs1122.CoreArithmeticNs918
  rw [abs_iff_of_measurable_lem_2 _ ?_]
  · simp only [CoreArithmeticNs3364.M, ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((sum_eq_lem_4 n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((sum_eq_lem_4 n).symm b)
  exact fun β => (measurable_abs_le_lem_8 β _).inter (measurable_abs_le_lem_24 β)
include hA hN hΔ
theorem measurable_abs_zmod_exists_lem : (s.CoreArithmeticNs16 n).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  have := (sum_eq_lem_4 n).nonempty
  have h_eq_hyp_4572 : primeZmodDef_38 ζ E σ (s.core_arithmetic_prop_lem_2 n 1 1) = d.polynomial_rings_eq_lem_2166.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [CoreArithmeticNs3364.core_arithmetic_prop_lem_2, abs_le_lem_1722 d, hN, one_mul]
    congr 1; ext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  have hvol : ∀ β, primeZmodDef_38 ζ E σ (CoreArithmeticNs3364.convex_measure_eq_lem_7024 n (sum_eq_lem_4 n β) (s.A + s.ε * s.N)) =
      d.polynomial_rings_eq_lem_2166.C.cell {ω | P.A + P.Δ ≤ polynomial_rings_eq_lem_2610 ω β} := fun β => by
    rw [abs_le_lem_1664 d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, zmod_eq_lem_286 d hA, CoreArithmeticNs1034.CoreArithmeticNs16, ConvexMeasureNs1122.IsAbsSumExistsPred4,
    d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld _ _ P.measurable_eq_lem_112 (.union ?_ ?_), d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld_2 _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010, sup_le_iff, abs_iff_of_measurable_lem_6 _ fun β => measurable_abs_le_lem_8 β (P.A + P.Δ)]
    simp only [ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      h_eq_hyp_4572, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((sum_eq_lem_4 n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => measurable_abs_le_lem_8 β _)
theorem card_eq_of_zmod_lem_24 (z : ArtinGaloisNs1088 (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (primeZmodDef_38 ζ E σ) =
    d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y (fun β => ((z β.1.1).val : ℤ)) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct _ T)) 0
      ((InjSurjStruct (MatrixLinearNs1650.WittSubspaceNs1048.wittSubspaceDef_1006 n) T).card * P.A - θ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  rw [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmod_eq_lem_286 d hA, measurable_abs_zmod_exists_lem d hA hN hΔ,
    CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, convex_measure_eq_of_zmod_lem_106 d]
  refine congrArg (d.polynomial_rings_eq_lem_2166.M P ⊓ · ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, InjSurjStruct, convex_measure_eq_lem_458])
    | (dsimp only; rw [card_le_lem_1030, hA, hN]; ring)
theorem convex_measure_prop_lem_432 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (primeZmodDef_38 ζ E σ) =
    d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  rw [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmod_eq_lem_286 d hA, measurable_abs_zmod_exists_lem d hA hN hΔ,
    CoreArithmeticNs3364.core_arithmetic_prop_lem_2, convex_measure_eq_of_zmod_lem_106 d]
  refine congrArg (d.polynomial_rings_eq_lem_2166.M P ⊓ · ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [convex_measure_eq_lem_458])
    | (dsimp only; rw [hN]; ring)
end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
