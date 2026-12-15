import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurable
import Proofs.ConvexMeasure.ConvexMeasureNs192ExpLe522
import Proofs.MatrixLinear.ConvexMeasureNs192MatrixLinear122
import Proofs.CoreArithmetic.ConvexMeasureNs192CoreArithmetic610
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170 PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs192

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}

section CoreArithmeticNs1798
variable (d : ArtinGaloisNs2300 ζ κ j E)

private theorem convex_measure_eq_lem_832 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) i)) = ζ E (coreArithmeticDef_610 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [submodule_le_lem_56, (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.bot, core_arithmetic_eq_zero_lem_144, sum_eq_zero_lem_134 h d.deriv_norm_eventually_lem, artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_zero_lem_734]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [core_arithmetic_eq_lem_15962 h d.deriv_norm_eventually_lem _ ⟨i, lt⟩, zmodZmodDef] using
      d.b.zmod_le_fld_2 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem convex_measure_eq_lem_4990 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) (i + 1))) = ζ E (coreArithmeticDef_610 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.abelianHeightsDef_790 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (core_arithmetic_eq_lem_15962 h d.deriv_norm_eventually_lem (β, true) ⟨i, _⟩).symm

private theorem convex_measure_eq_of_zmod_lem_594 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.convexMeasureDef_42 β z).up = artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0 + z • convexMeasureDef_40 1) (j β + 1))) :=
  congrArg (artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β)) ((d.b.X β).zmod_eq_lem_862 z)

private theorem convex_measure_eq_lem_2534 (β : σ) :
    (d.convexMeasureDef_42 β 0).up = artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (j β + 1))) := by
  rw [convex_measure_eq_of_zmod_lem_594, _root_.zero_smul, add_zero]

private def absDef_106 : σ × Bool → PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureCellNs8 W.M
  | (β, false) => d.convexMeasureDef_42 β 0
  | (β, true) => d.convexMeasureDef_36 β

private theorem convex_measure_prop_of_abs_lem_24 : ∀ q, (absDef_106 d q).up = ζ E (coreArithmeticDef_610 n q (j q.1 + 1))
  | (β, false) => (convex_measure_eq_lem_2534 d β).trans (convex_measure_eq_lem_832 d β le_rfl)
  | (β, true) => convex_measure_eq_lem_4990 d β le_rfl

private def IsConvexMeasureExistsPred138 : ConvexMeasureNs992 (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.tensorLiouvilleDef_10 (flat σ) (flat σ).measurable

private theorem convex_measure_eq_lem_246 : ∃ f : σ × Bool → Lp ℝ 2 (IsConvexMeasureExistsPred138 d).ν,
    (∀ q, f q =ᵐ[(IsConvexMeasureExistsPred138 d).ν] fun x => x q) ∧
      ∀ q, (IsConvexMeasureExistsPred138 d).core_arithmetic_eq_of_matrix_lem_476 (f q) = ζ E (coreArithmeticDef_610 n q (j q.1 + 1)) := by
  have cells : ∀ q a, (IsConvexMeasureExistsPred138 d).cell {x | a ≤ x q} = (absDef_106 d q).up.step a ∧
      (IsConvexMeasureExistsPred138 d).cell {x | a ≤ -x q} = (absDef_106 d q).deriv_norm_integral_le_lem_2.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.convex_measure_eq_lem_5328.abs_le_fld_12 β a, d.convex_measure_eq_lem_5328.abs_le_fld_6 β a⟩
    · exact ⟨d.convex_measure_eq_lem_5328.abs_le_fld_10 β a, d.convex_measure_eq_lem_5328.abs_le_fld_18 β a⟩
  choose f hf core_arithmetic_eq_of_matrix_lem_476 _ using FilteredRingGrading.convex_measure_eq_lem_4896 (IsConvexMeasureExistsPred138 d) cells
  exact ⟨f, hf, fun q => (core_arithmetic_eq_of_matrix_lem_476 q).trans (convex_measure_prop_of_abs_lem_24 d q)⟩

include d in
private theorem convex_measure_eq_lem_1310 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    PolynomialRingsNs74 (b • ζ E w ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun q => a q • ζ E (coreArithmeticDef_610 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.deriv_norm_eventually_lem, ← sum_mem_lem_702 h d.deriv_norm_eventually_lem, ← h.add E _ _ d.deriv_norm_eventually_lem]
  exact d.ex.normal E _ d.deriv_norm_eventually_lem

include d in
private theorem convex_measure_eq_lem_6654 (q q' : σ × Bool) :
    tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n q (j q.1 + 1))) (ζ E (coreArithmeticDef_610 n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def convexMeasureDef_190 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  coreArithmeticDef_610 n (β, false) (j β) + coreArithmeticDef_610 n (β, true) 1 + coreArithmeticDef_610 n (β, false) (j β + 1)

private theorem convex_measure_eq_lem_2764 (β : σ) : d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up = ζ E (convexMeasureDef_190 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [ArtinGaloisNs2300.convexMeasureDef_18, artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150, convexMeasureDef_190, h.add E _ _ d.deriv_norm_eventually_lem, h.add E _ _ d.deriv_norm_eventually_lem,
    ← convex_measure_eq_lem_832 d β (j β).le_succ, ← convex_measure_eq_lem_4990 d β (Nat.zero_le _),
    ← convex_measure_eq_lem_832 d β le_rfl, convex_measure_eq_lem_2534]

private theorem convex_measure_eq_lem_6714 (β : σ) (a : ℝ) :
    (IsConvexMeasureExistsPred138 d).ConvexMeasureShiftNs2 ((ζ E (convexMeasureDef_190 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, core_arithmetic_eq_of_matrix_lem_476⟩ := convex_measure_eq_lem_246 d
  rw [← convex_measure_eq_lem_2764 d, show (d.convexMeasureDef_42 β 0).up = _ from convex_measure_prop_of_abs_lem_24 d (β, false), ← core_arithmetic_eq_of_matrix_lem_476]
  exact ((IsConvexMeasureExistsPred138 d).convex_measure_eq_lem_1386 (fun b G hG => d.convex_measure_eq_lem_4394 β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def sumDef_502 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_eq_lem_1500 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, sumDef_502 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [sumDef_502, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem convex_measure_eq_lem_3798 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n q i)) (ζ E (convexMeasureDef_190 n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [convexMeasureDef_190, core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem, core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem, core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ hi (d.lt β).le,
    core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), core_arithmetic_eq_lem_12212 h d.deriv_norm_eventually_lem _ _ hi (d.lt β)]

include d in
private theorem convex_measure_eq_lem_5374 (β : σ) (q : σ × Bool) :
    tensorLiouvilleDef_126 (ζ E (coreArithmeticDef_610 n q (j q.1 + 1))) (ζ E (convexMeasureDef_190 n j β)) =
      sumDef_502 j β q * ((j q.1 + 1) * κ) := by
  rw [convex_measure_eq_lem_3798 d β q (d.lt _), sumDef_502, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem convex_measure_eq_lem_1252 (β : σ) : norm_integral_eq_of_measurable_lem (ζ E (convexMeasureDef_190 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← convex_measure_eq_zero_lem_266]
  nth_rw 2 [convexMeasureDef_190]
  rw [core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem, core_arithmetic_le_lem_224 h d.deriv_norm_eventually_lem]
  simp only [convex_measure_eq_lem_500 (ζ E (convexMeasureDef_190 n j β))]
  rw [convex_measure_eq_lem_3798 d β _ (d.lt β).le, convex_measure_eq_lem_3798 d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    convex_measure_eq_lem_3798 d β _ (d.lt β)]
  simp
  ring

private theorem sum_eq_lem_1420 (β : σ) :
    ∑ q, sumDef_502 j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, sum_eq_lem_1500]
  simp [sumDef_502]
  field_simp
  ring

private theorem convex_measure_prop_lem_818 (β : σ) (c : ℝ) :
    d.C.ConvexMeasureShiftNs2 ((d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up).step c) := fun F hF => by
  have h := convex_measure_eq_lem_6714 d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← convex_measure_eq_lem_2764 d] at h

private theorem abs_le_lem_1424 (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (artinGaloisDef_1050 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up).step (c + c') := by
  rw [d.convex_measure_eq_lem_4776, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.convex_measure_eq_lem_5328.abs_le_fld_12, ← d.artin_galois_le_lem_818]
  exact FilteredRingGrading.convex_measure_le_lem_2472 _ _ c c'

private theorem integral_le_lem_122 (β : σ) (A : Set (ConvexMeasureSitesNs σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    matrixLinearDef_900 (d.C.cell A ⊓ (d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, core_arithmetic_eq_of_matrix_lem_476⟩ := convex_measure_eq_lem_246 d
  obtain ⟨μ, _, fst, h_measurable_hyp_40, law⟩ :=
    measurable_eq_lem_182 (IsConvexMeasureExistsPred138 d) hf core_arithmetic_eq_of_matrix_lem_476 (convex_measure_eq_lem_6714 d β) (convex_measure_eq_lem_1310 d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have mvpoly_poly_exists_lem_126 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := convex_measure_prop_of_measurable_sum_lem_6 μ (v := fun q => (j q.1 + 1) * κ) (r := sumDef_502 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [sum_eq_lem_1420]; nlinarith [mvpoly_poly_exists_lem_126.1]) (by positivity)
    (by rw [sum_eq_lem_1420]; nlinarith [mvpoly_poly_exists_lem_126.2])
    (fun c b => by simpa only [convex_measure_eq_lem_6654 d, convex_measure_eq_lem_5374 d, convex_measure_eq_lem_1252 d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [sum_eq_lem_1500]; exact h _ hx
  rw [h_measurable_hyp_40 _ _ hA', fst, show (IsConvexMeasureExistsPred138 d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (IsConvexMeasureExistsPred138 d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [convex_measure_eq_lem_2764 d]
  exact tail

end CoreArithmeticNs1798

theorem convex_measure_eq_lem_3952 : IsPrimeZmodExistsPred4 := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.polynomial_rings_eq_lem_2166 with
    Ξ := fun β c => (d.convexMeasureDef_18 β ⊞₂ (d.convexMeasureDef_42 β 0).up).step c
    polynomial_rings_prop_lem_2038 := convex_measure_prop_lem_818 d
    inf_le := abs_le_lem_1424 d
    tail := fun β A c s hA hs h => integral_le_lem_122 d β A c s hA hs h }, rfl⟩

end Arithmetic2.EffectiveAbcEngine
