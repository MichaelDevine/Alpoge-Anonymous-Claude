module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic454
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50
import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLe

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

structure ConvexMeasureSitesNs2 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : CombinatoricsGraphNs812 p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < primeIntegralPrimeDef p γ γ

namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def matrixLinearDef_632 (m d : ℕ) : W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range d) (fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) ⊞₂
    lam • convexMeasureDef_424 W (IsZmodLePred12 (p ^ (m + 1)) ι d)

open Classical in
def IsMatrixLinearExistsPred624 (N : CoreArithmeticNs3798 p m) : W.M.F :=
  if N.FG then S.IsMatrixLinearExistsPred640 γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → convexMeasureDef_40 l ∈ N then S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m h.choose) ⊞₂ S.matrixLinearDef_632 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : CoreArithmeticNs3798 p m} {d : ℕ}
theorem matrix_linear_eq_lem_7706 (h : N.FG) : S.IsMatrixLinearExistsPred624 γ lam ι N = S.IsMatrixLinearExistsPred640 γ ι N := ite_eq_left h

variable [W.IsDense] (ok : ConvexMeasureSitesNs2 p γ lam)
include ok

open MatrixLinearNs2036 MatrixLinearNs2396

omit ok in
private theorem matrix_linear_eq_lem_2694 (hγ : CombinatoricsGraphNs812 p γ) (m d : ℕ) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) :=
  matrix_linear_prop_lem_334 (fun l => matrix_linear_mem_of_submodule_matrix_lem_6 S hγ (matrix_linear_eq_lem_8334 l) lam) d

private theorem matrix_linear_le_lem_168 (m d : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) ∧
    ConvexMeasureConeNs14 (S.matrixLinearDef_632 γ lam ι m d) ∧ ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.matrixLinearDef_632 γ lam ι m d) ∧
    ∀ u, ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) u → lam * tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d))) ≤
      tensorLiouvilleDef_126 u (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) +
        tensorLiouvilleDef_126 u (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) →
      FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.matrix_linear_eq_lem_2694 (lam := lam) (ι := ι) ok.pf m d
  have := convex_measure_le_lem_1380 (B := .core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (m + 1)) ι d)) ⟨cN, matrix_linear_iff_lem_1192.2 (cF.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))⟩
    (matrix_linear_iff_lem_1192.2 (zmod_eq_lem_348 S ok.pf le_rfl)) (matrix_linear_eq_lem_13828 S ok.pf ok.le d)
  simpa only [matrixLinearDef_632, matrix_linear_iff_lem_1050, matrix_linear_iff_lem_1192, matrix_linear_eq_lem_13914] using this

theorem matrix_linear_prop_lem_890 (m d : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) ∧ ConvexMeasureConeNs14 (S.matrixLinearDef_632 γ lam ι m d) ∧
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.matrixLinearDef_632 γ lam ι m d) :=
  (S.matrix_linear_le_lem_168 ok m d).imp_right fun h => h.imp_right And.left

theorem matrix_linear_prop_lem_1434 (h : N ≤ low p m d) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) (S.IsMatrixLinearExistsPred640 γ ι N) := by
  refine (S.matrix_linear_le_lem_168 ok m d).2.2.2 _ (zmod_eq_lem_348 S ok.pf h) ?_
  rw [convex_measure_eq_lem_500, S.matrix_linear_eq_lem_2488 ok.pf h, S.matrix_linear_eq_lem_13806 ok.pf ok.pf h, ← mul_assoc, ← matrix_linear_eq_lem_9798 ok.pf ok.le, add_mul]
  exact add_le_add_right (matrix_linear_le_lem_1026 S ok.pf h) _

private theorem matrix_linear_eq_lem_2874 (h : convexMeasureDef_40 d ∈ C) : S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.matrixLinearDef_632 γ lam ι m (d + 1) =
    S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  have h_eq_hyp_6636 := matrix_linear_prop_of_zmod_lem S ok.pf ok.le (matrix_linear_eq_lem_8334 (ι := ι) (m := m) d)
  have f₁ := matrix_linear_le_lem_2022 (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.matrix_linear_eq_lem_2694 (lam := lam) (ι := ι) ok.pf m d).2
  have h_le_hyp_1852 := zmod_eq_lem_348 (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have h_eq_hyp_4378 := (S.matrix_linear_eq_lem_2694 (lam := lam) (ι := ι) ok.pf m (d + 1)).2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)
  have flat : ConvexMeasureFlatNs2 (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) :=
    convex_measure_eq_lem_4064 (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _) fun l _ => matrix_linear_mem_of_submodule_matrix_lem_6 S ok.pf (matrix_linear_eq_lem_8334 l) lam
  have h_eq_hyp_8738 := (((closed_abs_eq_lem_2 _).1.box _ f₁ _ f₂).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono
    ((disjoint_eq_lem_4 _ d).ge.trans' Finset.subset_union_left)
  have h_eq_hyp_8932 := ((closed_disjoint_abs_exists_lem _).1.smul lam _ ((convex_measure_eq_lem_6708 (W := W) ⟨_, convex_measure_eq_lem_6710 _⟩).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))).mono
    ((disjoint_eq_lem_4 (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [matrixLinearDef_632, matrixLinearDef_632, matrix_linear_eq_lem_648 h_le_hyp_1852 h_eq_hyp_4378, matrix_linear_eq_lem_648 (f₁.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) (f₂.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)),
    matrix_linear_eq_lem_11876 h, matrix_linear_eq_lem_9796 S ok.pf inf_le_right, Finset.range_add_one, flat.matrix_linear_prop_lem_14 Finset.notMem_range_self,
    (convex_measure_eq_lem_7626 (matrix_linear_eq_lem_2822 d) h_eq_hyp_6636.coreArithmeticDef_824 h_eq_hyp_6636.val_fld_2454 h_eq_hyp_6636.box h_eq_hyp_6636.fix h_eq_hyp_6636.fix' f₁ f₂).2.2,
    S.convex_measure_eq_lem_1078 ok.pf ok.le (matrix_linear_eq_lem_8334 d), matrix_linear_eq_lem_4528, convex_measure_eq_lem_5090 (lam • IsMvpolyPolyIdealEqZeroPred12 W _), ← matrix_linear_eq_lem_648 h_eq_hyp_8738 h_eq_hyp_8932, ← convex_measure_eq_lem_5054,
    disjoint_eq_lem_4, ← convex_measure_eq_of_disjoint_lem_68 (disjoint_eq_lem_64 _ d)]

private theorem matrix_linear_eq_lem_10596 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d') ⊞₂ S.matrixLinearDef_632 γ lam ι m d' = S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.matrix_linear_eq_lem_2874 ok (h d' hd), ih]

theorem matrix_linear_eq_lem_10188 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) :
    S.IsMatrixLinearExistsPred624 γ lam ι C = S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C := ⟨d, h⟩
  rw [IsMatrixLinearExistsPred624, ite_eq_right (MatrixLinearNs1254.matrix_linear_eq_lem_4876 (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.matrix_linear_eq_lem_10596 ok ex.choose_spec (le_max_left _ d), S.matrix_linear_eq_lem_10596 ok h (le_max_right _ d)]

theorem matrix_linear_exists_lem_852 (h : MatrixLinearNs1468 N) :
    ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred624 γ lam ι N) ∧ ∃ d, ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 h
    rw [S.matrix_linear_eq_lem_7706 h]
    exact ⟨(S.matrix_linear_eq_lem_4984 ok.pf h).1, d, zmod_eq_lem_348 S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, on⟩ := S.matrix_linear_prop_lem_890 (ι := ι) ok m d
    rw [S.matrix_linear_eq_lem_10188 ok hd]
    refine ⟨?_, d, (closed_disjoint_abs_exists_lem _).1.box _ (zmod_eq_lem_348 S ok.pf inf_le_right) _ on⟩
    simpa using (convex_measure_prop_lem_938 matrix_linear_eq_lem_3368 ⟨(S.matrix_linear_eq_lem_4984 ok.pf (matrix_linear_le_lem_1164 d)).1, _, zmod_eq_lem_348 S ok.pf le_rfl⟩ ⟨coreArithmeticDef_824, _, on⟩
      (S.matrix_linear_eq_lem_4984 ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right)).1 (S.matrix_linear_prop_lem_1434 ok inf_le_right) 1).2

private theorem matrix_linear_eq_zero_lem_628 (m d : ℕ) : S.matrixLinearDef_632 γ lam ι m d ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (low p m d) = 0 := (S.matrix_linear_prop_lem_890 ok m d).1.symm

private theorem matrix_linear_prop_lem_1160 (h : N ≤ low p m d) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (S.matrixLinearDef_632 γ lam ι m d) (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.IsMatrixLinearExistsPred640 γ ι N) :=
  ((S.matrix_linear_prop_lem_890 ok m d).1.convex_measure_iff_lem_44.1 (S.matrix_linear_prop_lem_1434 ok h)).symm

private theorem matrix_linear_exists_lem_1478 (h : N ≤ low p m d) : tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.matrixLinearDef_632 γ lam ι m d) = -(primeIntegralPrimeDef p γ γ * logDef_34 N ⊥) := by
  rw [← S.matrix_linear_eq_lem_13806 ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.matrix_linear_prop_lem_1160 ok h)

omit ok [W.IsDense] in
private theorem matrix_linear_exists_lem_708 (hN : N.FG) (hC : MatrixLinearNs1254 C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C := by
  obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (disjoint_supp_le_lem (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem matrix_linear_exists_lem_358 {C' : CoreArithmeticNs3798 p m} (hC : MatrixLinearNs1254 C) (hC' : MatrixLinearNs1254 C') :
    ∃ d, (∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) ∧ ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem matrix_linear_eq_lem_3826 (hN : N.FG) (hC : MatrixLinearNs1254 C) :
    S.IsMatrixLinearExistsPred624 γ lam ι N ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι C = S.IsMatrixLinearExistsPred624 γ lam ι (N ⊔ C) ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, log_eventually_lem_8⟩ := matrix_linear_exists_lem_708 hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_7706 (matrix_linear_eq_lem_13260 hN inf_le_left), S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8,
    S.matrix_linear_eq_lem_10188 ok fun l hl => Submodule.mem_sup_right (log_eventually_lem_8 l hl), sup_inf_assoc_of_le _ hd,
    ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (S.matrix_linear_eq_zero_lem_628 ok m d) (S.matrix_linear_prop_lem_1160 ok hd) (S.matrix_linear_prop_lem_1160 ok inf_le_right),
    S.core_arithmetic_eq_lem_21074 ok.pf hN (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right), inf, convex_measure_eq_lem_5090 (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ _)),
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (S.matrix_linear_eq_zero_lem_628 ok m d) (S.matrix_linear_prop_lem_1160 ok (inf_le_left.trans hd)) (S.matrix_linear_prop_lem_1160 ok sup), convex_measure_eq_lem_5090]

private theorem matrix_linear_eq_lem_13786 {C' : CoreArithmeticNs3798 p m} (hC : MatrixLinearNs1254 C) (hC' : MatrixLinearNs1254 C') :
    S.IsMatrixLinearExistsPred624 γ lam ι C ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι C' = S.IsMatrixLinearExistsPred624 γ lam ι (C ⊔ C') ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι (C ⊓ C') := by
  obtain ⟨d, log_eventually_lem_8, h_mvpoly_poly_mem_hyp_16⟩ := matrix_linear_exists_lem_358 hC hC'
  have matrix_linear_eq_lem_3368 := S.matrix_linear_eq_zero_lem_628 (ι := ι) ok m d
  have two : ∀ {A A' : CoreArithmeticNs3798 p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.IsMatrixLinearExistsPred640 γ ι A ⊞₂ S.matrixLinearDef_632 γ lam ι m d) ⊞₂ (S.IsMatrixLinearExistsPred640 γ ι A' ⊞₂ S.matrixLinearDef_632 γ lam ι m d) =
        (S.IsMatrixLinearExistsPred640 γ ι A ⊞₂ S.IsMatrixLinearExistsPred640 γ ι A') ⊞₂ (S.matrixLinearDef_632 γ lam ι m d ⊞₂ S.matrixLinearDef_632 γ lam ι m d) := fun hA hA' =>
    (CoreArithmeticConeNs.core_arithmetic_eq_lem_14712 matrix_linear_eq_lem_3368 matrix_linear_eq_lem_3368 (S.matrix_linear_prop_lem_1160 ok hA) (S.matrix_linear_prop_lem_1160 ok hA') (S.matrix_linear_prop_lem_1160 ok hA) (S.matrix_linear_prop_lem_1160 ok hA')
      (convex_measure_eq_lem_1828 matrix_linear_eq_lem_3368)).symm
  rw [S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8, S.matrix_linear_eq_lem_10188 ok h_mvpoly_poly_mem_hyp_16, S.matrix_linear_eq_lem_10188 ok fun l hl => Submodule.mem_sup_left (log_eventually_lem_8 l hl),
    S.matrix_linear_eq_lem_10188 ok fun l hl => Submodule.mem_inf.2 ⟨log_eventually_lem_8 l hl, h_mvpoly_poly_mem_hyp_16 l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, matrix_linear_eq_lem_1356 log_eventually_lem_8 h_mvpoly_poly_mem_hyp_16, inf_inf_distrib_right,
    S.core_arithmetic_eq_lem_21074 ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right) (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right)]

private theorem matrix_linear_eq_lem_1706 (hN : N.FG) (hC : MatrixLinearNs1254 C) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 γ lam ι N) (S.IsMatrixLinearExistsPred624 γ lam ι C) = -(primeIntegralPrimeDef p γ γ * logDef_34 N C) := by
  obtain ⟨d, hd, log_eventually_lem_8⟩ := matrix_linear_exists_lem_708 hN hC
  rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8,
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (S.matrix_linear_eq_zero_lem_628 ok m d) (S.matrix_linear_prop_lem_1160 ok inf_le_right) (S.matrix_linear_prop_lem_1160 ok hd), S.matrix_linear_exists_lem_1478 ok hd,
    S.core_arithmetic_eq_lem_6912 ok.pf hN (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right), matrix_linear_le_lem_2002 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem matrix_linear_eq_lem_12364 {C' : CoreArithmeticNs3798 p m} (hC : MatrixLinearNs1254 C) (hC' : MatrixLinearNs1254 C') :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 γ lam ι C) (S.IsMatrixLinearExistsPred624 γ lam ι C') = primeIntegralPrimeDef p γ γ * logDef_34 ⊤ (C ⊔ C') := by
  obtain ⟨d, log_eventually_lem_8, h_mvpoly_poly_mem_hyp_16⟩ := matrix_linear_exists_lem_358 hC hC'
  have matrix_linear_eq_lem_3368 := S.matrix_linear_eq_zero_lem_628 (ι := ι) ok m d
  have fg : ∀ A : CoreArithmeticNs3798 p m, (A ⊓ low p m d).FG := fun _ => matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right
  have par : ∀ A : CoreArithmeticNs3798 p m, CoreArithmeticNs3666.ConvexMeasureNs1122 (S.matrixLinearDef_632 γ lam ι m d) (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.IsMatrixLinearExistsPred640 γ ι (A ⊓ low p m d)) :=
    fun _ => S.matrix_linear_prop_lem_1160 ok inf_le_right
  have self : tensorLiouvilleDef_126 (S.matrixLinearDef_632 γ lam ι m d) (S.matrixLinearDef_632 γ lam ι m d) = primeIntegralPrimeDef p γ γ * logDef_34 (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (convex_measure_eq_lem_1828 matrix_linear_eq_lem_3368), convex_measure_eq_lem_500, S.matrix_linear_exists_lem_1478 ok le_rfl, neg_neg]
  rw [S.matrix_linear_eq_lem_10188 ok log_eventually_lem_8, S.matrix_linear_eq_lem_10188 ok h_mvpoly_poly_mem_hyp_16, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (par C') ((par C).box matrix_linear_eq_lem_3368 (convex_measure_eq_lem_1828 matrix_linear_eq_lem_3368)),
    convex_measure_eq_lem_500, convex_measure_eq_lem_500 (_ ⊞₂ _), CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (par C) (par C'), CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (par C) (convex_measure_eq_lem_1828 matrix_linear_eq_lem_3368),
    self, convex_measure_eq_lem_500 (S.matrixLinearDef_632 γ lam ι m d), S.matrix_linear_exists_lem_1478 ok inf_le_right, S.matrix_linear_exists_lem_1478 ok inf_le_right,
    S.core_arithmetic_eq_lem_6912 ok.pf (fg C') (fg C), matrix_linear_eq_lem_2210 fun l hl => Submodule.mem_sup_left (log_eventually_lem_8 l hl), matrix_linear_eq_lem_1356 log_eventually_lem_8 h_mvpoly_poly_mem_hyp_16,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (matrix_linear_eq_lem_1994 (fg C) (fg C'))]
  ring

theorem matrix_linear_prop_lem_918 : MatrixLinearNs722 m (primeIntegralPrimeDef p γ γ) (S.IsMatrixLinearExistsPred624 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.matrix_linear_eq_lem_7706 Submodule.fg_bot).trans (S.matrix_linear_eq_zero_lem_1636 ok.pf)
  top := by
    rw [S.matrix_linear_eq_lem_10188 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.matrix_linear_prop_lem_890 ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_7706 hN', S.matrix_linear_eq_lem_7706 (hN.sup hN'), S.matrix_linear_eq_lem_7706 (matrix_linear_eq_lem_13260 hN inf_le_left), S.core_arithmetic_eq_lem_21074 ok.pf hN hN']
    · exact S.matrix_linear_eq_lem_3826 ok hN hN'
    · rw [convex_measure_eq_lem_5090, sup_comm, inf_comm, S.matrix_linear_eq_lem_3826 ok hN' hN]
    · exact S.matrix_linear_eq_lem_13786 ok hN hN'
  prop_fld_856 N N' hN hN' := by rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_7706 hN', S.core_arithmetic_eq_lem_6912 ok.pf hN hN']
  matrix_linear_eq_lem_1706 N C hN hC := S.matrix_linear_eq_lem_1706 ok hN hC
  matrix_linear_eq_lem_12364 C C' hC hC' := S.matrix_linear_eq_lem_12364 ok hC hC'

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
