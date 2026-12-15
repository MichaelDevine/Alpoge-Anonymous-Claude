module
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic454Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLePart2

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
    if h : ∃ d, ∀ l, d ≤ l → convexMeasureDef_40 l ∈ N then
      S.IsMatrixLinearExistsPred640 γ ι (N ⊓ low p m h.choose) ⊞₂ S.matrixLinearDef_632 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : CoreArithmeticNs3798 p m} {d : ℕ}

theorem matrix_linear_eq_lem_7706 (h : N.FG) : S.IsMatrixLinearExistsPred624 γ lam ι N = S.IsMatrixLinearExistsPred640 γ ι N := by
  simp [IsMatrixLinearExistsPred624, h]

variable [W.IsDense] (ok : ConvexMeasureSitesNs2 p γ lam)
include ok

open MatrixLinearNs2036 MatrixLinearNs2396

private theorem matrix_linear_le_lem_168 (m d : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) ∧
    ConvexMeasureConeNs14 (S.matrixLinearDef_632 γ lam ι m d) ∧ ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.matrixLinearDef_632 γ lam ι m d) ∧
    ∀ u, ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) u → lam * tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d))) ≤
      tensorLiouvilleDef_126 u (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) +
        tensorLiouvilleDef_126 u (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) →
      FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) u := by
  obtain ⟨hN, hF⟩ := matrix_linear_prop_lem_334 (fun l => matrix_linear_mem_of_submodule_matrix_lem_6 S ok.pf (matrix_linear_eq_lem_8334 (ι := ι) (m := m) l) lam) d
  have c := convex_measure_le_lem_1380 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (m + 1)) ι d))
    ⟨hN, matrix_linear_iff_lem_1192.2 (hF.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))⟩ (matrix_linear_iff_lem_1192.2 (zmod_eq_lem_348 S ok.pf le_rfl))
    (matrix_linear_eq_lem_13828 S ok.pf ok.le d)
  simp only [matrix_linear_iff_lem_1192, matrix_linear_iff_lem_1050] at c
  exact c

theorem matrix_linear_prop_lem_890 (m d : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) ∧
    ConvexMeasureConeNs14 (S.matrixLinearDef_632 γ lam ι m d) ∧ ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.matrixLinearDef_632 γ lam ι m d) :=
  let ⟨o, n, l, _⟩ := S.matrix_linear_le_lem_168 ok m d
  ⟨o, n, l⟩

theorem matrix_linear_prop_lem_1434 (h : N ≤ low p m d) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) (S.IsMatrixLinearExistsPred640 γ ι N) := by
  refine (S.matrix_linear_le_lem_168 ok m d).2.2.2 _ (zmod_eq_lem_348 S ok.pf h) ?_
  have e := matrix_linear_eq_lem_9798 ok.pf ok.le
  have hc := matrix_linear_le_lem_1026 S ok.pf (lam := lam) (ι := ι) h
  rw [convex_measure_eq_lem_500, matrix_linear_eq_lem_2488 S ok.pf h, core_arithmetic_eq_lem_6912 S ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) h) (matrix_linear_le_lem_1164 d),
    inf_eq_left.2 h]
  linarith [congrArg (· * logDef_34 N ⊥) e]

private theorem matrix_linear_eq_lem_2874 (h : convexMeasureDef_40 d ∈ C) :
    S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.matrixLinearDef_632 γ lam ι m (d + 1) =
      S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  have hγ := ok.pf
  have e := disjoint_eq_lem_4 (ι := ι) (p ^ (m + 1)) d
  have sub : IsZmodLePred12 (p ^ (m + 1)) ι d ⊆ IsZmodLePred12 (p ^ (m + 1)) ι (d + 1) := e ▸ Finset.subset_union_left
  have h_abs_eq_hyp_8 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι (d + 1)) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 (p ^ (m + 1)) ι {d}))) :=
    (matrix_linear_iff_lem_1192.1 (WittSubspaceNs122.matrix_linear_eq_lem_3086 (WittSubspaceNs122.core_arithmetic_le_lem_6 _)).1).mono (e ▸ Finset.subset_union_right)
  have h_step_hyp_46630 := zmod_eq_lem_348 S hγ (ι := ι) (inf_le_right : C ⊓ low p m d ≤ _)
  have IsCoreArithmeticLtPred24 := matrix_linear_prop_lem_334 (fun l => matrix_linear_mem_of_submodule_matrix_lem_6 S hγ (matrix_linear_eq_lem_8334 (ι := ι) (m := m) l) lam)
  have h_eq_hyp_6782 := (IsCoreArithmeticLtPred24 d).2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)
  unfold matrixLinearDef_632
  rw [matrix_linear_eq_lem_648 (zmod_eq_lem_348 S hγ inf_le_right) ((IsCoreArithmeticLtPred24 (d + 1)).2.convex_measure_prop_lem_1182
      (convex_measure_eq_lem_6710 _)), matrix_linear_eq_lem_648 h_step_hyp_46630 h_eq_hyp_6782, convex_measure_eq_of_disjoint_lem_68 (disjoint_eq_lem_64 _ d), ← disjoint_eq_lem_4,
    convex_measure_eq_lem_5054, matrix_linear_eq_lem_648 (((closed_disjoint_abs_exists_lem _).1.box _ (h_step_hyp_46630.mono sub) _ (h_eq_hyp_6782.mono sub)))
      ((closed_disjoint_abs_exists_lem _).1.smul _ _ h_abs_eq_hyp_8)]
  congr 1
  have du := matrix_linear_prop_of_zmod_lem S hγ ok.le (matrix_linear_eq_lem_8334 (ι := ι) (m := m) d)
  obtain ⟨𝒦, hK, mem⟩ := convex_measure_eq_lem_4064 (s := Finset.range (d + 1))
    (Z := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) (matrix_linear_lt_lem_292 _) fun l _ => matrix_linear_mem_of_submodule_matrix_lem_6 S hγ (matrix_linear_eq_lem_8334 l) lam
  rw [matrix_linear_eq_lem_11876 h, matrix_linear_eq_lem_9796 S hγ inf_le_right, Finset.range_add_one,
    convex_measure_eq_lem_5106 hK Finset.notMem_range_self (Finset.range_add_one ▸ mem),
    (convex_measure_eq_lem_7626 (matrix_linear_eq_lem_2822 d) du.coreArithmeticDef_824 du.val_fld_2454 du.box du.fix du.fix' (matrix_linear_le_lem_2022 S hγ inf_le_right)
      (IsCoreArithmeticLtPred24 d).2).2.2,
    S.convex_measure_eq_lem_1078 hγ ok.le (matrix_linear_eq_lem_8334 d), matrix_linear_eq_lem_4528, convex_measure_eq_lem_5090]

private theorem matrix_linear_eq_lem_10596 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d') ⊞₂ S.matrixLinearDef_632 γ lam ι m d' =
      S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (S.matrix_linear_eq_lem_2874 ok (h k hk)).trans ih

theorem matrix_linear_eq_lem_10188 (h : ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) :
    S.IsMatrixLinearExistsPred624 γ lam ι C = S.IsMatrixLinearExistsPred640 γ ι (C ⊓ low p m d) ⊞₂ S.matrixLinearDef_632 γ lam ι m d := by
  have hex : ∃ d, ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C := ⟨d, h⟩
  unfold IsMatrixLinearExistsPred624
  split_ifs with h₁
  · exact absurd h₁ (MatrixLinearNs1254.matrix_linear_eq_lem_4876 (eventually_atTop.2 hex))
  rw [← S.matrix_linear_eq_lem_10596 ok hex.choose_spec (le_max_left _ d), S.matrix_linear_eq_lem_10596 ok h (le_max_right _ d)]

theorem matrix_linear_exists_lem_852 (h : MatrixLinearNs1468 N) :
    ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred624 γ lam ι N) ∧ ∃ d, ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (m + 1)) ι d) (S.IsMatrixLinearExistsPred624 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 h
    rw [S.matrix_linear_eq_lem_7706 h]
    exact ⟨(S.matrix_linear_eq_lem_4984 ok.pf h).1, d, zmod_eq_lem_348 S ok.pf hd⟩
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, on⟩ := S.matrix_linear_prop_lem_890 ok (ι := ι) m d
  have s := convex_measure_prop_lem_938 matrix_linear_eq_lem_3368 ⟨(S.matrix_linear_eq_lem_4984 ok.pf (matrix_linear_le_lem_1164 d)).1, _, zmod_eq_lem_348 S ok.pf le_rfl⟩
    ⟨coreArithmeticDef_824, _, on⟩ (S.matrix_linear_eq_lem_4984 ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right)).1
    (S.matrix_linear_prop_lem_1434 ok (N := N ⊓ low p m d) inf_le_right) 1
  simp only [one_smul] at s
  rw [S.matrix_linear_eq_lem_10188 ok hd]
  exact ⟨s.2, d, (closed_disjoint_abs_exists_lem _).1.box _ (zmod_eq_lem_348 S ok.pf inf_le_right) _ on⟩

private theorem matrix_linear_eq_zero_lem_628 (m d : ℕ) : S.matrixLinearDef_632 γ lam ι m d ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (low p m d) = 0 :=
  (convex_measure_eq_lem_5090 _ _).trans (S.matrix_linear_prop_lem_890 ok m d).1

private theorem matrix_linear_prop_lem_1160 (h : N ≤ low p m d) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (S.matrixLinearDef_632 γ lam ι m d) (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.IsMatrixLinearExistsPred640 γ ι N) :=
  ConvexMeasureNs1122.symm (((S.matrix_linear_prop_lem_890 ok m d).1.polynomial_rings_iff_lem_330 _).1 (S.matrix_linear_prop_lem_1434 ok h))

private theorem matrix_linear_exists_lem_1478 (h : N ≤ low p m d) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.matrixLinearDef_632 γ lam ι m d) = -(primeIntegralPrimeDef p γ γ * logDef_34 N ⊥) := by
  have := S.matrix_linear_prop_lem_1160 ok (ι := ι) h
  rw [CoreArithmeticNs3666.ConvexMeasureNs1122, matrix_linear_eq_lem_13806 S ok.pf ok.pf h] at this
  linarith

omit ok [W.IsDense] in
private theorem matrix_linear_exists_lem_708 (hN : N.FG) (hC : MatrixLinearNs1254 C) :
    ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C := by
  obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (disjoint_supp_le_lem (le_max_left _ _)),
    fun l hl => hd' l ((le_max_right _ _).trans hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem matrix_linear_exists_lem_358 {C' : CoreArithmeticNs3798 p m} (hC : MatrixLinearNs1254 C) (hC' : MatrixLinearNs1254 C') :
    ∃ d, (∀ l, d ≤ l → convexMeasureDef_40 l ∈ C) ∧ ∀ l, d ≤ l → convexMeasureDef_40 l ∈ C' := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 (hC.and hC')
  exact ⟨d, fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem matrix_linear_eq_lem_3826 (hN : N.FG) (hC : MatrixLinearNs1254 C) :
    S.IsMatrixLinearExistsPred624 γ lam ι N ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι C = S.IsMatrixLinearExistsPred624 γ lam ι (N ⊔ C) ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι (N ⊓ C) := by
  obtain ⟨d, h_tot_deg_le_hyp_6, h_eq_hyp_7304⟩ := matrix_linear_exists_lem_708 hN hC
  have o := S.matrix_linear_eq_zero_lem_628 ok (ι := ι) m d
  have par := fun {B : CoreArithmeticNs3798 p m} (hB : B ≤ low p m d) => S.matrix_linear_prop_lem_1160 ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have e : N ⊓ (C ⊓ low p m d) = N ⊓ C := by
    rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans h_tot_deg_le_hyp_6)]
  rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_10188 ok h_eq_hyp_7304, S.matrix_linear_eq_lem_10188 ok fun l hl => le_sup_right (a := N) (h_eq_hyp_7304 l hl),
    S.matrix_linear_eq_lem_7706 (matrix_linear_eq_lem_13260 hN inf_le_left), sup_inf_assoc_of_le _ h_tot_deg_le_hyp_6, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 o (par h_tot_deg_le_hyp_6) (par hA),
    core_arithmetic_eq_lem_21074 S ok.pf hN (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) hA), e]
  conv_rhs => rw [convex_measure_eq_lem_5090, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 o (par (inf_le_left.trans h_tot_deg_le_hyp_6)) (par (sup_le h_tot_deg_le_hyp_6 hA))]
  rw [convex_measure_eq_lem_5090 (S.IsMatrixLinearExistsPred640 γ ι (N ⊓ C))]

private theorem matrix_linear_eq_lem_13786 {C' : CoreArithmeticNs3798 p m} (hC : MatrixLinearNs1254 C) (hC' : MatrixLinearNs1254 C') :
    S.IsMatrixLinearExistsPred624 γ lam ι C ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι C' = S.IsMatrixLinearExistsPred624 γ lam ι (C ⊔ C') ⊞₂ S.IsMatrixLinearExistsPred624 γ lam ι (C ⊓ C') := by
  obtain ⟨d, h, h'⟩ := matrix_linear_exists_lem_358 hC hC'
  have o := S.matrix_linear_eq_zero_lem_628 ok (ι := ι) m d
  have par := fun {B : CoreArithmeticNs3798 p m} (hB : B ≤ low p m d) => S.matrix_linear_prop_lem_1160 ok (ι := ι) hB
  have coreArithmeticDef_324 := fun {A A' : CoreArithmeticNs3798 p m} (hA : A ≤ low p m d) (hA' : A' ≤ low p m d) =>
    CoreArithmeticConeNs.core_arithmetic_eq_lem_14712 o o (par hA) (par hA') (par hA) (par hA') (convex_measure_eq_lem_1828 o)
  rw [S.matrix_linear_eq_lem_10188 ok h, S.matrix_linear_eq_lem_10188 ok h', S.matrix_linear_eq_lem_10188 ok fun l hl => le_sup_left (b := C') (h l hl),
    S.matrix_linear_eq_lem_10188 ok fun l hl => Submodule.mem_inf.2 ⟨h l hl, h' l hl⟩, matrix_linear_eq_lem_1356 h h',
    inf_inf_distrib_right,
    ← coreArithmeticDef_324 inf_le_right inf_le_right,
    core_arithmetic_eq_lem_21074 S ok.pf (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right) (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) inf_le_right),
    coreArithmeticDef_324 (sup_le inf_le_right inf_le_right) (inf_le_left.trans inf_le_right)]

private theorem matrix_linear_eq_lem_1706 (hN : N.FG) (hC : MatrixLinearNs1254 C) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 γ lam ι N) (S.IsMatrixLinearExistsPred624 γ lam ι C) = -(primeIntegralPrimeDef p γ γ * logDef_34 N C) := by
  obtain ⟨d, h_tot_deg_le_hyp_6, h_eq_hyp_7304⟩ := matrix_linear_exists_lem_708 hN hC
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_10188 ok h_eq_hyp_7304, ConvexMeasureNs1122.convex_measure_le_lem_3684 (S.matrix_linear_eq_zero_lem_628 ok m d) (S.matrix_linear_prop_lem_1160 ok hA)
      (S.matrix_linear_prop_lem_1160 ok h_tot_deg_le_hyp_6), core_arithmetic_eq_lem_6912 S ok.pf hN (matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) hA), S.matrix_linear_exists_lem_1478 ok h_tot_deg_le_hyp_6,
    matrix_linear_le_lem_2002 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans h_tot_deg_le_hyp_6)]
  ring

omit ok [W.IsDense] in
private theorem matrix_linear_eq_lem_2310 {n n' x y : W.M.F} (o : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) :
    tensorLiouvilleDef_126 (x ⊞₂ n) (y ⊞₂ n) = tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 x n + tensorLiouvilleDef_126 y n + tensorLiouvilleDef_126 n n := by
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 o hy (hx.box o (convex_measure_eq_lem_1828 o)), convex_measure_eq_lem_500 (x ⊞₂ n) y, ConvexMeasureNs1122.convex_measure_le_lem_3684 o hx hy,
    convex_measure_eq_lem_500 (x ⊞₂ n) n, ConvexMeasureNs1122.convex_measure_le_lem_3684 o hx (convex_measure_eq_lem_1828 o), convex_measure_eq_lem_500 n x, convex_measure_eq_lem_500 y x]
  ring

private theorem matrix_linear_eq_lem_12364 {C' : CoreArithmeticNs3798 p m} (hC : MatrixLinearNs1254 C) (hC' : MatrixLinearNs1254 C') :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred624 γ lam ι C) (S.IsMatrixLinearExistsPred624 γ lam ι C') = primeIntegralPrimeDef p γ γ * logDef_34 ⊤ (C ⊔ C') := by
  obtain ⟨d, h, h'⟩ := matrix_linear_exists_lem_358 hC hC'
  have o := S.matrix_linear_eq_zero_lem_628 ok (ι := ι) m d
  have par := fun {B : CoreArithmeticNs3798 p m} (hB : B ≤ low p m d) => S.matrix_linear_prop_lem_1160 ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have hA' : C' ⊓ low p m d ≤ low p m d := inf_le_right
  have fg := fun {B : CoreArithmeticNs3798 p m} (hB : B ≤ low p m d) => matrix_linear_eq_lem_13260 (matrix_linear_le_lem_1164 d) hB
  have mod := congrArg (primeIntegralPrimeDef p γ γ * ·) (matrix_linear_eq_lem_1994 (fg hA) (fg hA'))
  rw [S.matrix_linear_eq_lem_10188 ok h, S.matrix_linear_eq_lem_10188 ok h', matrix_linear_eq_lem_2310 o (par hA) (par hA'), core_arithmetic_eq_lem_6912 S ok.pf (fg hA) (fg hA'),
    S.matrix_linear_exists_lem_1478 ok hA, S.matrix_linear_exists_lem_1478 ok hA', convex_measure_eq_zero_lem_266, ← (convex_measure_eq_lem_916 o).1, (S.matrix_linear_eq_lem_4984 ok.pf (matrix_linear_le_lem_1164 d)).2.2,
    matrix_linear_eq_lem_2210 fun l hl => le_sup_left (b := C') (h l hl), matrix_linear_eq_lem_1356 h h']
  linarith

theorem matrix_linear_prop_lem_918 : MatrixLinearNs722 m (primeIntegralPrimeDef p γ γ) (S.IsMatrixLinearExistsPred624 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.matrix_linear_eq_lem_7706 Submodule.fg_bot).trans (S.matrix_linear_eq_zero_lem_1636 ok.pf)
  top := by
    rw [S.matrix_linear_eq_lem_10188 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq, convex_measure_eq_lem_5090]
    exact S.matrix_linear_eq_zero_lem_628 ok m 0
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_7706 hN', S.matrix_linear_eq_lem_7706 (hN.sup hN'), S.matrix_linear_eq_lem_7706 (matrix_linear_eq_lem_13260 hN inf_le_left)]
      exact core_arithmetic_eq_lem_21074 S ok.pf hN hN'
    · exact S.matrix_linear_eq_lem_3826 ok hN hN'
    · rw [convex_measure_eq_lem_5090, sup_comm, inf_comm]
      exact S.matrix_linear_eq_lem_3826 ok hN' hN
    · exact S.matrix_linear_eq_lem_13786 ok hN hN'
  prop_fld_856 N N' hN hN' := by rw [S.matrix_linear_eq_lem_7706 hN, S.matrix_linear_eq_lem_7706 hN', core_arithmetic_eq_lem_6912 S ok.pf hN hN']
  matrix_linear_eq_lem_1706 _ _ := S.matrix_linear_eq_lem_1706 ok
  matrix_linear_eq_lem_12364 _ _ := S.matrix_linear_eq_lem_12364 ok

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
