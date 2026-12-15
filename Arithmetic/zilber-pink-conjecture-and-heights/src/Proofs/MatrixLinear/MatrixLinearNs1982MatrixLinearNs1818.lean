import Proofs.MatrixLinear.MatrixLinearNs1982ModuleUnit
import Proofs.ComplexAnalytic.MatrixLinearNs1982ZmodZmod

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix Complex Filter Topology Metric PureShimura.L PureShimura.CombinatoricsGraphNs1064.Y PureShimura.Z.PolynomialRingsNs1000
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110 core_arithmetic_iff_lem_476)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred idealIdealDef matrixMatrixDef_4)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k : ℕ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {Z Z' n : IsPolynomialRingsEqPred490 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} {W : AddSubmonoid (IsPolynomialRingsEqPred490 D.n ℂ)}
  {ι : Type} {v : ι → IsPolynomialRingsEqPred490 D.n ℂ}

variable (ψ k x Z S W) in
def MatrixLinearNs1818 : Prop := ∀ s ∈ W, ConvexMeasureSitesNs2 x (s + Z) ∧ ‖val ψ k x (s + Z)‖ ≤ S
variable (cn : IsDiffAbsExistsPred) (h : Ab 𝒲) (w : ∀ s ∈ W, s ∈ 𝒲)
include cn h w
theorem MatrixLinearNs1818.matrix_linear_eq_lem_192 (b : MatrixLinearNs1818 ψ k x Z S W) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (d : ConvexMeasureOrderNs ψ k n P c) (hn : ∀ r : ℝ, (r : ℂ) • n ∈ W) {t : ℝ}
    (t0 : 0 ≤ t) : MatrixLinearNs1818 ψ k x ((I * t) • n + Z) (Real.exp (c * t) * S) W := fun s hs => by
  have o := (b s hs).1
  have m1 := add_mem (w s hs) m
  have log_sum_prod_exists_lem : n ∈ 𝒲 := by simpa using w _ (hn 1)
  have co := fun (ζ : ℂ) z => IsAbsPropPred42 (ψ := ψ) (k := k) cn h hx m1 (𝒲.smul_mem ζ log_sum_prod_exists_lem) o (d.ok _ (combinatorics_graph_eq_lem_30 o).1 ζ z)
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (h.polynomial_rings_eq_lem_90 m1) x hx _ (combinatorics_graph_eq_lem_30 o)).1)
  have i := t0.trans_eq (mvpoly_poly_tot_deg_ne_zero_lem t).symm
  rw [add_left_comm, (co _ i).2, norm_div, div_le_iff₀ j, mul_assoc]
  refine ⟨(co _ i).1, d.IsMatrixLinearLePred76 _ (combinatorics_graph_eq_lem_30 o).1 _ (fun r => ?_) t t0⟩
  have := (b _ (add_mem (hn r) hs)).2
  rwa [add_assoc, (co _ (ofReal_im r).ge).2, norm_div, div_le_iff₀ j] at this
variable (d : ∀ i, ConvexMeasureOrderNs ψ k (v i) P c ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ W)
include d
theorem MatrixLinearNs1818.core_arithmetic_prop_lem_8 (b : MatrixLinearNs1818 ψ k x 0 S W) (hx : x ∈ D.X) {t : ι → ℝ} (t0 : ∀ i, 0 ≤ t i) (s : Finset ι) :
    MatrixLinearNs1818 ψ k x (∑ i ∈ s, (I * t i) • v i) (Real.exp (c * ∑ i ∈ s, t i) * S) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using b
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, mul_add, Real.exp_add, mul_assoc]
    exact ih.matrix_linear_eq_lem_192 cn h w hx (sum_mem fun i _ => by rw [mul_smul]; exact 𝒲.smul_mem _ (w _ ((d i).2 _))) (d i).1 (d i).2 (t0 i)
theorem shift (hx : x ∈ D.X) (m : Z ∈ 𝒲) (o : ConvexMeasureSitesNs2 x Z) (r : ι → ℝ) (s : Finset ι) : ConvexMeasureSitesNs2 x (∑ i ∈ s, (r i : ℂ) • v i + Z) ∧
    ((∀ i, ∃ m : ℤ, r i = P * m) → val ψ k x (∑ i ∈ s, (r i : ℂ) • v i + Z) = val ψ k x Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, zero_add]; exact ⟨o, fun _ => rfl⟩
  | insert i s n ih =>
    have co := IsAbsPropPred42 (ψ := ψ) (k := k) cn h hx (add_mem (sum_mem fun i _ => w _ ((d i).2 (r i))) m) (w _ ((d i).2 (r i))) ih.1
      ((d i).1.ok _ (combinatorics_graph_eq_lem_30 ih.1).1 _ (ofReal_im _).ge)
    rw [Finset.sum_insert n, add_assoc]
    refine ⟨co.1, fun e => co.2.trans ?_⟩
    obtain ⟨m, e'⟩ := e i
    rw [e', (d i).1.convex_measure_exists_lem_240 _ (combinatorics_graph_eq_lem_30 ih.1).1]
    exact ih.2 e
theorem ArtinGaloisStruct12 [Fintype ι] (hψ : D.ComplexAnalyticNs154 ψ) (ch : ComplexAnalyticNs30 D) (P0 : 0 < P) (sp : ∀ s ∈ W, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i)
    {K : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hK : IsCompact K ∧ K ⊆ D.X) : ∃ S, ∀ x ∈ K, MatrixLinearNs1818 ψ k x 0 S W := by
  have ok : ∀ x ∈ D.X, ∀ r : ι → ℝ, ConvexMeasureSitesNs2 x (∑ i, (r i : ℂ) • v i) := fun x hx r => by
    simpa only [add_zero] using (shift cn h w d hx (zero_mem _) (matrix_linear_eq_lem_3778 hx) r Finset.univ).1
  have m : ∀ z : ι → ℂ, ∑ i, z i • v i ∈ 𝒲 := fun z => sum_mem fun i _ => 𝒲.smul_mem _ (by simpa using w _ ((d i).2 1))
  obtain ⟨S, hS⟩ := (((isCompact_closedBall (0 : ι → ℝ) P).image (f := fun r i => (r i : ℂ)) (by fun_prop)).prod
    (hK.1.image_of_continuousOn (ch.matrix_linear_eq_lem_6810.2.mono hK.2))).exists_bound_of_continuousOn
      (f := fun q : (ι → ℂ) × (Fin ch.N → ℂ) => val ψ k (ch.pt q.2) (∑ i, q.1 i • v i)) (by
        rintro ⟨_, _⟩ ⟨⟨r, -, rfl⟩, x, hx, rfl⟩
        have u := (ch.bij.2 x (hK.2 hx)).1
        exact (matrix_linear_eq_lem_5376 cn hψ ch (F := fun z : ι → ℂ => ∑ i, z i • v i) (Finset.analyticAt_fun_sum _ fun i _ =>
          AnalyticAt.smul (f := fun z : ι → ℂ => z i) (g := fun _ => v i) (analyticAt_pi_iff.1 analyticAt_id i) analyticAt_const) (fun z => h.polynomial_rings_eq_lem_90 (m z)) u
            (ok _ (ch.bij.1 _ u).1 r)).continuousAt.continuousWithinAt)
  refine ⟨S, fun x hx s hs => ?_⟩
  obtain ⟨r, rfl⟩ := sp s hs
  rw [add_zero]
  refine ⟨ok x (hK.2 hx) r, ?_⟩
  choose n r' abelianHeightsDef_526 r1 e using fun i => zmodZmodDef P0 (r i)
  have b := hS (_, _) ⟨⟨r', mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg P0.le).2 fun i => (Real.norm_of_nonneg (abelianHeightsDef_526 i)).trans_le (r1 i)),
    rfl⟩, x, hx, rfl⟩
  have e' : ∑ i, (r i : ℂ) • v i = ∑ i, ((P * n i : ℝ) : ℂ) • v i + ∑ i, (r' i : ℂ) • v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, ← ofReal_add, ← e]
  rw [e', (shift cn h w d (hK.2 hx) (m _) (ok x (hK.2 hx) r') (fun i => P * n i) Finset.univ).2 fun i => ⟨_, rfl⟩,
    ← (ch.bij.2 x (hK.2 hx)).2.1]
  exact b

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
