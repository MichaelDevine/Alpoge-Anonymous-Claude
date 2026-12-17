module
public import Proofs.Measure.MeasureDistNnreal20
public import Proofs.Measure.MeasureIntegralZmod16
public import Proofs.Measure.MeasureSubgroupEventually2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

def subgroupZmodNnrealDef (G : Subgroup auxDef_4947) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : aux_sym_3096 p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t • ((g : auxDef_4947) • z)) w

def subgroupZmodNnrealDef_3 (I₀ : Finset aux_sym_247) (G : Subgroup auxDef_4947) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : aux_sym_3096 p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p s) (t • (u ⊞₂ θ • ((g : auxDef_4947) • finsetDef_215 W I₀))) w

variable {I₀ : Finset aux_sym_247} {G : Subgroup auxDef_4947} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : aux_sym_3096 p W.M}

theorem aux_lem_19694 : auxDef_7301 (subgroupZmodNnrealDef G s t w) := by
  intro x y τ hτ
  unfold subgroupZmodNnrealDef
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := AuxNs4528.aux_lem_17396 w (aux_sym_138 (K := aux_sym_7932 p) p s) (t • ((g : auxDef_4947) • x)) (t • ((g : auxDef_4947) • y)) τ hτ
  rw [AuxNs355.aux_eq_lem_12994 (g : auxDef_4947) x y hτ, aux_sym_10020.aux_eq_lem_12994 t _ _ hτ]
  exact hc

theorem aux_eq_lem_9728 {g : auxDef_4947} (hg : g ∈ G) (z : W.M.F) : subgroupZmodNnrealDef G s t w (g • z) = subgroupZmodNnrealDef G s t w z := by
  unfold subgroupZmodNnrealDef
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem dist_le_lem_244 (z z' : W.M.F) :
    subgroupZmodNnrealDef G s t w z - subgroupZmodNnrealDef G s t w z' ≤ t * aux_sym_2804 w * dist z z' := by
  unfold subgroupZmodNnrealDef
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * aux_sym_2804 w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := AuxNs4528.dist_le_lem_345 w (aux_sym_138 (K := aux_sym_7932 p) p s) (t • ((g : auxDef_4947) • z)) (t • ((g : auxDef_4947) • z'))
        rw [aux_sym_10020.dist_eq_of_nnreal_lem, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * aux_sym_2804 w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem aux_le_lem_753 (z : W.M.F) : subgroupZmodNnrealDef G s t w z ≤ subgroupZmodNnrealDef G s t w (Lift.subgroupDef_10 G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : auxDef_4947)⟩
  have hlip : LipschitzWith (t * (aux_sym_2804 w).toNNReal) (subgroupZmodNnrealDef G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := dist_le_lem_244 (G := G) (s := s) (t := t) (w := w) a b
    have h2 := dist_le_lem_244 (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (aux_sym_10020.aux_sym_6881 w)]
    exact ⟨h1, h2⟩
  have hK : AuxNs2133 {y : W.M.F | subgroupZmodNnrealDef G s t w z ≤ subgroupZmodNnrealDef G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show subgroupZmodNnrealDef G s t w z ≤ subgroupZmodNnrealDef G s t w z from le_rfl⟩⟩
    have hc := aux_lem_19694 (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show subgroupZmodNnrealDef G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := AuxNs355.aux_mem_lem_805 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show subgroupZmodNnrealDef G s t w z ≤ subgroupZmodNnrealDef G s t w ((g : auxDef_4947) • z)
      rw [aux_eq_lem_9728 g.2]
  rw [AuxNs355.finset_card_lem_3] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem dist_le_of_nnreal_lem_35 (θ : ℝ≥0) (u u' : W.M.F) :
    subgroupZmodNnrealDef_3 I₀ G s t w θ u - subgroupZmodNnrealDef_3 I₀ G s t w θ u' ≤ t * aux_sym_2804 w * dist u u' := by
  unfold subgroupZmodNnrealDef_3
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * aux_sym_2804 w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : auxDef_4947) • finsetDef_215 W I₀)
        have h := AuxNs4528.dist_le_lem_345 w (aux_sym_138 (K := aux_sym_7932 p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [aux_sym_10020.dist_eq_of_nnreal_lem] at h
        have h2 := aux_sym_10020.dist_lem_19 u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * aux_sym_2804 w := h
          _ ≤ (t : ℝ) * dist u u' * aux_sym_2804 w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (aux_sym_10020.aux_sym_6881 w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem eq_of_nnreal_lem_363 (hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀) {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I₀) u) (θ : ℝ≥0) :
    subgroupZmodNnrealDef_3 I₀ G s t w θ u = subgroupZmodNnrealDef G s t w (u ⊞₂ θ • finsetDef_215 W I₀) := by
  unfold subgroupZmodNnrealDef_3 subgroupZmodNnrealDef
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [eq_of_nnreal_lem_458 (hG g g.2) hu θ]

end aux_sym_9833
