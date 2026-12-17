module

public import Proofs.Measure.MeasureEventuallyFilterLe45
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs57
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X}
theorem dist_eq_lem_78 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    aux_sym_2804 (proj 𝒦 z) ^ 2 = aux_sym_2804 z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (dist_le_lem_121 h hc z).2.1
  rw [aux_sym_10020.aux_sym_6129] at e
  linarith
theorem aux_le_lem_3648 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) : aux_sym_2804 (proj 𝒦 z) ≤ aux_sym_2804 z :=
  by nlinarith [dist_eq_lem_78 h hc z, aux_sym_6881 z, aux_sym_6881 (proj 𝒦 z)]
omit [AuxNs355 X] in
theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  unfold aux_sym_10020.aux_sym_2804
  linarith [dist_triangle x y 0]
theorem aux_le_lem_3726 (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y :=
  by nlinarith [aux_eq_lem_15214 x y, (abs_le.1 (aux_le_lem_2748 x y)).2, aux_sym_6881 x, aux_sym_6881 y]
theorem aux_le_lem_6951 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (h_step_2350 : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * aux_sym_2804 g ^ 2 - κ * aux_sym_2804 g ≤ aux_sym_6129 u g) :
    ϱ ^ 2 * aux_sym_2804 g ^ 2 - 2 * κ * ϱ * aux_sym_2804 g ≤ aux_sym_2804 (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((dist_le_lem_121 h hc u).2.2.1 g hg).trans
    (abs_le.1 (aux_le_lem_2748 (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l h_step_2350, sq_nonneg (aux_sym_2804 (proj 𝒦 u) - ϱ * aux_sym_2804 g)]

end Cone

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type}
theorem aux_sym_1852 (W : AuxStruct53 K) : aux_sym_127 (W.M.Sub Unit) = 1 := W.mass
theorem dist_eq_lem_154 (x : W.M.F) : dist x.aux_sym_2728 x = |x.aux_sym_181| := by
  have e := aux_sym_6440.dist_eq_lem_100 (aux_sym_1852 W) x.aux_sym_2728 x
  rw [aux_sym_6440.aux_eq_lem_9342 (aux_sym_1852 W), dist_self, aux_sym_6440.aux_eq_zero_lem_991 (aux_sym_1852 W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem dist_le_lem_256 (Z : aux_sym_1797 → Γ) (x y : W.M.F) : dist (aux_decl_921 Z x) (aux_decl_921 Z y) ≤ dist x y := by
  simpa [aux_decl_921] using (aux_lem_19695 ((aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul x y
theorem aux_lem_12094 (Z : aux_sym_1797 → Γ) (x : W.M.F) : aux_sym_34 Z (aux_decl_921 Z x) :=
  (dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 x).1
theorem aux_eq_zero_lem_1052 (Z : aux_sym_1797 → Γ) {x : W.M.F} (hx : x.aux_sym_181 = 0) : (aux_decl_921 Z x).aux_sym_181 = 0 := by
  have hm := aux_sym_1852 W
  have fix : aux_sym_34 Z (aux_decl_921 Z x).aux_sym_2728 := fun g hg =>
    congrArg (fun y : W.M.F => y.aux_sym_366 (-(aux_decl_921 Z x).aux_sym_181)) (aux_lem_12094 Z x g hg)
  have e₁ := aux_sym_6440.dist_eq_lem_100 hm x (aux_decl_921 Z x)
  have e₂ := aux_sym_6440.dist_eq_lem_100 hm x (aux_decl_921 Z x).aux_sym_2728
  rw [aux_sym_6440.aux_eq_lem_9342 hm, aux_sym_6440.aux_eq_zero_lem_991 hm] at e₂
  have d : dist x (aux_decl_921 Z x).aux_sym_2728 ≤ dist x (aux_decl_921 Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (aux_decl_921 Z x).aux_sym_181]) dist_nonneg).2
  have e : (aux_decl_921 Z x).aux_sym_2728 = aux_decl_921 Z x := eq_of_dist_lem ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) fix d
  rw [← e]
  exact aux_sym_6440.aux_eq_zero_lem_991 hm _
theorem aux_le_lem_2125 {A : aux_sym_279} (u : A.M.F) : aux_sym_2804 (aux_sym_10645 u) ≤ |u.aux_sym_181| := by
  have hm := aux_sym_1852 A.toAuxStruct53
  obtain ⟨mem, self, -⟩ := dist_le_lem_121 (aux_lem_2902 (X := A.M.F)).1 aux_lem_2902.2 u
  change aux_sym_6129 u (aux_sym_10645 u) = aux_sym_2804 (aux_sym_10645 u) ^ 2 at self
  have c : (aux_sym_10645 u).aux_sym_2728 = 0 := A.aux_eq_zero_lem_467 _ fun g => mem g
  have n := aux_sym_6440.aux_eq_lem_10909 hm (aux_sym_10645 u)
  have i := aux_sym_6440.aux_eq_lem_6867 hm u (aux_sym_10645 u)
  rw [c, aux_sym_10020.aux_eq_zero_lem_2150] at n
  rw [c, aux_eq_zero_lem_235] at i
  have a := (pow_left_inj₀ (abs_nonneg (aux_sym_10645 u).aux_sym_181) (aux_sym_6881 (aux_sym_10645 u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.aux_sym_181 (aux_sym_10645 u).aux_sym_181, le_abs_self (u.aux_sym_181 * (aux_sym_10645 u).aux_sym_181), aux_sym_6881 (aux_sym_10645 u),
    abs_nonneg u.aux_sym_181]

end aux_sym_4249.aux_sym_1256.AuxNs57
