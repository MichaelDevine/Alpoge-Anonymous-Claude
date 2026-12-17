module

public import Proofs.Measure.MeasureEventuallyFilterLe4
public import Proofs.Measure.MeasureFilterDistEqZero
public import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs57
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X}

theorem dist_eq_lem_78 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    aux_sym_2804 (proj 𝒦 z) ^ 2 = aux_sym_2804 z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_lem, (dist_le_lem_121 h hc z).2.1]
  ring

theorem aux_le_lem_3648 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) : aux_sym_2804 (proj 𝒦 z) ≤ aux_sym_2804 z :=
  (sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [dist_eq_lem_78 h hc]; exact sub_le_self _ (sq_nonneg _))

omit [AuxNs355 X] in
theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem aux_le_lem_3726 (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  simpa [aux_sym_2804] using dist_lem_19 x y 0 0

theorem aux_le_lem_6951 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (h_step_2350 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * aux_sym_2804 g ^ 2 - κ * aux_sym_2804 g ≤ aux_sym_6129 u g) : ϱ ^ 2 * aux_sym_2804 g ^ 2 - 2 * κ * ϱ * aux_sym_2804 g ≤ aux_sym_2804 (proj 𝒦 u) ^ 2 := by
  have up : aux_sym_6129 u g ≤ aux_sym_2804 (proj 𝒦 u) * aux_sym_2804 g :=
    ((dist_le_lem_121 h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (aux_le_lem_2748 _ _))
  rcases (aux_sym_6881 g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * aux_sym_2804 g - κ ≤ aux_sym_2804 (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * aux_sym_2804 g := by positivity
  rcases le_total (ϱ * aux_sym_2804 g) κ with hle | hle
  · nlinarith [sq_nonneg (aux_sym_2804 (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type}

theorem aux_sym_1852 (W : AuxStruct53 K) : aux_sym_127 (W.M.Sub Unit) = 1 := W.mass

theorem dist_eq_lem_154 (x : W.M.F) : dist x.aux_sym_2728 x = |x.aux_sym_181| := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.dist_eq_lem_42 (aux_sym_1852 W), abs_neg]

theorem dist_le_lem_256 (Z : aux_sym_1797 → Γ) (x y : W.M.F) : dist (aux_decl_921 Z x) (aux_decl_921 Z y) ≤ dist x y := by
  simpa [aux_decl_921] using (aux_lem_19695 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul x y

theorem aux_lem_12094 (Z : aux_sym_1797 → Γ) (x : W.M.F) : aux_sym_34 Z (aux_decl_921 Z x) := (dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 x).1

theorem aux_eq_zero_lem_1052 (Z : aux_sym_1797 → Γ) {x : W.M.F} (hx : x.aux_sym_181 = 0) : (aux_decl_921 Z x).aux_sym_181 = 0 := by
  have fix : aux_sym_34 Z (aux_decl_921 Z x).aux_sym_2728 := fun g hg => by
    rw [aux_sym_6440.aux_sym_2728, W.aux_eq_lem_22, W.aux_eq_lem_2644, ← W.aux_eq_lem_22, aux_lem_12094 Z x g hg]
  have aux_sym_3679 : dist x (aux_decl_921 Z x).aux_sym_2728 ≤ dist x (aux_decl_921 Z x) := by
    rw [dist_comm, dist_comm x]
    exact (dist_le_lem_184 (aux_sym_1852 W) _ hx).1
  have e : (aux_decl_921 Z x).aux_sym_2728 = aux_decl_921 Z x := eq_of_dist_lem ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) fix aux_sym_3679
  rw [← e, aux_sym_6440.aux_eq_zero_lem_991 (aux_sym_1852 W)]

theorem aux_le_lem_2125 {A : aux_sym_279} (u : A.M.F) : aux_sym_2804 (aux_sym_10645 u) ≤ |u.aux_sym_181| := by
  obtain ⟨inv, self, -⟩ := dist_le_lem_121 (X := A.M.F) aux_lem_2902.1 aux_lem_2902.2 u
  change aux_sym_6129 u (aux_sym_10645 u) = aux_sym_2804 (aux_sym_10645 u) ^ 2 at self
  have aux_sym_2728 : aux_sym_6129 u.aux_sym_2728 (aux_sym_10645 u) ≤ 0 := aux_lem_17726 (aux_sym_6440.aux_eq_zero_lem_991 (aux_sym_1852 _) u) _ inv
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_2540, self] at aux_sym_2728
  have mean : u.aux_sym_181 * (aux_sym_10645 u).aux_sym_181 ≤ |u.aux_sym_181| * aux_sym_2804 (aux_sym_10645 u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (aux_sym_6440.aux_le_lem_4862 (aux_sym_1852 _) _) (abs_nonneg _)
  rcases (aux_sym_6881 (aux_sym_10645 u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end aux_sym_4249.aux_sym_1256.AuxNs57
