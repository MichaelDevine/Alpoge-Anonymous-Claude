import Proofs.Measure.MeasureZmodEventuallyLe2
import Proofs.Measure.MeasureZmodEventuallyEq2
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodEventuallyLe18
import Proofs.Measure.MeasureZmodFilterDefs2
import Proofs.Measure.MeasureEventuallyFilter16

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_20571 {s : Sc} {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_166
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
        ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) x (y : A.M.F) (L : aux_sym_1797 → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (aux_sym_9505 (𝒮 p).W)) → s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L →
        IsRat d y ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) D →
    aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e y x L → ς ≤ ε → e + s.aux_sym_1530 1 ≤ ε → aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 x z ε D := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_57 (A := A) (n := n) h₀ 1
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := C₀) (by omega)]
    with s aux_sym_3679 aux_sym_1480 𝒮 x y L z ς e ε D hx hz hL hy hl h_step_43546 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (aux_sym_3679 𝒮 ς e _ x _ L' hx (aux_sym_1480 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.aux_decl_367 g)).mono h_step_43546 he⟩
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_24 (C₁ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)]
        (h_step_16647 : 30 * C₁ + 79 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in
            aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : aux_sym_1797 → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.AuxNs4597 n C₀ ≤ z →
        AuxNs131 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 →
        (AuxNs6603 ς fun p => dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (u p)) ≤ e) →
    (∀ p E, aux_sym_7357 s E L → dist (aux_decl_921 L (u p)) ((𝒮 p).T.aux_sym_10526 j α E) ≤ s.aux_sym_1530 1) →
    ς + s.aux_sym_1530 1 ≤ ε → e + 4 * s.aux_sym_1530 1 ≤ ε → ε ≤ 1 / 2 →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', h_step_21568, h_step_23906⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ (C₁ + 1)
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_step_23906,
    aux_sym_5167.aux_sym_2357.eventually_eq_zero_lem_3 (n := n) hA h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_sym_166 (n := n) hA h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_lem_24,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 n 0 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s h_step_23906 h_step_23054 aux_sym_6778 aux_sym_1480 ⟨_, aux_sym_5656, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL aux_sym_8683 hD
        aux_sym_3679 hu h_step_43546 he hε
  clear h_step_16647 h_step_21568
  have aux_sym_1530 : s.aux_sym_1530 (C₁ + 1) ≤ s.aux_sym_1530 1 := anti (by omega)
  have hw₀ : 0 ≤ aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := by linarith [hw.fld_1878, hw.pos]
  obtain ⟨w', h_step_32952, -, h_step_23599⟩ := h_step_23906 𝒮 L w _ D u hL.aux_decl_367 aux_sym_8683 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + s.aux_sym_1530 1) (e + 2 * s.aux_sym_1530 1) w' (fun p => (𝒮 p).T.aux_sym_10526 j α) L :=
    (aux_sym_3679.aux_decl_400 h_step_23599).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_eq_lem_118] at h₃
      linarith [dist_triangle (A.auxDef_6224 p.1 w') ((𝒮 p).aux_decl_62 (aux_decl_921 L (u p)))
          ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j α E))]
  have unit : √(n * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) ≤ 1 := by
    have h₁ : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 1 ≤ 1 := by simpa [aux_sym_5167.aux_sym_2357.aux_sym_5656] using aux_sym_5656 (Nat.zero_le 1)
    have h₂ : n * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ n * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 2 := by gcongr; exact hw.aux_sym_5122
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := h_step_23054 𝒮 _ _ _ _ w' _ L
      (fun p E hE => ⟨((𝒮 p).T.aux_sym_8891 j hj α hα E hE).1,
    (aux_le_lem_896 _ hj hα hw₀ hE).trans unit,
        ((aux_lem_23104 _ hj hα).aux_sym_3123 E hE).aux_sym_181⟩) (aux_sym_1480 z L hz hL) (by linarith)
    (by linarith [pos 1]) h_step_32952 lift
  exact aux_sym_6778 𝒮 _ y L z _ _ ε _ (fun p => ⟨(aux_lem_23104 _ hj hα).eqv, aux_lem_10294 _ hj hα⟩) hz hL hy hlift h_step_43546
      (by linarith)
end aux_sym_4249.aux_sym_1256.AuxNs284
