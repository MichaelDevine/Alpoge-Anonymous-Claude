module

public import Proofs.Measure.MeasureAlgHomZmodEq3
public import Proofs.Measure.MeasureMatrixLinIndep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
namespace AuxNs5423
section AuxNs1889
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_le_lem_133 (d : aux_sym_3844.AuxStruct334 M N) (x y : M.F) :
    dist (d.aux_sym_4638 (x ⊞₂ y)) (d.aux_sym_4638 x ⊞₂ d.aux_sym_4638 y) ^ 2 ≤ 2 * (aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) - aux_sym_6129 x y) := by
  simp only [dist_lem, aux_sym_3844.AuxStruct334.aux_eq_lem_13179, aux_eq_lem_15214]
  linarith [aux_lem_27896 (d.aux_sym_4638 (x ⊞₂ y)) (d.aux_sym_4638 x) (d.aux_sym_4638 y), d.aux_le_lem_6218 (x ⊞₂ y) x, d.aux_le_lem_6218 (x ⊞₂ y) y,
    aux_lem_27896 x x y, aux_lem_27896 y x y, aux_sym_2604 x, aux_sym_2604 y, aux_sym_876 x (x ⊞₂ y), aux_sym_876 y (x ⊞₂ y),
    aux_sym_876 x y]
variable (c : AuxNs66 M) {x x' : M.F} (hx : aux_sym_6440.AuxNs5301 c.z c.z' x) (hx' : aux_sym_6440.AuxNs5301 c.z c.z' x')
  (y : M.F)
include hx
theorem aux_le_lem_8565 : aux_sym_6129 y x ≤ aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y) x := by
  simpa only [aux_eq_lem_11636 c hx] using c.aux_sym_10573.aux_le_lem_6218 y x
include hx'
theorem aux_le_lem_10622 : aux_sym_3781 x x' (c.aux_sym_10573.aux_sym_4638 y) ≤ aux_sym_3781 x x' y := by
  unfold aux_sym_3781; linarith [aux_le_lem_8565 c hx y, aux_le_lem_8565 c hx' y]
omit hx in
theorem aux_le_lem_818 (aux_sym_2786 : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y) x ≤ aux_sym_6129 y x + aux_sym_3781 x x' y := by
  unfold aux_sym_3781; linarith [aux_le_lem_8565 c hx' y, aux_le_lem_7342 aux_sym_2786 (c.aux_sym_10573.aux_sym_4638 y)]
end AuxNs1889
structure AuxNs95 (X : AuxNs112 a) (c : AuxNs66 M) : Prop where
  inv : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z = c.z ∧ a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z' = c.z'
  aux_sym_10934 : ∀ i ≤ 1, aux_sym_6440.AuxNs5301 c.z c.z' (X.f i) ∧ aux_sym_6440.AuxNs5301 c.z c.z' (X.h i)
namespace AuxNs95
variable {X : AuxNs112 a} {c : AuxNs66 M} (h : AuxNs95 X c) {η : ℝ} (Φ : AuxNs473 X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_3265 (g : AuxNs6406 p) (y : M.F) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (c.aux_sym_10573.aux_sym_4638 y) = c.aux_sym_10573.aux_sym_4638 (a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) y) :=
  aux_eq_lem_11834 c (a.hom _) (a.aux_sym_6360 _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_28374 (i : ℕ) (hi : i ≤ 2) :
    aux_sym_6440.AuxNs5301 c.z c.z' (X.f i) ∧ aux_sym_6440.AuxNs5301 c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.aux_sym_10934 0 (by norm_num)
  · exact h.aux_sym_10934 1 le_rfl
  have hz := h.inv (primeDef_163 p 0 1)
  rw [aux_eq_lem_8898, aux_sym_8517, aux_sym_8517] at hz
  have k := h.aux_sym_10934 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← aux_eq_lem_7911, ← aux_eq_lem_9467, ← hz.1, ← hz.2]
  exact ⟨(aux_lem_13510 _ _).2 k.1, (aux_lem_13510 _ _).2 k.2⟩
theorem aux_sym_4773 (i : ℕ) (hi : i ≤ 2) : aux_sym_3781 (X.f i) (X.h i) (c.aux_sym_10573.aux_sym_4638 Φ.H₀) ≤ η :=
  (aux_le_lem_10622 c (h.aux_lem_28374 i hi).1 (h.aux_lem_28374 i hi).2 Φ.H₀).trans (Φ.aux_sym_4773 i hi)
theorem aux_le_lem_5825 :
    |aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 Φ.H₀) (X.f 0) + aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 Φ.H₀) (X.f 1) - (p + 1) * aux_sym_2804 (X.f 0) ^ 2| ≤
      3 * η := by
  have aux_sym_5270 := h.aux_sym_10934 0 (by norm_num)
  have aux_sym_5336 := h.aux_sym_10934 1 le_rfl
  have aux_sym_9003 : aux_sym_6440.aux_sym_9799 (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← aux_eq_lem_7911, ← aux_eq_lem_9467]
    exact (aux_lem_8935 _ _).2 X.aux_sym_2786
  have := abs_le.1 Φ.fld_227; rw [abs_le]
  constructor <;> linarith [aux_le_lem_8565 c aux_sym_5270.1 Φ.H₀, aux_le_lem_8565 c aux_sym_5336.1 Φ.H₀,
    aux_le_lem_818 c aux_sym_5270.2 Φ.H₀ X.aux_sym_2786, aux_le_lem_818 c aux_sym_5336.2 Φ.H₀ aux_sym_9003, Φ.aux_sym_4773 0 (by norm_num),
    Φ.aux_sym_4773 1 (by norm_num), (abs_nonneg _).trans Φ.fld_227]
omit h in
theorem aux_le_lem_4313 (s) :
    aux_sym_3781 (X.f 0) (X.h 0) (Φ.H (zmodDef_275 s)) ≤ η ∧ aux_sym_2804 (Φ.H (zmodDef_275 s)) ≤ aux_sym_2804 X.auxDef_10489 + η := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_234 s
  rw [← hg, ← Φ.fld_2958 g _ (aux_ne_zero_lem_5 0)]
  have e : ∀ u w, aux_sym_6129 (a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) u) (a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) w) = aux_sym_6129 u w :=
    fun u w => aux_eq_lem_5471 _ _ u w
  have n : aux_sym_2804 (a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) Φ.H₀) = aux_sym_2804 Φ.H₀ := aux_eq_lem_7493 _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← aux_eq_lem_3160 X g, ← aux_eq_lem_6838 X g]
  simpa only [aux_sym_3781, e] using Φ.aux_sym_4773 0 (by norm_num)
theorem dist_le_of_nnreal_lem_65 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0)) (c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have aux_sym_5270 := h.aux_sym_10934 0 (by norm_num)
  have key := dist_le_lem_133 c.aux_sym_10573 (Φ.H (zmodDef_275 s)) (t • X.h 0)
  rw [aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300, aux_eq_lem_11636 c aux_sym_5270.2, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359] at key
  have up := aux_le_lem_818 c aux_sym_5270.1 (Φ.H (zmodDef_275 s)) ((aux_sym_7494 _ _).trans X.aux_sym_2786)
  have hd := (aux_le_lem_4313 Φ s).1
  unfold aux_sym_3781 at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (aux_le_lem_8565 c aux_sym_5270.2 (Φ.H (zmodDef_275 s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem aux_sym_3472 (hM : M.aux_sym_127 = 1) : (p ^ 2 + p + 1) * (X.aux_sym_153 - p * aux_sym_2804 (X.f 0) ^ 2) ≤
    aux_sym_10836 (fun s => c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0)))) := by
  have hP := Φ.aux_sym_3472
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have aux_sym_2596 : ∀ u v : M.F, aux_sym_2804 (u ⊞₂ v) ≤ aux_sym_2804 u + aux_sym_2804 v := fun u v => by
    simpa only [aux_sym_2804, aux_sym_4274] using dist_lem_19 u v 0 0
  have nb : ∀ s, aux_sym_2804 (Φ.H (zmodDef_275 s)) + aux_sym_2804 (t • X.h 0) ≤ aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0) :=
    fun s => by
    rw [aux_eq_lem_14871, (dist_eq_lem_16 X.aux_sym_2786).1]
    nlinarith [(aux_le_lem_4313 Φ s).2, aux_sym_6881 (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0
  set G := fun s => c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s)) ⊞₂ t • X.h 0
  have hA := (le_of_zmod_lem_66 hM c.aux_sym_10573 F).trans ((dist_sum_le_lem_17 _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => dist_le_of_nnreal_lem_65 h Φ ht s).trans
      (zmod_sum_eq_lem_13 _).le)))
  have hAC := (sum_le_lem_337 F).trans ((Finset.sum_le_sum fun s _ => (aux_sym_2596 _ _).trans (nb s)).trans
    (zmod_sum_eq_lem_13 _).le)
  have hBC := (sum_le_lem_337 G).trans ((Finset.sum_le_sum fun s _ => (aux_sym_2596 _ _).trans
    (by rw [aux_sym_3844.AuxStruct334.aux_eq_lem_13179]; exact nb s)).trans (zmod_sum_eq_lem_13 _).le)
  have h_step_37854 : 0 ≤ aux_sym_10836 F := aux_sym_6881 _
  have hB0 : 0 ≤ aux_sym_10836 G := aux_sym_6881 _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg h_step_37854 hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end AuxNs95
theorem aux_le_lem_7310 (c : AuxNs66 M) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {n n' : N.F}
    (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ x, aux_sym_6440.AuxNs5301 n n' (aux_sym_3844.aux_decl_926 φ hφ x)) (y : M.F) :
    aux_sym_6129 (aux_sym_3844.aux_decl_926 φ hφ y) n ≤ aux_sym_6129 (aux_sym_3844.aux_decl_926 φ hφ (c.aux_sym_10573.aux_sym_4638 y)) n := by
  obtain ⟨c', hz, hz'⟩ := aux_eq_lem_2606 c φ hφ
  rw [aux_eq_lem_11834 c φ hφ c' hz hz' y]
  exact aux_le_lem_8565 c' (aux_lem_12258 c'.aux_sym_2786 hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem aux_le_lem_4237 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end AuxNs5423
end aux_sym_4249.aux_sym_1256
