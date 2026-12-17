module

public import Proofs.Measure.MeasureAlgHomZmodEq
public import Proofs.Measure.MeasureLinearMapZmod2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
namespace AuxNs5423

section AuxNs1889
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_le_lem_133 (d : aux_sym_3844.AuxStruct334 M N) (x y : M.F) :
    dist (d.aux_sym_4638 (x ⊞₂ y)) (d.aux_sym_4638 x ⊞₂ d.aux_sym_4638 y) ^ 2 ≤ 2 * (aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) - aux_sym_6129 x y) := by
  have self (u v : M.F) : aux_sym_6129 (u ⊞₂ v) u = aux_sym_2804 u ^ 2 + aux_sym_6129 u v := by
    rw [aux_sym_6129, dist_comm, dist_eq_lem_127, aux_eq_lem_15214]; ring
  have h₁ := aux_le_lem_5466 d (x ⊞₂ y) x
  have h₂ := aux_le_lem_5466 d (x ⊞₂ y) y
  have h₃ := aux_lem_27896 (d.aux_sym_4638 (x ⊞₂ y)) (d.aux_sym_4638 x) (d.aux_sym_4638 y)
  rw [self] at h₁
  rw [aux_sym_7494 x, self, aux_sym_7494 y, aux_sym_876 y] at h₂
  rw [dist_lem, aux_eq_lem_15214, aux_eq_lem_5348, aux_eq_lem_5348, aux_eq_lem_5348, aux_eq_lem_15214]
  linarith
variable (c : AuxNs66 M) {x x' : M.F} (hx : aux_sym_6440.AuxNs5301 c.z c.z' x) (hx' : aux_sym_6440.AuxNs5301 c.z c.z' x') (y : M.F)
include hx
theorem aux_le_lem_8565 : aux_sym_6129 y x ≤ aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y) x := by
  simpa only [aux_eq_lem_11636 c hx] using aux_le_lem_5466 c.aux_sym_10573 y x
include hx'
theorem aux_le_lem_10622 : aux_sym_3781 x x' (c.aux_sym_10573.aux_sym_4638 y) ≤ aux_sym_3781 x x' y := by
  rw [aux_sym_3781, aux_sym_3781]; linarith [aux_le_lem_8565 c hx y, aux_le_lem_8565 c hx' y]
omit hx in
theorem aux_le_lem_818 (aux_sym_2786 : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 y) x ≤ aux_sym_6129 y x + aux_sym_3781 x x' y := by
  rw [aux_sym_3781]; linarith [aux_le_lem_8565 c hx' y, aux_sym_2786.aux_le_lem_6218 (c.aux_sym_10573.aux_sym_4638 y)]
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
  aux_eq_lem_11834 c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_28374 (i : ℕ) (hi : i ≤ 2) : aux_sym_6440.AuxNs5301 c.z c.z' (X.f i) ∧ aux_sym_6440.AuxNs5301 c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.aux_sym_10934 i (by omega)
  have swap : aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 1) = primeDef_163 p 1 2 := aux_eq_lem_8898 auxDef_5722 0 1
  obtain ⟨hz, hz'⟩ := h.inv (primeDef_163 p 0 1)
  have hf := aux_eq_lem_7911 X 1 2 1
  have hh := aux_eq_lem_9467 X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(aux_lem_13510 _ _).2 (h.aux_sym_10934 1 le_rfl).1, (aux_lem_13510 _ _).2 (h.aux_sym_10934 1 le_rfl).2⟩
theorem aux_sym_4773 (i : ℕ) (hi : i ≤ 2) : aux_sym_3781 (X.f i) (X.h i) (c.aux_sym_10573.aux_sym_4638 Φ.H₀) ≤ η :=
  (aux_le_lem_10622 c (h.aux_lem_28374 i hi).1 (h.aux_lem_28374 i hi).2 _).trans (Φ.aux_sym_4773 i hi)
theorem aux_le_lem_5825 : |aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 Φ.H₀) (X.f 0) + aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 Φ.H₀) (X.f 1) - (p + 1) * aux_sym_2804 (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.aux_sym_10934 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.aux_sym_10934 1 le_rfl
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (X.f 1) (X.h 1) := X.aux_sym_1109 (aux_lem_23404 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.fld_227
  rw [abs_le]
  constructor <;> linarith [aux_le_lem_8565 c f₀ Φ.H₀, aux_le_lem_8565 c f₁ Φ.H₀, aux_le_lem_818 c h₀ Φ.H₀ X.aux_sym_2786,
    aux_le_lem_818 c h₁ Φ.H₀ aux_sym_2786, Φ.aux_sym_4773 0 (by omega), Φ.aux_sym_4773 1 (by omega)]
omit h in
theorem aux_le_lem_4313 (s) : aux_sym_3781 (X.f 0) (X.h 0) (Φ.H (zmodDef_275 s)) ≤ η ∧ aux_sym_2804 (Φ.H (zmodDef_275 s)) ≤ aux_sym_2804 X.auxDef_10489 + η := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_234 s
  rw [← hg, ← Φ.fld_2958 g _ (aux_ne_zero_lem_5 0)]
  refine ⟨?_, by rw [AuxStruct247.aux_sym_4638, aux_eq_lem_7493]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← aux_eq_lem_3160 X g, ← aux_eq_lem_6838 X g]
  simpa only [aux_sym_3781, AuxStruct247.aux_sym_4638, aux_eq_lem_5471] using Φ.aux_sym_4773 0 (by omega)
theorem dist_le_of_nnreal_lem_65 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0)) (c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.aux_sym_10934 0 zero_le_one
  have box := dist_le_lem_133 c.aux_sym_10573 (Φ.H (zmodDef_275 s)) (t • X.h 0)
  have aux_sym_5571 := aux_le_lem_818 c f₀ (Φ.H (zmodDef_275 s)) ((aux_sym_7494 _ _).trans X.aux_sym_2786)
  have h_step_46804 := (aux_le_lem_4313 Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [eq_of_nnreal_lem_454, aux_eq_lem_11636 c h₀, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359] at box
  rw [aux_sym_3781] at aux_sym_5571 h_step_46804
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem aux_sym_3472 (hM : M.aux_sym_127 = 1) : (p ^ 2 + p + 1) * (X.aux_sym_153 - p * aux_sym_2804 (X.f 0) ^ 2) ≤
    aux_sym_10836 (fun s => c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.aux_sym_3472
  set T := aux_sym_10836 fun s => Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0
  set T' := aux_sym_10836 fun s => c.aux_sym_10573.aux_sym_4638 (Φ.H (zmodDef_275 s)) ⊞₂ t • X.h 0
  have aux_sym_3679 : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (le_of_zmod_lem_66 hM c.aux_sym_10573 _).trans ((dist_sum_le_lem_17 _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.dist_le_of_nnreal_lem_65 Φ ht s).trans_eq (zmod_sum_eq_lem_13 _)
  have label (s) : aux_sym_2804 (Φ.H (zmodDef_275 s) ⊞₂ t • X.h 0) ≤ aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0) := by
    have := dist_lem_19 (Φ.H (zmodDef_275 s)) (t • X.h 0) 0 0
    rw [aux_sym_4274, ← aux_sym_2804, ← aux_sym_2804, ← aux_sym_2804, aux_eq_lem_14871, X.aux_eq_lem_15784 (aux_lem_23404 0)] at this
    linarith [(aux_le_lem_4313 Φ s).2, mul_le_of_le_one_left (aux_sym_6881 (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0)) :=
    (sum_le_lem_337 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (zmod_sum_eq_lem_13 _))
  have hT : 0 ≤ T := aux_sym_6881 _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left aux_sym_3679 hT, sq_nonneg (T - T')]
end AuxNs95

theorem aux_le_lem_7310 (c : AuxNs66 M) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {n n' : N.F} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ x, aux_sym_6440.AuxNs5301 n n' (aux_sym_3844.aux_decl_926 φ hφ x)) (y : M.F) :
    aux_sym_6129 (aux_sym_3844.aux_decl_926 φ hφ y) n ≤ aux_sym_6129 (aux_sym_3844.aux_decl_926 φ hφ (c.aux_sym_10573.aux_sym_4638 y)) n := by
  obtain ⟨c', hz, hz'⟩ := aux_eq_lem_2606 c φ hφ
  rw [aux_eq_lem_11834 c φ hφ c' hz hz']
  exact aux_le_lem_8565 c' (aux_lem_12258 c'.aux_sym_2786 hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem aux_le_lem_4237 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end AuxNs5423
end aux_sym_4249.aux_sym_1256
