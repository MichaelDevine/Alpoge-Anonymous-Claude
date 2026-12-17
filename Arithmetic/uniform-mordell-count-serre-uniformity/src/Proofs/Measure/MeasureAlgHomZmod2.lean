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

def aux_decl_476 (X : AuxNs112 a) (j : ℕ) (c : AuxNs66 M) (v : auxDef_270 p) : M.F :=
  (zmodFinsetDef_13 fun s => X.F (zmodDef_38 v s)).auxDef_6872 j (0 : K) c
structure AuxNs3805 (X : AuxNs112 a) (j : ℕ) (c : AuxNs66 M) (η : ℝ) : Prop where
  inv : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z = c.z ∧ a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z' = c.z'
  aux_sym_10934 : ∀ x, X.auxDef_9106 0 x → aux_sym_6440.AuxNs5301 c.z c.z' x
  aux_sym_3679 : dist (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  aux_sym_827 : dist (((AuxNs1460.aux_decl_111 K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_eq_lem_11005 {n n' m m' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (h' : aux_sym_6440.aux_sym_9799 m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    auxDef_3599 p h j θ ϱ = auxDef_3599 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem dist_lem_20 (hM : M.aux_sym_127 = 1) (X : AuxNs112 a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    AuxNs3805 X j (auxDef_3599 p X.aux_sym_2786 j θ ϱ) (dist (X.f 0) ((X.f 0).aux_decl_133 ϱ) + 2 / p ^ j) := by
  have Q : (AuxNs1460.aux_decl_111 K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => aux_lem_16353 X.aux_sym_2786 j θ ϱ, ?_, ?_⟩
  · have aux_sym_2786 := (aux_lem_8935 (a.hom (aux_sym_1669 p auxDef_5722 g)) (a.aux_sym_6360 _ Unit)).2 X.aux_sym_2786
    have h := aux_eq_lem_1752 (p := p) X.aux_sym_2786 j θ ϱ _ _ aux_sym_2786
    rw [aux_eq_lem_11005 (p := p) aux_sym_2786 X.aux_sym_2786 (aux_eq_lem_3160 X g) (aux_eq_lem_6838 X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (dist_nnreal_le_lem_12 X.aux_sym_2786 j θ ϱ hM hθ).1
  · rw [Q]; exact (dist_nnreal_le_lem_12 X.aux_sym_2786 j θ ϱ hM hθ).2

variable (X : AuxNs112 a) (j : ℕ) (c : AuxNs66 M)
theorem aux_eq_lem_943 : aux_decl_476 X j c (e p 0) = (zmodFinsetDef_13 fun s => X.F (zmodDef_275 s)).auxDef_6872 j (0 : K) c := by rw [aux_decl_476, aux_eq_lem_748]
theorem aux_eq_lem_3991 : aux_sym_2804 X.auxDef_10489 = aux_sym_10836 fun s => X.F (zmodDef_275 s) := rfl
theorem eq_of_zmod_lem_298 {r : ZMod p} (hr : r ≠ 0) (v : auxDef_270 p) : aux_decl_476 X j c (r • v) = aux_decl_476 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := zmod_eq_lem_208 hr
  simp only [aux_decl_476, eq_of_zmod_lem_369 X hr h₁ h₂]
  rw [← aux_sym_3539 (p := p), eq_of_zmod_lem_49 (fun s => X.F (zmodDef_38 v s)), h₂, mul_zero]
theorem aux_eq_lem_14507 : (aux_decl_476 X j c (e p 0)).aux_decl_3 = X.auxDef_10489.aux_decl_3 := by rw [aux_eq_lem_943, aux_eq_lem_1254, auxDef_10489]
theorem aux_eq_lem_14719 : aux_sym_2804 (aux_decl_476 X j c (e p 0)) = aux_sym_2804 X.auxDef_10489 := by rw [aux_eq_lem_943, aux_eq_lem_10187, aux_eq_lem_3991]
theorem aux_eq_zero_lem_1830 : (aux_decl_476 X j c (e p 0)).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_181, aux_eq_lem_14507, ← aux_sym_6440.aux_sym_181, auxDef_10489, sum_eq_lem_892]
  exact Finset.sum_eq_zero fun s _ => X.aux_eq_zero_lem_665 (ne_zero_of_zmod_lem_21 s)
theorem dist_of_nnreal_lem_3 (A : ℝ≥0) : dist (aux_decl_476 X j c (e p 0)) ((aux_decl_476 X j c (e p 0)).aux_decl_133 A) =
    dist X.auxDef_10489 (X.auxDef_10489.aux_decl_133 A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_eq_lem_14507]
theorem sum_le_lem_460 (θ : ℝ) (ϱ : ℕ) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {n n' : N.F} (hn : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ x, aux_sym_6440.AuxNs5301 n n' (aux_sym_3844.aux_decl_926 φ hφ x)) : ∑ s, aux_sym_6129 (aux_sym_3844.aux_decl_926 φ hφ (X.F (zmodDef_275 s))) n ≤
      aux_sym_6129 (aux_sym_3844.aux_decl_926 φ hφ (aux_decl_476 X j (auxDef_3599 p X.aux_sym_2786 j θ ϱ) (e p 0))) n := by
  have aux_sym_2786 := (aux_lem_8935 φ hφ).2 X.aux_sym_2786
  obtain ⟨hz, hz'⟩ := aux_eq_lem_1752 (p := p) X.aux_sym_2786 j θ ϱ φ hφ aux_sym_2786
  rw [aux_eq_lem_943, aux_lem_27447 _ _ _ _ φ hφ _ hz hz']
  exact sum_le_lem_281 _ _ _ (aux_lem_16353 aux_sym_2786 j θ ϱ (aux_lem_12258 aux_sym_2786 hn (hk _) (hk _)).1)

namespace AuxNs3805
variable {X j c} {η : ℝ} (h : AuxNs3805 X j c η)
include h
theorem aux_eq_lem_1082 (g : AuxNs6406 p) {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (aux_decl_476 X j c v) = aux_decl_476 X j c (g.1 v) := by
  rw [aux_decl_476, AuxStruct247.aux_sym_4638, aux_lem_27447 _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, aux_decl_476]
  congr 2
  funext s
  exact (X.fld_196 _ _ (aux_ne_zero_lem_1047 aux_sym_6589 s)).trans (congrArg X.F (aux_eq_lem_9605 g v s))
theorem aux_sym_233 {Z : M.F} (aux_sym_5944 : X.auxDef_9106 0 Z) : ∑ s, aux_sym_6129 (X.F (zmodDef_275 s)) Z ≤ aux_sym_6129 (aux_decl_476 X j c (e p 0)) Z := by
  rw [aux_eq_lem_943]; exact sum_le_lem_281 _ _ _ (h.aux_sym_10934 Z aux_sym_5944)
theorem aux_lem_18995 : aux_sym_6129 (aux_decl_476 X j c (e p 0)) X.V = (p + 1) * aux_sym_2804 (X.f 0) ^ 2 ∧ aux_sym_5591 X.V X.V' (aux_decl_476 X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := sum_eq_lem_351 j (0 : K) X.aux_lem_27520 (aux_lem_27135 X) (h.aux_sym_10934 _ (aux_lem_5773 X))
    (h.aux_sym_10934 _ (aux_lem_3663 X))
  rw [← aux_eq_lem_943] at eq par
  simp only [aux_eq_lem_4892, zmod_sum_eq_lem_13] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem aux_le_lem_2147 {y : M.F} (hy : aux_sym_6440.AuxNs5301 c.z c.z' y) : aux_sym_3781 (X.f 0) (X.h 0) y ≤ 2 * η * aux_sym_2804 y := by
  set δ := ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹
  have par : aux_sym_5591 (δ • c.z) (δ • c.z') y := aux_sym_5591.aux_lem_238 ((c.aux_sym_2786.aux_sym_6701 y).1 hy) δ
  have h₁ := (dist_le_lem_5 y _ _).trans (mul_le_mul_of_nonneg_left h.aux_sym_3679 (aux_sym_6881 y))
  have h₂ := (dist_le_lem_5 y _ _).trans (mul_le_mul_of_nonneg_left h.aux_sym_827 (aux_sym_6881 y))
  rw [aux_sym_5591] at par
  rw [aux_sym_3781]; linarith
theorem aux_lem_13889 : aux_sym_3781 (X.f 0) (X.h 0) (aux_decl_476 X j c (e p 0)) ≤ 2 * η * aux_sym_2804 X.auxDef_10489 := by
  rw [← aux_eq_lem_14719 X j c]; exact h.aux_le_lem_2147 (AuxNs4528.aux_lem_4314 _ _ _ _)
theorem aux_lem_14292 : aux_sym_6129 (aux_decl_476 X j c (e p 0)) (X.f 1) =
    aux_sym_6129 (aux_decl_476 X j c (e p 0)) (X.h 0) + (p + 1) * aux_sym_2804 (X.f 0) ^ 2 := by
  rw [aux_eq_lem_5774, aux_sym_5591.aux_lem_27896 X.aux_lem_27520 (aux_lem_23567 X) h.aux_lem_18995.2, h.aux_lem_18995.1]
theorem aux_lem_3819 :
    aux_sym_3781 (X.f 1) (X.h 1) (aux_decl_476 X j c (e p 0)) = aux_sym_3781 (X.f 0) (X.h 0) (aux_decl_476 X j c (e p 0)) := by
  have par := h.aux_lem_18995.2
  rw [aux_sym_3781, aux_sym_3781, h.aux_lem_14292, aux_eq_lem_8932,
    aux_sym_5591.aux_lem_27896 ((aux_sym_7494 _ _).trans X.aux_lem_27520) (aux_lem_29840 X).symm par.symm, ← h.aux_lem_18995.1]
  rw [aux_sym_5591] at par
  linarith
theorem aux_le_lem_6201 : aux_sym_3781 (X.f 2) (X.h 2) (aux_decl_476 X j c (e p 0)) ≤ 0 := by
  have h₁ := h.aux_sym_233 (aux_lem_15975 X 2)
  have h₂ := h.aux_sym_233 (aux_lem_4936 X 2)
  simp only [aux_eq_zero_lem_2054, aux_eq_zero_lem_561, Finset.sum_const_zero] at h₁ h₂
  rw [aux_sym_3781]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem aux_sym_189 : 0 ≤ η := dist_nonneg.trans h.aux_sym_3679
theorem aux_sym_4773 (i : ℕ) (hi : i ≤ 2) : aux_sym_3781 (X.f i) (X.h i) (aux_decl_476 X j c (e p 0)) ≤ 2 * η * aux_sym_2804 X.auxDef_10489 := by
  have := h.aux_sym_189
  have := aux_sym_6881 X.auxDef_10489
  interval_cases i
  · exact h.aux_lem_13889
  · exact h.aux_lem_3819.trans_le h.aux_lem_13889
  · exact h.aux_le_lem_6201.trans (by positivity)
theorem aux_le_lem_5825 : |aux_sym_6129 (aux_decl_476 X j c (e p 0)) (X.f 0) + aux_sym_6129 (aux_decl_476 X j c (e p 0)) (X.f 1) - (p + 1) * aux_sym_2804 (X.f 0) ^ 2| ≤
    2 * η * aux_sym_2804 X.auxDef_10489 := by
  have h₁ := h.aux_lem_13889
  have h₂ := X.aux_sym_2786.aux_le_lem_6218 (aux_decl_476 X j c (e p 0))
  rw [aux_sym_3781] at h₁
  rw [h.aux_lem_14292, abs_le]
  constructor <;> linarith
end AuxNs3805

theorem of_zmod_lem_30 (Y : AuxNs112 a) (s : OnePoint (ZMod p)) :
    AuxNs4528.aux_sym_281 (aux_sym_138 p s) (Y.F (zmodDef_275 s)) (zmodFinsetDef_13 fun s => X.F (zmodDef_275 s)) =
      AuxNs4528.aux_sym_281 (0 : K) (Y.f 0) (zmodFinsetDef_13 fun s => X.F (zmodDef_275 s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := aux_lem_16621 (a := a) s
  have aux_sym_5632 : (zmodFinsetDef_13 fun s => X.F (zmodDef_275 s)).hom (a.hom g) (a.aux_sym_6360 g Unit) =
      (zmodFinsetDef_13 fun s => X.F (zmodDef_275 s)).aux_sym_1354 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← aux_eq_lem_11995, ← alg_hom_zmod_eq_lem_5]
    exact congrArg zmodFinsetDef_13 (funext (hg X))
  have label : aux_sym_3844.aux_decl_926 (a.hom g) (a.aux_sym_6360 g Unit) (Y.f 0) = Y.F (zmodDef_275 s) := by
    rw [← h₀, ← hg Y, zmod_eq_lem_25, AuxStruct247.aux_sym_4638]
  rw [← AuxNs4528.aux_eq_lem_3652 _ (0 : K) (Y.f 0) (a.hom g) (a.aux_sym_6360 g Unit), aux_sym_5632, label, (AuxNs4528.aux_eq_lem_14563 _ 0 _ _ _).2.2,
    ← aux_sym_3539 (p := p), ← aux_lem_31831, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_eq_of_zmod_lem {Y : AuxNs112 a} (hY : X.auxDef_9106 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (zmodDef_275 s)) (Y.F (zmodDef_275 s)) = aux_sym_2804 (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_234 s
  have aux_sym_2786 : X.h 0 ⊞₂ X.f 0 = 0 := (aux_sym_7494 _ _).trans X.aux_sym_2786
  rw [← hg, ← X.fld_196 g _ (aux_ne_zero_lem_5 0), ← Y.fld_196 g _ (aux_ne_zero_lem_5 0), AuxStruct247.aux_sym_4638, AuxStruct247.aux_sym_4638, (aux_lem_22905 _ _).dist_eq,
    ← aux_sym_5591.dist_lem_19 aux_sym_2786 (aux_lem_29999 X 0).symm (aux_sym_5591.symm ((X.aux_sym_2786.aux_sym_6701 _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.aux_sym_2786, aux_sym_2804]
variable {X j c} in
theorem AuxNs3805.aux_sym_353 {η : ℝ} (h : AuxNs3805 X j c η) {Y : AuxNs112 a} (hY : X.auxDef_9106 0 (Y.f 0)) :
    Y.aux_sym_153 ≤ X.aux_sym_153 + 2 * (p + 1) * aux_sym_6129 (aux_decl_476 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * aux_sym_2804 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * aux_sym_2804 X.auxDef_10489 := by
  set ξ : aux_sym_3096 p M := zmodFinsetDef_13 fun s => X.F (zmodDef_275 s)
  set δ := ((AuxNs1460.aux_decl_111 K p).Q j)⁻¹
  have env := ((aux_lem_1408 fun s => X.F (zmodDef_275 s)).aux_decl_410 (aux_lem_1408 fun s => Y.F (zmodDef_275 s))).2
  simp only [sum_eq_lem_839, sum_eq_lem_750, eq_of_zmod_lem_214, of_zmod_lem_30, dist_eq_of_zmod_lem X hY, zmod_sum_eq_lem_13, aux_eq_lem_1857] at env
  have S := aux_sym_6881 X.auxDef_10489
  have h7 := ξ.aux_le_lem_9143 j (0 : K) c (Y.f 0)
  rw [aux_eq_lem_11636 c (h.aux_sym_10934 _ hY), ← aux_eq_lem_943, aux_sym_876] at h7
  have aux_sym_10973 := ξ.dist_le_lem_345 (0 : K) (δ • c.z) (X.f 0)
  rw [aux_eq_lem_1857, ← aux_eq_lem_3991] at aux_sym_10973
  have h_step_39376 := dist_le_lem_5 (aux_decl_476 X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := dist_lem_19 (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [aux_eq_lem_14719] at h_step_39376
  have con : AuxNs4528.aux_sym_281 (0 : K) (Y.f 0) ξ - AuxNs4528.aux_sym_281 (0 : K) (X.f 0) ξ ≤
      aux_sym_6129 (aux_decl_476 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * aux_sym_2804 X.auxDef_10489 := by
    nlinarith [mul_le_mul_of_nonneg_right h.aux_sym_3679 S, mul_le_mul_of_nonneg_left (box.trans h.aux_sym_827) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [aux_sym_153, aux_sym_153, aux_eq_lem_3991 Y, aux_eq_lem_3991 X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end AuxNs5423
end aux_sym_4249.aux_sym_1256
