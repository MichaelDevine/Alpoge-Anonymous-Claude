module

public import Proofs.Measure.MeasureZmodPrime28

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
open AuxNs112
namespace AuxNs5423

def aux_sym_5631 (u w : auxDef_270 p) (s : OnePoint (ZMod p)) : auxDef_270 p := s.elim w fun t => u + t • w
theorem aux_eq_lem_8091 (v : auxDef_270 p) : zmodDef_38 v = aux_sym_5631 (e p 0) (aux_sym_2184 auxDef_5722 v) := funext fun s => by cases s <;> rfl
theorem aux_eq_lem_10915 : zmodDef_275 = aux_sym_5631 (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem aux_eq_lem_748 : zmodDef_38 (e p 0) = zmodDef_275 := by rw [aux_eq_lem_8091, aux_eq_lem_10915, aux_eq_lem_5739, aux_sym_8517]
theorem zmod_eq_lem_25 : zmodDef_275 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [zmodDef_275]
theorem aux_eq_lem_8237 (g : AuxNs6406 p) (u w : auxDef_270 p) (s) : g.1 (aux_sym_5631 u w s) = aux_sym_5631 (g.1 u) (g.1 w) s := by
  cases s <;> simp [aux_sym_5631]
theorem aux_eq_zero_lem_414 (v : auxDef_270 p) : finsuppDef_53 p 0 (aux_sym_2184 auxDef_5722 v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem aux_ne_zero_lem_1047 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (s) : zmodDef_38 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => aux_sym_6589 (aux_injective_lem_230 auxDef_5722 (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [zmodDef_38, aux_eq_zero_lem_414] using congrArg (finsuppDef_53 p 0) h
theorem aux_eq_lem_13774 {u : auxDef_270 p} {i : ℕ} (h : finsuppDef_53 p i u = 1) : ∃ g : AuxNs6406 p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![u] ![finsuppDef_53 p i] (by simp [aux_lem_23404]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem eq_of_zmod_lem_234 (s : OnePoint (ZMod p)) : ∃ g : AuxNs6406 p, g.1 (e p 0) = zmodDef_275 s := by
  cases s with
  | infty => exact aux_eq_lem_13774 (i := 1) (by simp [zmodDef_275])
  | coe s => exact aux_eq_lem_13774 (i := 0) (by simp [zmodDef_275])
theorem aux_eq_lem_4676 {u w : auxDef_270 p} {i k : ℕ} (h₁ : finsuppDef_53 p i u = 1) (h₂ : finsuppDef_53 p i w = 0) (h₃ : finsuppDef_53 p k u = 0)
    (h₄ : finsuppDef_53 p k w = 1) : ∃ g : AuxNs6406 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![u, w] ![finsuppDef_53 p i, finsuppDef_53 p k] (by simp [aux_lem_23404])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem aux_eq_lem_9605 (g : AuxNs6406 p) (v : auxDef_270 p) (s) : (aux_sym_1669 p auxDef_5722 g).1 (zmodDef_38 v s) = zmodDef_38 (g.1 v) s := by
  rw [aux_eq_lem_8091, aux_eq_lem_8091, aux_eq_lem_8237, aux_eq_lem_6271, aux_eq_lem_13919 auxDef_5722 g (by simp)]

theorem ne_of_zmod_lem_12 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem zmod_eq_lem_208 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem zmod_ne_zero_lem_21 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem aux_lem_16621 (s : OnePoint (ZMod p)) : ∃ (g : AuxNs6406 p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : AuxNs112 a) c, a.aux_sym_4638 g (Y.F (zmodDef_275 c)) = Y.F (zmodDef_275 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_of_zmod_lem_12 ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := ne_of_zmod_lem_12 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := AuxNs6406.matrix_zmod_ne_zero_lem h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.fld_196 g _ (ne_zero_of_zmod_lem_21 c), eq, Y.aux_sym_3689 r _ hr, hπ]

variable (X : AuxNs112 a)
theorem aux_eq_lem_3160 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (X.f 0) = X.f 0 := by
  rw [f, X.fld_196 _ _ (aux_ne_zero_lem_5 0), aux_eq_lem_13919 auxDef_5722 g (by simp)]
theorem aux_eq_lem_6838 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (X.h 0) = X.h 0 :=
  (X.fld_2958 _ _ (aux_lem_23404 0)).trans (congrArg X.H (aux_eq_lem_12940 auxDef_5722 g (by simp)))
theorem aux_eq_lem_7911 (i k n : ℕ) : a.aux_sym_4638 (primeDef_163 p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.fld_196 _ _ (aux_ne_zero_lem_5 n), primeDef_163, aux_eq_lem_8944]
theorem aux_eq_lem_9467 (i k n : ℕ) : a.aux_sym_4638 (primeDef_163 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.fld_2958 _ _ (aux_lem_23404 n)).trans (congrArg X.H (aux_eq_lem_11173 _ _ n))
theorem eq_of_zmod_lem_369 {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : auxDef_270 p) (s) :
    X.F (zmodDef_38 (r • v) s) = X.F (zmodDef_38 v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, zmodDef_38, _root_.map_smul, X.aux_sym_3689 r _ hr]
  | coe s => simp only [h₂, zmodDef_38, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem eq_of_zmod_lem_38 {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.aux_sym_9018 s) = X.aux_sym_9018 (γ • s) := by
  have form := aux_lem_29642 (ne_zero_of_zmod_lem_21 s)
  have vec := aux_ne_zero_lem_516 (of_zmod_lem_49 s)
  rw [aux_sym_9018, aux_sym_9018, aux_eq_lem_14142, aux_eq_lem_12978 X (of_zmod_lem_49 s), AuxStruct247.aux_sym_4638, aux_sym_10195, aux_sym_1736, aux_sym_7494]
  change _ • (a.aux_sym_4638 _ _ ⊞₂ a.aux_sym_4638 _ _) = _
  rw [X.fld_196 _ _ vec, X.fld_2958 _ _ form]
  have he (n) : (primeDef_163 p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := aux_eq_lem_8944 _ _ n
  have hs (n) : finsuppDef_53 p n ∘ₗ (primeDef_163 p 0 1).1.symm.toLinearMap = finsuppDef_53 p (Equiv.swap 0 1 n) := aux_eq_lem_11173 _ _ n
  cases s with
  | infty => simp [h₁, zmodDef_275, auxDef_13650, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 1) h
    have vec : auxDef_8764 (auxDef_13650 (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← aux_eq_lem_6922 ne, aux_eq_lem_5412, eq_of_zmod_lem_305, eq_of_zmod_lem_305, aux_eq_lem_14017, aux_eq_lem_14017, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.aux_sym_3689 (-1) (zmodDef_275 _) neg, ← X.aux_sym_6056 (-1) (auxDef_13650 _) neg]
    simp [zmodDef_275, auxDef_13650, he, hs, aux_eq_lem_5412, eq_of_zmod_lem_305, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem aux_lem_15975 (i : ℕ) : X.auxDef_9106 0 (X.f i) := by
  refine X.aux_sym_9629.of_zmod_lem_89 (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem aux_lem_4936 (i : ℕ) : X.auxDef_9106 0 (X.h i) := by
  refine X.aux_sym_9629.of_zmod_lem_146 (aux_lem_23404 0) (by simp) (aux_lem_23404 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem aux_lem_29999 (i : ℕ) : aux_sym_5591 (X.f 0) (X.h 0) (X.f i) := (X.aux_sym_2786.aux_sym_6701 _).1 (aux_lem_15975 X i)
theorem aux_lem_3241 (i : ℕ) : aux_sym_5591 (X.f 0) (X.h 0) (X.h i) := (X.aux_sym_2786.aux_sym_6701 _).1 (aux_lem_4936 X i)
theorem aux_lem_5773 : X.auxDef_9106 0 X.V := (X.aux_sym_2786.aux_sym_6701 _).2 (aux_sym_5591.box X.aux_sym_2786 (aux_lem_29999 X 0) (aux_lem_29999 X 1))
theorem aux_lem_3663 : X.auxDef_9106 0 X.V' := (X.aux_sym_2786.aux_sym_6701 _).2 (aux_sym_5591.box X.aux_sym_2786 (aux_lem_3241 X 0) (aux_lem_3241 X 1))
theorem aux_lem_27135 (s) : aux_sym_6440.AuxNs5301 X.V X.V' (X.F (zmodDef_275 s)) := (X.aux_sym_9629.aux_lem_11901 s).2.1
theorem aux_lem_29840 : aux_sym_5591 X.V X.V' (X.f 0) := by
  have := aux_lem_27135 X (0 : ZMod p)
  rw [zmod_eq_lem_25] at this
  exact (X.aux_lem_27520.aux_sym_6701 _).1 this
theorem aux_lem_23567 : aux_sym_5591 X.V X.V' (X.h 0) := (X.aux_lem_27520.aux_sym_6701 _).1 (X.aux_sym_9629.aux_lem_11901 OnePoint.infty).2.2
theorem aux_eq_lem_5774 : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [aux_sym_7494, V, aux_sym_7494 (X.f 0), aux_sym_5591.aux_lem_114 X.aux_sym_2786 (aux_lem_29999 X 1)]
theorem aux_eq_lem_8932 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [aux_sym_7494, V', aux_sym_7494 (X.h 0), aux_sym_5591.aux_lem_114 ((aux_sym_7494 _ _).trans X.aux_sym_2786) (aux_lem_3241 X 1).symm]
theorem aux_eq_zero_lem_1469 (s) : aux_sym_6129 X.V (X.aux_sym_9018 s) = 0 := by
  have par (s) : aux_sym_5591 X.V X.V' (X.aux_sym_9018 s) := (X.aux_lem_27520.aux_sym_6701 _).1 (X.aux_sym_9629.aux_lem_11901 s).1
  have pair {s t} (h : s ≠ t) : aux_sym_6129 X.V (X.aux_sym_9018 s) + aux_sym_6129 X.V (X.aux_sym_9018 t) = 0 := by
    rw [← aux_sym_5591.aux_eq_lem_12972 X.aux_lem_27520 (par s) (par t), show X.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t = 0 from X.aux_lem_15396 h, aux_eq_zero_lem_235]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_of_zmod_lem_12 s
  linarith [pair h₁, pair h₂, pair h₃]
theorem aux_eq_lem_4892 (s) : aux_sym_6129 (X.F (zmodDef_275 s)) X.V = aux_sym_2804 (X.f 0) ^ 2 := by
  have par : aux_sym_5591 X.V X.V' (X.aux_sym_9018 s) := (X.aux_lem_27520.aux_sym_6701 _).1 (X.aux_sym_9629.aux_lem_11901 s).1
  have h_step_5326 : aux_sym_2804 X.V ^ 2 = 2 * aux_sym_2804 (X.f 0) ^ 2 := by
    rw [V, aux_eq_lem_15214, X.aux_sym_4337, X.aux_sym_2657 (aux_ne_zero_lem_5 1)]; ring
  rw [← (X.nnreal_eq_lem_35 s).1, aux_sym_876, aux_sym_5591.aux_eq_lem_12972 X.aux_lem_27520 par ((aux_lem_7677 X.aux_lem_27520).smul _), aux_eq_zero_lem_1469,
    eq_of_nnreal_lem_359, aux_sym_2604, h_step_5326]
  push_cast; ring
theorem aux_eq_zero_lem_2054 (s) : aux_sym_6129 (X.F (zmodDef_275 s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : AuxNs6406 p, g.1 (e p 0) = zmodDef_275 s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact aux_eq_lem_4676 (i := 1) (k := 2) (by simp [zmodDef_275]) (by simp) (by simp [zmodDef_275]) (by simp)
    | coe s => exact aux_eq_lem_4676 (i := 0) (k := 2) (by simp [zmodDef_275]) (by simp) (by simp [zmodDef_275]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.fld_196 _ _ (aux_ne_zero_lem_5 0), ← X.fld_196 _ _ (aux_ne_zero_lem_5 1), AuxStruct247.aux_sym_4638, AuxStruct247.aux_sym_4638, aux_eq_lem_5471, X.aux_sym_4337]
theorem aux_eq_zero_lem_561 (s) : aux_sym_6129 (X.F (zmodDef_275 s)) (X.h 2) = 0 := by
  classical
  rw [h, X.aux_sym_9629.aux_lem_32212 (aux_lem_23404 2) (ne_zero_of_zmod_lem_21 s), ite_eq_left (by cases s <;> simp [zmodDef_275])]

end AuxNs5423
end aux_sym_4249.aux_sym_1256
