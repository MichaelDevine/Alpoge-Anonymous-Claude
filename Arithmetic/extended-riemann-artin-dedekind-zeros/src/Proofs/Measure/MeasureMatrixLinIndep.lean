module

public import Proofs.Measure.MeasureZmodPrime103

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
theorem aux_eq_lem_8091 (v : auxDef_270 p) : zmodDef_38 v = aux_sym_5631 (e p 0) (aux_sym_2184 auxDef_5722 v) := by
  funext s; cases s <;> rfl
theorem aux_eq_lem_10915 : zmodDef_275 = aux_sym_5631 (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem aux_eq_lem_748 : zmodDef_38 (e p 0) = zmodDef_275 := by funext s; cases s <;> simp [zmodDef_38, zmodDef_275]
theorem zmod_eq_lem_25 : zmodDef_275 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [zmodDef_275]
theorem aux_eq_lem_8237 (g : AuxNs6406 p) (u w : auxDef_270 p) (s) :
    g.1 (aux_sym_5631 u w s) = aux_sym_5631 (g.1 u) (g.1 w) s := by
  cases s <;> simp [aux_sym_5631]
theorem aux_eq_zero_lem_414 (v : auxDef_270 p) : finsuppDef_53 p 0 (aux_sym_2184 auxDef_5722 v) = 0 := by
  simp only [finsuppDef_53, aux_sym_2184, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [auxDef_5722])
theorem aux_ne_zero_lem_1047 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (s) : zmodDef_38 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => aux_sym_6589 (aux_injective_lem_230 auxDef_5722 (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [zmodDef_38, aux_eq_zero_lem_414] using congrArg (finsuppDef_53 p 0) h
theorem aux_eq_lem_13774 {u : auxDef_270 p} {i : ℕ} (h : finsuppDef_53 p i u = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 1) ![u] ![finsuppDef_53 p i]
    (fun j => by fin_cases j; exact aux_lem_23404 i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem eq_of_zmod_lem_234 (s : OnePoint (ZMod p)) : ∃ g : AuxNs6406 p, g.1 (e p 0) = zmodDef_275 s := by
  cases s with
  | infty => exact aux_eq_lem_13774 (i := 1) (by simp [zmodDef_275])
  | coe t => exact aux_eq_lem_13774 (i := 0) (by simp [zmodDef_275])
theorem aux_eq_lem_4676 {u w : auxDef_270 p} {i k : ℕ} (h₁ : finsuppDef_53 p i u = 1) (h₂ : finsuppDef_53 p i w = 0)
    (h₃ : finsuppDef_53 p k u = 0) (h₄ : finsuppDef_53 p k w = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 2) ![u, w] ![finsuppDef_53 p i, finsuppDef_53 p k]
    (fun j => by fin_cases j <;> exact aux_lem_23404 _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem aux_lem_26100 : (0 : ℕ) ∉ Set.range auxDef_5722 := by
  rintro ⟨n, hn⟩; simp at hn
theorem aux_eq_lem_9605 (g : AuxNs6406 p) (v : auxDef_270 p) (s) :
    (aux_sym_1669 p auxDef_5722 g).1 (zmodDef_38 v s) = zmodDef_38 (g.1 v) s := by
  cases s <;> simp [zmodDef_38, aux_eq_lem_6271, aux_eq_lem_13919 auxDef_5722 g aux_lem_26100]
theorem ne_of_zmod_lem_12 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem zmod_eq_lem_208 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem zmod_ne_zero_lem_21 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem aux_lem_16621 (s : OnePoint (ZMod p)) : ∃ (g : AuxNs6406 p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : AuxNs112 a) c, a.aux_sym_4638 g (Y.F (zmodDef_275 c)) = Y.F (zmodDef_275 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_of_zmod_lem_12 ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := ne_of_zmod_lem_12 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := AuxNs6406.matrix_zmod_ne_zero_lem h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, aux_sym_8786⟩ := (hg c).1
  rw [Y.fld_196 g _ (ne_zero_of_zmod_lem_21 c), aux_sym_8786, Y.aux_sym_3689 r _ hr, hπ]
variable (X : AuxNs112 a)
theorem aux_eq_lem_3160 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (X.f 0) = X.f 0 := by
  rw [X.fld_196 _ _ (aux_ne_zero_lem_5 0), aux_eq_lem_13919 auxDef_5722 g aux_lem_26100]
theorem aux_eq_lem_6838 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (X.h 0) = X.h 0 :=
  (X.fld_2958 _ _ (aux_lem_23404 0)).trans (congrArg X.H (aux_eq_lem_12940 auxDef_5722 g aux_lem_26100))
theorem aux_eq_lem_7911 (i k n : ℕ) : a.aux_sym_4638 (primeDef_163 p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.fld_196 _ _ (aux_ne_zero_lem_5 n)).trans (congrArg X.F (aux_eq_lem_8944 _ _ n))
theorem aux_eq_lem_9467 (i k n : ℕ) : a.aux_sym_4638 (primeDef_163 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.fld_2958 _ _ (aux_lem_23404 n)).trans (congrArg X.H (aux_eq_lem_11173 _ _ n))
theorem eq_of_zmod_lem_369 {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : auxDef_270 p) (s) :
    X.F (zmodDef_38 (r • v) s) = X.F (zmodDef_38 v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [zmodDef_38, map_smul] using X.aux_sym_3689 r _ hr
  | coe t => rw [h₂ t]; simp only [zmodDef_38, map_smul, _root_.smul_smul, mul_comm t r]
private theorem zmod_lem_57 (s : ZMod p) :
    (primeDef_163 p 0 1).1 (auxDef_8764 (auxDef_13650 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • zmodDef_275 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : auxDef_13650 (s : OnePoint (ZMod p)) = zmodFinsuppDef_2 (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [aux_eq_lem_5412, eq_of_zmod_lem_305, eq_of_zmod_lem_305, aux_eq_lem_14017, aux_eq_lem_14017]
    simp only [auxDef_13650, neg_one_smul, sub_eq_add_neg]
  have aux_sym_8036 : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : auxDef_270 p => v 1) h
  rw [hw, aux_eq_lem_6922 aux_sym_8036]
  simp only [primeDef_163, map_add, map_smul, aux_eq_lem_8944, Equiv.swap_apply_left, Equiv.swap_apply_right,
    zmodDef_275]
  module
private theorem zmod_lem_91 (s : ZMod p) :
    aux_decl_593 (primeDef_163 p 0 1) (zmodFinsuppDef_2 (zmodDef_275 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • auxDef_13650 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have aux_sym_6589 : zmodFinsuppDef_2 (zmodDef_275 (s : OnePoint (ZMod p))) = finsuppDef_53 p 0 + s • finsuppDef_53 p 1 := by
    simp only [zmodDef_275, aux_eq_lem_5412, eq_of_zmod_lem_305, aux_eq_lem_14017]
  rw [aux_sym_6589]
  simp only [aux_decl_593, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := aux_eq_lem_11173 (p := p) (Equiv.swap 0 1) (eventually_filter_eq_lem_16 0 1) 0
  have h1 := aux_eq_lem_11173 (p := p) (Equiv.swap 0 1) (eventually_filter_eq_lem_16 0 1) 1
  simp only [aux_decl_593, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [primeDef_163, h0, h1, auxDef_13650]
  module
theorem eq_of_zmod_lem_38 {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.aux_sym_9018 s) = X.aux_sym_9018 (γ • s) := by
  have h_step_5932 : ∀ (x y : M.F) (t : ℝ≥0), a.aux_sym_4638 (primeDef_163 p 0 1) (t • (x ⊞₂ y)) =
      t • (a.aux_sym_4638 (primeDef_163 p 0 1) x ⊞₂ a.aux_sym_4638 (primeDef_163 p 0 1) y) := by
    intros; simp only [AuxStruct247.aux_sym_4638, aux_sym_10195, aux_sym_1736]
  have h_step_44158 : ∀ φ, AuxNs5229 p φ →
      a.aux_sym_4638 (primeDef_163 p 0 1) (X.H φ) = X.H (aux_decl_593 (primeDef_163 p 0 1) φ) := fun φ hφ => X.fld_2958 _ φ hφ
  simp only [AuxNs112.aux_sym_9018]
  rw [aux_eq_lem_14142 X, aux_eq_lem_12978 X (of_zmod_lem_49 s), h_step_5932, h_step_44158 _ (aux_lem_29642 (ne_zero_of_zmod_lem_21 s)),
    X.fld_196 _ _ (aux_ne_zero_lem_516 (of_zmod_lem_49 s)), aux_sym_7494]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, auxDef_13650, zmodDef_275, aux_eq_lem_10245, aux_eq_lem_14017, primeDef_163, aux_eq_lem_8944, aux_eq_lem_11173,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, zmod_lem_57, zmod_lem_91, X.aux_sym_3689 _ _ (by simp),
      X.aux_sym_6056 _ _ (by simp)]
theorem aux_lem_15975 (i : ℕ) : X.auxDef_9106 0 (X.f i) := by
  refine X.aux_sym_9629.of_zmod_lem_89 (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [aux_sym_928, Ne.symm hi])
theorem aux_lem_4936 (i : ℕ) : X.auxDef_9106 0 (X.h i) := by
  refine X.aux_sym_9629.of_zmod_lem_146 (aux_lem_23404 0) (by simp) (aux_lem_23404 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [aux_sym_928, hi])
theorem aux_lem_29999 (i : ℕ) : aux_sym_5591 (X.f 0) (X.h 0) (X.f i) := X.aux_sym_2786.aux_iff_lem_232.1 (aux_lem_15975 X i)
theorem aux_lem_3241 (i : ℕ) : aux_sym_5591 (X.f 0) (X.h 0) (X.h i) := X.aux_sym_2786.aux_iff_lem_232.1 (aux_lem_4936 X i)
theorem aux_lem_5773 : X.auxDef_9106 0 X.V := X.aux_sym_2786.aux_lem_29127 (aux_lem_15975 X 0) (aux_lem_15975 X 1)
theorem aux_lem_3663 : X.auxDef_9106 0 X.V' := X.aux_sym_2786.aux_lem_29127 (aux_lem_4936 X 0) (aux_lem_4936 X 1)
theorem aux_lem_27135 (s) : aux_sym_6440.AuxNs5301 X.V X.V' (X.F (zmodDef_275 s)) := (X.aux_sym_9629.aux_lem_11901 s).2.1
theorem aux_lem_29840 : aux_sym_5591 X.V X.V' (X.f 0) :=
  X.aux_lem_27520.aux_iff_lem_232.1 (by simpa only [zmod_eq_lem_25] using aux_lem_27135 X (0 : ZMod p))
theorem aux_lem_23567 : aux_sym_5591 X.V X.V' (X.h 0) :=
  X.aux_lem_27520.aux_iff_lem_232.1 (X.aux_sym_9629.aux_lem_11901 OnePoint.infty).2.2
theorem aux_eq_lem_5774 : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.aux_sym_2786.aux_eq_lem_8972 (aux_lem_15975 X 1)
  rw [aux_sym_7494 (X.f 1) (X.f 0), aux_sym_7494 (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem aux_eq_lem_8932 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.aux_sym_2786.symm.aux_eq_lem_8972 (aux_lem_4936 X 1).symm
  rw [aux_sym_7494 (X.h 1) (X.h 0), aux_sym_7494 (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem aux_eq_lem_9153 : aux_sym_2804 X.V ^ 2 = 2 * aux_sym_2804 (X.f 0) ^ 2 := by
  rw [AuxNs112.V, aux_eq_lem_15214, X.aux_sym_2657 (aux_ne_zero_lem_5 1), X.aux_sym_4337]
  ring
theorem aux_eq_zero_lem_1469 (s) : aux_sym_6129 X.V (X.aux_sym_9018 s) = 0 := by
  classical
  have h := congrArg (fun x => aux_sym_2804 x ^ 2) (X.nnreal_eq_lem_35 s).1
  have hl : aux_sym_6129 (X.aux_sym_9018 s) (X.aux_sym_9018 s) = aux_sym_1324 X X / 2 := by simpa using X.aux_sym_9629.aux_eq_lem_5563 s s
  simp only [aux_eq_lem_15214, aux_eq_lem_14871, X.aux_sym_2657 (ne_zero_of_zmod_lem_21 s), eq_of_nnreal_lem_359, mul_pow,
    aux_eq_lem_9153] at h
  rw [aux_sym_2604, aux_sym_1324, aux_sym_2604] at hl
  rw [aux_sym_876]
  push_cast at h
  linarith
theorem aux_eq_lem_4892 (s) : aux_sym_6129 (X.F (zmodDef_275 s)) X.V = aux_sym_2804 (X.f 0) ^ 2 := by
  have hV := X.aux_lem_27520.smul (1 / 2 : ℝ≥0)
  have hx := X.aux_lem_27520.of_nnreal_lem_149 (X.aux_sym_9629.aux_lem_11901 s).1 (1 / 2 : ℝ≥0)
  have hz := X.aux_lem_27520.of_nnreal_lem_149 X.aux_lem_27520.aux_sym_5519 (1 / 2 : ℝ≥0)
  rw [← (X.nnreal_eq_lem_35 s).1, aux_sym_876, hV.aux_lem_27896 hx hz, aux_eq_zero_lem_1469, eq_of_nnreal_lem_359, aux_sym_2604, aux_eq_lem_9153]
  push_cast
  ring
theorem aux_eq_zero_lem_2054 (s) : aux_sym_6129 (X.F (zmodDef_275 s)) (X.f 2) = 0 := by
  refine X.aux_sym_9629.eq_zero_of_lin_indep_zmod_lem_3 (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • zmodDef_275 s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : zmodDef_275 s 2 = 0 := by cases s <;> simp [zmodDef_275, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [ne_zero_of_zmod_lem_21 s] using h, rfl⟩
theorem aux_eq_zero_lem_561 (s) : aux_sym_6129 (X.F (zmodDef_275 s)) (X.h 2) = 0 := by
  rw [X.aux_sym_9629.aux_lem_32212 (aux_lem_23404 2) (ne_zero_of_zmod_lem_21 s)]
  have hs : finsuppDef_53 p 2 (zmodDef_275 s) = 0 := by cases s <;> simp [zmodDef_275, aux_sym_928]
  simp [hs]

end AuxNs5423
end aux_sym_4249.aux_sym_1256
