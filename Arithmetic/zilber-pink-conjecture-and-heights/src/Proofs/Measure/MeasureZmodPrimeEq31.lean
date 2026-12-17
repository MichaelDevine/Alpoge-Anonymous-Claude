module

public import Proofs.Measure.MeasureMatrixZmodDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem card_eq_lem_126 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem ne_of_zmod_lem_8 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem AuxStruct247.dist_eq_lem_86 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (x y : M.F) :
    dist (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = dist x y := (aux_lem_22905 _ _).dist_eq x y

namespace AuxNs112
variable {X Y : AuxNs112 a}
theorem nnreal_eq_lem_79 (X : AuxNs112 a) (g : AuxNs6406 p) (s) :
    a.aux_sym_4638 g (X.aux_sym_9018 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (zmodDef_275 s)) ⊞₂ X.H (aux_decl_593 g (auxDef_13650 s))) := by
  rw [aux_decl_593, ← X.fld_196 g _ (ne_zero_of_zmod_lem_21 s), ← X.fld_2958 g _ (of_zmod_lem_49 s)]
  simp only [aux_sym_9018, AuxStruct247.aux_sym_4638, aux_sym_10195, aux_sym_1736]

theorem eq_of_zmod_lem_75 (s s' : OnePoint (ZMod p)) :
    ∃ g : AuxNs6406 p, ∀ X : AuxNs112 a, a.aux_sym_4638 g (X.aux_sym_9018 s) = X.aux_sym_9018 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_of_zmod_lem_8 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := ne_of_zmod_lem_8 s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := AuxNs6406.matrix_zmod_ne_zero_lem h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, aux_sym_6589⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [nnreal_eq_lem_79, aux_sym_9018, aux_sym_6589, hf, X.aux_sym_3689 r _ hr, X.aux_sym_6056 r' _ hr', hs]⟩

theorem dist_eq_lem_80 (X Y : AuxNs112 a) (s s') :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) = dist (X.aux_sym_9018 s') (Y.aux_sym_9018 s') := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_75 (a := a) s s'
  rw [← hg X, ← hg Y, AuxStruct247.dist_eq_lem_86]

theorem aux_eq_lem_3986 (X : AuxNs112 a) (s) : aux_sym_2804 (X.aux_sym_9018 s) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 / 2 := by
  classical simpa [aux_sym_2604, aux_sym_1324] using (aux_sym_9629 X).aux_eq_lem_5563 s s

theorem aux_eq_lem_4830 (X : AuxNs112 a) (s s') : aux_sym_2804 (X.aux_sym_9018 s) = aux_sym_2804 (X.aux_sym_9018 s') := by
  rw [← pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero, aux_eq_lem_3986, aux_eq_lem_3986]

theorem AuxNs415.aux_eq_lem_4255 (h : AuxNs415 X Y) (s) : aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 s) = aux_sym_1324 X Y / 2 := by
  classical simpa using h.aux_eq_lem_5563 s s

theorem AuxNs415.aux_eq_zero_lem_183 (h : AuxNs415 X Y) (h0 : aux_sym_1324 X Y = 0) (s t) :
    aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 t) = 0 := by classical simp [h.aux_eq_lem_5563 s t, h0]

theorem aux_eq_lem_9153 (X : AuxNs112 a) : aux_sym_2804 X.V ^ 2 = 2 * aux_sym_2804 (X.f 0) ^ 2 := by
  rw [V, aux_eq_lem_15214, X.aux_sym_4337, X.aux_sym_2657 (aux_ne_zero_lem_5 1)]; ring

theorem aux_eq_zero_lem_525 (X : AuxNs112 a) (s) : aux_sym_6129 (X.aux_sym_9018 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := aux_eq_lem_15214 (X.aux_sym_9018 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.nnreal_eq_lem_35 s).1, X.aux_sym_2657 (ne_zero_of_zmod_lem_21 s), aux_eq_lem_3986, aux_eq_lem_14871, mul_pow, aux_eq_lem_9153] at h
  push_cast at h; linarith

theorem dist_le_lem_75 (X Y : AuxNs112 a) (s) :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← AuxStruct247.dist_eq_lem_86 a (primeDef_163 p 0 1) (X.f 0), X.fld_196 _ _ (aux_ne_zero_lem_5 0), Y.fld_196 _ _ (aux_ne_zero_lem_5 0)]
    simp [primeDef_163]
  have h := dist_lem_19 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_eq_lem_80 X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]; push_cast; linarith

theorem aux_eq_lem_1233 (ι : ℕ ↪ ℕ) :
    ∃ g : AuxNs6406 p, ∀ (X : AuxNs112 a) s, (X.aux_sym_81 ι).aux_sym_9018 s = a.aux_sym_4638 g (X.aux_sym_9018 s) := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![e p (ι 0), e p (ι 1)] ![finsuppDef_53 p (ι 0), finsuppDef_53 p (ι 1)]
    (fun i => by fin_cases i <;> exact aux_lem_23404 _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have aux_sym_6589 : g.1 (zmodDef_275 s) = aux_sym_2184 ι (zmodDef_275 s) := by
    cases s using OnePoint.rec <;> simp [zmodDef_275, hg]
  have hf : aux_decl_593 g (auxDef_13650 s) = aux_decl_995 ι (auxDef_13650 s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (aux_eq_lem_6930 ι 0).symm
    | coe c =>
      change c • aux_decl_593 g (finsuppDef_53 p 0) - aux_decl_593 g (finsuppDef_53 p 1) =
        c • aux_decl_995 ι (finsuppDef_53 p 0) - aux_decl_995 ι (finsuppDef_53 p 1)
      simp [hg]
  rw [nnreal_eq_lem_79, aux_sym_6589, hf]; rfl

end AuxNs112

end aux_sym_4249.aux_sym_1256
