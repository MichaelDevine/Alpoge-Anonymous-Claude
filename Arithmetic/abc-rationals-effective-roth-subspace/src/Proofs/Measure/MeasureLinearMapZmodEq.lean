module

public import Proofs.Measure.MeasureMatrixLinearMapDefs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem card_eq_lem_126 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem ne_of_zmod_lem_8 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, card_eq_lem_126]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem AuxStruct247.dist_eq_lem_86 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (x y : M.F) :
    dist (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = dist x y := (aux_lem_22905 _ _).dist_eq x y

namespace AuxNs112
variable {X Y : AuxNs112 a}
theorem nnreal_eq_lem_79 (X : AuxNs112 a) (g : AuxNs6406 p) (s) :
    a.aux_sym_4638 g (X.aux_sym_9018 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (zmodDef_275 s)) ⊞₂ X.H (aux_decl_593 g (auxDef_13650 s))) := by
  rw [← X.fld_196 g _ (ne_zero_of_zmod_lem_21 s), ← X.fld_2958 g _ (of_zmod_lem_49 s), aux_sym_9018, AuxStruct247.aux_sym_4638, aux_sym_10195, aux_sym_1736]
  rfl
theorem eq_of_zmod_lem_75 (s s' : OnePoint (ZMod p)) :
    ∃ g : AuxNs6406 p, ∀ X : AuxNs112 a, a.aux_sym_4638 g (X.aux_sym_9018 s) = X.aux_sym_9018 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := ne_of_zmod_lem_8 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := ne_of_zmod_lem_8 s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := AuxNs6406.matrix_zmod_ne_zero_lem h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [nnreal_eq_lem_79, e, e', X.aux_sym_3689 r _ hr, X.aux_sym_6056 r' _ hr', hs, aux_sym_9018]⟩
theorem dist_eq_lem_80 (X Y : AuxNs112 a) (s s') : dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) = dist (X.aux_sym_9018 s') (Y.aux_sym_9018 s') := by
  obtain ⟨g, h⟩ := eq_of_zmod_lem_75 (a := a) s s'
  rw [← h, ← h, AuxStruct247.dist_eq_lem_86]
theorem aux_eq_lem_3986 (X : AuxNs112 a) (s) : aux_sym_2804 (X.aux_sym_9018 s) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 / 2 := by
  classical
  rw [← aux_sym_2604, X.aux_sym_9629.aux_eq_lem_5563, ite_eq_left rfl, aux_sym_1324, aux_sym_2604]
theorem aux_eq_lem_4830 (X : AuxNs112 a) (s s') : aux_sym_2804 (X.aux_sym_9018 s) = aux_sym_2804 (X.aux_sym_9018 s') :=
  (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [aux_eq_lem_3986, aux_eq_lem_3986])
theorem AuxNs415.aux_eq_lem_4255 (h : AuxNs415 X Y) (s) : aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 s) = aux_sym_1324 X Y / 2 := by
  classical
  rw [h.aux_eq_lem_5563, ite_eq_left rfl]
theorem AuxNs415.aux_eq_zero_lem_183 (h : AuxNs415 X Y) (h0 : aux_sym_1324 X Y = 0) (s t) : aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 t) = 0 := by
  classical
  rw [h.aux_eq_lem_5563, h0]
  simp
theorem aux_eq_lem_9153 (X : AuxNs112 a) : aux_sym_2804 X.V ^ 2 = 2 * aux_sym_2804 (X.f 0) ^ 2 := by
  rw [V, aux_eq_lem_15214, X.aux_sym_4337, X.aux_sym_2657 (aux_ne_zero_lem_5 1)]
  ring
theorem aux_eq_zero_lem_525 (X : AuxNs112 a) (s) : aux_sym_6129 (X.aux_sym_9018 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := aux_eq_lem_15214 (X.aux_sym_9018 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.nnreal_eq_lem_35 s).1, X.aux_sym_2657 (ne_zero_of_zmod_lem_21 s), aux_eq_lem_3986, aux_eq_lem_14871, mul_pow, aux_eq_lem_9153] at h
  push_cast at h
  linarith
theorem dist_le_lem_75 (X Y : AuxNs112 a) (s) :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (primeDef_163 p 0 1).1 (e p 0) = e p 1 := by simp [primeDef_163]
    rw [f, f, ← e, ← X.fld_196 _ _ (aux_ne_zero_lem_5 0), ← Y.fld_196 _ _ (aux_ne_zero_lem_5 0), AuxStruct247.dist_eq_lem_86]
  have h₂ := dist_lem_19 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_eq_lem_80 X Y s OnePoint.infty, aux_sym_9018, aux_sym_9018, aux_sym_10020.dist_eq_of_nnreal_lem]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem aux_eq_lem_1233 (ι : ℕ ↪ ℕ) : ∃ g : AuxNs6406 p, ∀ (X : AuxNs112 a) s, (X.aux_sym_81 ι).aux_sym_9018 s = a.aux_sym_4638 g (X.aux_sym_9018 s) := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (p := p) (n := 2) (fun i => e p (ι i)) (fun i => finsuppDef_53 p (ι i))
    (fun i => aux_lem_23404 _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have aux_sym_6589 : ∀ s, g.1 (zmodDef_275 s) = aux_sym_2184 ι (zmodDef_275 s) := by
    rintro (_ | s)
    · exact h₁.1.trans (aux_eq_lem_5739 ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = aux_sym_2184 ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, aux_eq_lem_5739, aux_eq_lem_5739]
  have hφ : ∀ s, aux_decl_593 g (auxDef_13650 s) = aux_decl_995 ι (auxDef_13650 s) := by
    rintro (_ | s)
    · exact h₀.2.trans (aux_eq_lem_6930 ι 0).symm
    · change aux_decl_593 g (s • finsuppDef_53 p 0 - finsuppDef_53 p 1) = aux_decl_995 ι (s • finsuppDef_53 p 0 - finsuppDef_53 p 1)
      rw [← aux_eq_lem_6930] at h₀ h₁
      rw [aux_decl_593, aux_decl_995, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [nnreal_eq_lem_79, aux_sym_6589, hφ]; rfl⟩
end AuxNs112

end aux_sym_4249.aux_sym_1256
