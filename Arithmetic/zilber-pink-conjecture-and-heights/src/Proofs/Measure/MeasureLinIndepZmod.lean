module

public import Proofs.Measure.MeasureMatrixZmodDefs2
public import Proofs.General.NnrealEq10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5822
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : AuxStruct247 Γ M) (g : Γ)
theorem aux_lem_5777 : Isometry (a.aux_sym_4638 g) := aux_lem_22905 _ _
theorem aux_eq_lem_15209 (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y
theorem aux_eq_lem_12625 (x : M.F) : aux_sym_2804 (a.aux_sym_4638 g x) = aux_sym_2804 x := aux_eq_lem_7493 _ _ x
theorem aux_lem_7942 (x y : M.F) : a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y := aux_sym_1736 _ _ x y
theorem aux_eq_lem_12521 (t : ℝ≥0) (x : M.F) : a.aux_sym_4638 g (t • x) = t • a.aux_sym_4638 g x := aux_sym_10195 _ _ t x
theorem aux_eq_lem_5099 (x : M.F) : (a.aux_sym_4638 g x).aux_sym_181 = x.aux_sym_181 := aux_eq_lem_761 _ _ x
theorem aux_lem_16188 {x y z : M.F} (h : aux_sym_6440.AuxNs5301 x y z) :
    aux_sym_6440.AuxNs5301 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) (a.aux_sym_4638 g z) := (aux_lem_13510 _ _).2 h

end Action

theorem aux_eq_lem_10717 {v : auxDef_270 p} {ψ : AuxNs781 p} (hψ : AuxNs5229 p ψ) (h : ψ v = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = v ∧ aux_decl_593 g (finsuppDef_53 p 0) = ψ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
theorem aux_sym_3218 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : ∃ ψ : AuxNs781 p, AuxNs5229 p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := aux_lem_29244 ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem aux_lem_16621 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : ∃ g : AuxNs6406 p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := aux_sym_3218 aux_sym_6589
  exact (aux_eq_lem_10717 hψ h).imp fun _ => And.left
theorem aux_lem_5438 {u v : auxDef_270 p} {φ ψ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hψ : AuxNs5229 p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ aux_decl_593 g (finsuppDef_53 p 1) = ψ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
theorem aux_eq_lem_7090 {j v : auxDef_270 p} {ψ : AuxNs781 p} (hj : j ≠ 0) (hψ : AuxNs5229 p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ aux_decl_593 g (finsuppDef_53 p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := aux_lem_29244 ![j, v] hind
  exact aux_lem_5438 (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
theorem eq_of_zmod_lem_292 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = zmodDef_275 s ∧ g.1 (e p 1) = zmodDef_275 t := by
  have z : ∀ r, auxDef_13650 r (zmodDef_275 (p := p) r) = 0 := fun r => iff_of_zmod_lem_13.2 rfl
  have hs : auxDef_13650 t (zmodDef_275 (p := p) s) ≠ 0 := fun h' => h (iff_of_zmod_lem_13.1 h').symm
  have ht : auxDef_13650 s (zmodDef_275 (p := p) t) ≠ 0 := fun h' => h (iff_of_zmod_lem_13.1 h')
  exact (aux_lem_5438 (u := zmodDef_275 s) (v := zmodDef_275 t)
    ((of_zmod_lem_49 t).smul (inv_ne_zero hs)) ((of_zmod_lem_49 s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h => ⟨h.1, h.2.1⟩
theorem aux_ne_zero_lem_704 (ι : ℕ ↪ ℕ) {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : aux_sym_2184 ι v ≠ 0 :=
  (map_ne_zero_iff _ (aux_injective_lem_230 ι)).2 aux_sym_6589
theorem aux_ne_zero_lem_1059 {v : auxDef_270 p} {ψ : AuxNs781 p} (h : ψ v ≠ 0) : v ≠ 0 :=
  ne_of_apply_ne ψ (by rwa [map_zero])
theorem aux_lem_27049 : 0 ∉ Set.range auxDef_5722 := fun ⟨n, hn⟩ => by simp at hn
@[simp] theorem aux_eq_lem_15887 (i j n : ℕ) : (primeDef_163 p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  aux_eq_lem_8944 _ _ n
@[simp] theorem aux_eq_lem_14229 (i j n : ℕ) :
    aux_decl_593 (primeDef_163 p i j) (finsuppDef_53 p n) = finsuppDef_53 p (Equiv.swap i j n) := aux_eq_lem_11173 _ _ n

variable {a : AuxStruct247 (AuxNs6406 p) M} (G : AuxNs112 a)
theorem aux_eq_lem_10344 (g : AuxNs6406 p) {v} (aux_sym_6589 : v ≠ 0) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (G.F (aux_sym_2184 auxDef_5722 v)) = G.F (aux_sym_2184 auxDef_5722 (g.1 v)) := by
  rw [G.fld_196 _ _ (aux_ne_zero_lem_704 auxDef_5722 aux_sym_6589), aux_eq_lem_6271]
theorem aux_eq_lem_13883 (g : AuxNs6406 p) {ψ} (hψ : AuxNs5229 p ψ) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (G.H (aux_decl_995 auxDef_5722 ψ)) = G.H (aux_decl_995 auxDef_5722 (aux_decl_593 g ψ)) :=
  (G.fld_2958 _ _ (hψ.aux_decl_995 auxDef_5722)).trans (congrArg G.H (aux_eq_lem_2234 auxDef_5722 g ψ))
theorem aux_eq_lem_9636 (g : AuxNs6406 p) (i : ℕ) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (G.f (i + 1)) = G.F (aux_sym_2184 auxDef_5722 (g.1 (e p i))) := by
  simpa only [aux_eq_lem_5739, aux_sym_8517] using aux_eq_lem_10344 G g (aux_ne_zero_lem_5 (p := p) i)
theorem aux_eq_lem_14794 (g : AuxNs6406 p) (i : ℕ) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (G.h (i + 1)) = G.H (aux_decl_995 auxDef_5722 (aux_decl_593 g (finsuppDef_53 p i))) := by
  simpa only [aux_eq_lem_6930, aux_sym_8517] using aux_eq_lem_13883 G g (aux_lem_23404 (p := p) i)
theorem aux_eq_lem_12567 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (G.f 0) = G.f 0 :=
  (G.fld_196 _ _ (aux_ne_zero_lem_5 0)).trans (congrArg G.F (aux_eq_lem_13919 auxDef_5722 g aux_lem_27049))
theorem aux_eq_lem_15031 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (G.h 0) = G.h 0 :=
  (G.fld_2958 _ _ (aux_lem_23404 0)).trans (congrArg G.H (aux_eq_lem_12940 auxDef_5722 g aux_lem_27049))
theorem aux_lem_22008 (i : ℕ) : aux_sym_6440.aux_sym_9799 (G.f i) (G.h i) := G.aux_sym_1109 (aux_lem_23404 i) (by simp)
theorem aux_lem_26788 {v : auxDef_270 p} {ψ : AuxNs781 p} (hψ : AuxNs5229 p ψ) (h : ψ v ≠ 0) :
    aux_sym_6440.aux_sym_9799 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) := G.aux_sym_1109 (hψ.aux_decl_995 auxDef_5722) (by rwa [aux_eq_lem_7573])
theorem aux_eq_lem_7442 {v : auxDef_270 p} {ψ : AuxNs781 p} (h : ψ v ≠ 0) :
    G.F (aux_sym_2184 auxDef_5722 ((ψ v)⁻¹ • v)) = G.F (aux_sym_2184 auxDef_5722 v) := by
  rw [map_smul, G.aux_sym_3689 _ _ (inv_ne_zero h)]
theorem aux_lem_5106 {i j : ℕ} (h : i ≠ j) : G.auxDef_9106 i (G.f j) :=
  G.aux_sym_9629.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j) (.inl (by simp [h]))
theorem _root_.aux_sym_4249.aux_sym_1256.AuxNs112.AuxNs415.aux_lem_11224 {X : AuxNs112 a} (hc : X.AuxNs415 G)
    {i j : ℕ} (h : j ≠ i) : G.auxDef_9106 i (X.h j) :=
  hc.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 j) (.inl (by simp [h]))
theorem aux_eq_zero_lem_1464 (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.auxDef_9106 (ι i) ξ)
    (ht : ∀ i, aux_sym_6129 ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := aux_le_lem_6727 (fun n => (G.aux_eq_lem_14674 ι n).2.le) fun i => by
    rw [aux_sym_876, ht]
  have down : -t ≤ 0 := aux_le_lem_6727 (fun n => (G.aux_eq_lem_14674 ι n).1.le) fun i => by
    linarith [(aux_lem_22008 G (ι i)).aux_eq_lem_14407 (hk i), ht i, aux_sym_876 ξ (G.f (ι i))]
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs5822
