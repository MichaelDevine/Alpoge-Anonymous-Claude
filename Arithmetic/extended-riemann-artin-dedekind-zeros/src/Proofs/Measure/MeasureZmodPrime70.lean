module

public import Proofs.Measure.MeasureZmodPrime63
public import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5822
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X G : AuxNs112 a} {ε : ℝ} (Φ : AuxNs473 X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_29163 {i : ℕ} {z : M.F} (h : aux_sym_3781 (G.f i) (G.h i) z ≤ 0) :
    G.auxDef_9106 i z := (aux_lem_22008 G i).aux_lem_31647 (by unfold aux_sym_3781 at h; linarith)

theorem aux_eq_lem_9912 {g : AuxNs6406 p} {j : auxDef_270 p} (hg : g.1 (e p 0) = j) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) Φ.H₀ = Φ.H j := by subst hg; exact Φ.fld_2958 g _ (aux_ne_zero_lem_5 0)

theorem aux_eq_lem_8087 {z : M.F} (hz : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) z = z) {j : auxDef_270 p} (hj : j ≠ 0) :
    aux_sym_6129 (Φ.H j) z = aux_sym_6129 Φ.H₀ z := by
  obtain ⟨g, hg⟩ := aux_lem_16621 hj
  simpa only [hz, aux_eq_lem_9912 Φ hg] using aux_eq_lem_15209 a (aux_sym_1669 p auxDef_5722 g) Φ.H₀ z

theorem aux_eq_lem_15784 {j : auxDef_270 p} (hj : j ≠ 0) : aux_sym_2804 (Φ.H j) = aux_sym_2804 Φ.H₀ := by
  obtain ⟨g, hg⟩ := aux_lem_16621 hj
  simpa only [aux_eq_lem_9912 Φ hg] using aux_eq_lem_12625 a (aux_sym_1669 p auxDef_5722 g) Φ.H₀

theorem aux_eq_lem_14999 {j : auxDef_270 p} (hj : j ≠ 0) : aux_sym_6129 (Φ.H j) Φ.b = aux_sym_2804 Φ.b ^ 2 :=
  (aux_eq_lem_8087 Φ Φ.aux_eq_lem_14750 hj).trans (Φ.aux_sym_8974.aux_eq_lem_7410 0)

private theorem aux_le_lem_5714 {z : M.F} (hz : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) z = z) :
    aux_sym_6129 Φ.H₀ z ≤ aux_sym_6129 Φ.b z :=
  Φ.aux_sym_8974.le_of_eventually_filter_lem_16 (.of_forall fun n => (aux_eq_lem_8087 Φ hz (aux_ne_zero_lem_5 n)).ge)

theorem aux_eq_lem_14311 {z z' : M.F} (hz : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) z = z)
    (hz' : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) z' = z')
    (le : aux_sym_6129 Φ.b z + aux_sym_6129 Φ.b z' ≤ 0) (h : aux_sym_6129 Φ.H₀ z + aux_sym_6129 Φ.H₀ z' = 0) : aux_sym_6129 Φ.b z = aux_sym_6129 Φ.H₀ z := by
  linarith [aux_le_lem_5714 Φ hz, aux_le_lem_5714 Φ hz']

theorem aux_eq_lem_9398 : Φ.b.aux_sym_181 = Φ.H₀.aux_sym_181 := by
  have key (c : ℝ) : c * Φ.H₀.aux_sym_181 ≤ c * Φ.b.aux_sym_181 := by
    rw [← aux_sym_6440.aux_eq_lem_2372 c Φ.b, aux_sym_876]
    refine Φ.aux_sym_8974.le_of_eventually_filter_lem_16 (.of_forall fun n => ?_)
    obtain ⟨g, hg⟩ := aux_lem_16621 (aux_ne_zero_lem_5 (p := p) n)
    show _ ≤ aux_sym_6129 (Φ.H (e p n)) _
    rw [aux_sym_876, aux_sym_6440.aux_eq_lem_2372, ← aux_eq_lem_9912 Φ hg, aux_eq_lem_5099]
  linarith [key 1, key (-1)]

theorem aux_lem_9396 (h : G.auxDef_9106 0 Φ.H₀) {j : auxDef_270 p} (hj : j ≠ 0) : G.auxDef_9106 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := aux_lem_16621 hj
  simpa only [aux_eq_lem_12567, aux_eq_lem_15031, aux_eq_lem_9912 Φ hg] using aux_lem_16188 a (aux_sym_1669 p auxDef_5722 g) h

theorem aux_lem_22169 (h : G.auxDef_9106 0 Φ.H₀) : G.auxDef_9106 0 Φ.b :=
  Φ.aux_sym_8974.mem_of_eventually_filter_lem (aux_lem_22179 (aux_lem_22008 G 0)) (.of_forall fun n => aux_lem_9396 Φ h (aux_ne_zero_lem_5 n))

theorem aux_eq_lem_6370 (h : G.auxDef_9106 0 Φ.H₀) : aux_sym_6129 Φ.b (G.f 0) = aux_sym_6129 Φ.H₀ (G.f 0) :=
  aux_eq_lem_14311 Φ (aux_eq_lem_12567 G) (aux_eq_lem_15031 G) ((aux_lem_22008 G 0).aux_le_lem_6218 _) ((aux_lem_22008 G 0).aux_sym_187 h)

section AuxNs3832
variable (h : G.auxDef_9106 2 Φ.H₀)
include h

theorem aux_eq_lem_1666 {j v : auxDef_270 p} {ψ : AuxNs781 p} (hj : j ≠ 0) (hψ : AuxNs5229 p ψ) (h0 : ψ j = 0)
    (aux_sym_6589 : ψ v ≠ 0) :
    aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) (Φ.H j) ∧
      aux_sym_6129 (Φ.H j) (G.H (aux_decl_995 auxDef_5722 ψ)) = aux_sym_6129 Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := aux_eq_lem_7090 (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [aux_sym_6589])
  have hk := aux_lem_16188 a (aux_sym_1669 p auxDef_5722 g) h
  rw [aux_eq_lem_9636 G g 1, aux_eq_lem_14794 G g 1, hg₁, hg₂, aux_eq_lem_7442 G aux_sym_6589, aux_eq_lem_9912 Φ hg₀] at hk
  exact ⟨hk, by rw [← aux_eq_lem_15209 a (aux_sym_1669 p auxDef_5722 g) Φ.H₀ (G.h 2), aux_eq_lem_14794 G g 1, hg₂, aux_eq_lem_9912 Φ hg₀]⟩

theorem aux_eq_zero_lem_1741 : aux_sym_6129 Φ.H₀ (G.h 2) = 0 := by
  have k (i : ℕ) := aux_eq_lem_1666 Φ h (v := e p (i + 1)) (aux_ne_zero_lem_5 0) (aux_lem_23404 (i + 1))
    (by simp) (by simp)
  simp only [aux_eq_lem_5739, aux_eq_lem_6930] at k
  exact aux_eq_zero_lem_1464 G (auxDef_5722.trans auxDef_5722) (fun i => (k i).1) fun i => (k i).2

theorem aux_eq_zero_lem_260 {j v : auxDef_270 p} {ψ : AuxNs781 p} (hj : j ≠ 0) (hψ : AuxNs5229 p ψ) (h0 : ψ j = 0)
    (aux_sym_6589 : ψ v ≠ 0) :
    aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) (Φ.H j) ∧ aux_sym_6129 (Φ.H j) (G.H (aux_decl_995 auxDef_5722 ψ)) = 0 :=
  (aux_eq_lem_1666 Φ h hj hψ h0 aux_sym_6589).imp_right (·.trans (aux_eq_zero_lem_1741 Φ h))

theorem aux_lem_13949 {v : auxDef_270 p} {ψ : AuxNs781 p} (hψ : AuxNs5229 p ψ) (aux_sym_6589 : ψ v ≠ 0) :
    aux_sym_6440.AuxNs5301 (G.F (aux_sym_2184 auxDef_5722 v)) (G.H (aux_decl_995 auxDef_5722 ψ)) Φ.b :=
  Φ.aux_sym_8974.mem_of_eventually_filter_lem (aux_lem_22179 (aux_lem_26788 G hψ aux_sym_6589))
    (hψ.2.mono fun n hn => (aux_eq_zero_lem_260 Φ h (aux_ne_zero_lem_5 n) hψ hn aux_sym_6589).1)

theorem aux_lem_16524 (i : ℕ) : G.auxDef_9106 (i + 1) Φ.b := by
  simpa using aux_lem_13949 Φ h (v := e p i) (aux_lem_23404 i) (by simp)

theorem aux_eq_zero_lem_569 {v : auxDef_270 p} {ψ : AuxNs781 p} (hψ : AuxNs5229 p ψ) (aux_sym_6589 : ψ v ≠ 0) :
    aux_sym_6129 Φ.b (G.F (aux_sym_2184 auxDef_5722 v)) = 0 ∧ aux_sym_6129 Φ.b (G.H (aux_decl_995 auxDef_5722 ψ)) = 0 := by
  have move {v : auxDef_270 p} {ψ : AuxNs781 p} (hψ : AuxNs5229 p ψ) (aux_sym_6589 : ψ v ≠ 0) :
      aux_sym_6129 Φ.b (G.H (aux_decl_995 auxDef_5722 ψ)) = aux_sym_6129 Φ.b (G.h 1) := by
    obtain ⟨g, -, hg⟩ := aux_eq_lem_10717 (v := (ψ v)⁻¹ • v) hψ (by simp [aux_sym_6589])
    simpa only [Φ.aux_eq_lem_14750, aux_eq_lem_14794 G g 0, hg] using aux_eq_lem_15209 a (aux_sym_1669 p auxDef_5722 g) Φ.b (G.h 1)
  have h₁ : aux_sym_6129 Φ.b (G.h 1) = 0 := aux_eq_zero_lem_1464 G auxDef_5722 (aux_lem_16524 Φ h) fun i => by
    simpa using move (v := e p i) (aux_lem_23404 i) (by simp)
  have hH := (move hψ aux_sym_6589).trans h₁
  exact ⟨by linarith [(aux_lem_26788 G hψ aux_sym_6589).aux_eq_lem_14407 (aux_lem_13949 Φ h hψ aux_sym_6589)], hH⟩

theorem aux_eq_zero_lem_1462 (i : ℕ) : aux_sym_6129 Φ.b (G.f (i + 1)) = 0 ∧ aux_sym_6129 Φ.b (G.h (i + 1)) = 0 := by
  simpa using aux_eq_zero_lem_569 Φ h (v := e p i) (aux_lem_23404 i) (by simp)

end AuxNs3832

end aux_sym_4249.aux_sym_1256.AuxNs5822
