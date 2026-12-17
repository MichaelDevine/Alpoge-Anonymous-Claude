import Proofs.Matrix.MatrixSubmoduleComplex14
import Proofs.Scheme.SchemeMvpolyMatrixMem
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_3156
open aux_sym_6671 AuxNs6218 Matrix aux_sym_6671.aux_sym_2902.AuxStruct26

theorem aux_lem_4935 (x : AuxStruct44) {D : AuxStruct54} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 1) (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) :
    D.aux_sym_7570 U y ↔ D.aux_sym_7570 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) := by
  have f : ∀ γ ∈ D.aux_sym_5807 1, ∀ U y, D.aux_sym_7570 U y → D.aux_sym_7570 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) := fun γ h U y a =>
    let n := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 (((x.lv D 1).1 γ).1 h).1 (aux_sym_122.aux_lem_4423 a)).1
    ⟨n.1, n.2.1, aux_sym_122.aux_mem_lem_127 a.2.2⟩
  have i : aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [aux_sym_2902.aux_sym_3653, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem aux_lem_28648 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (t : auxDef_6380) : auxDef_2072 := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, aux_sym_1112, -⟩ := a.l.fld_172 g r g r
  obtain ⟨β, aux_sym_8407, -, aux_sym_6691⟩ := aux_sym_1112 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨h_step_36266, aux_sym_4629⟩ := aux_sym_2832.aux_exists_lem_379 a.G β 𝔥
  have k : ∀ s, ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 s T) ↔ aux_sym_2832.aux_sym_7570 h_step_36266 (aux_sym_2832.aux_sym_2836 s (aux_sym_9078.aux_sym_47 γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((aux_sym_2832.aux_lem_4573 a.G a.l aux_sym_8407 aux_sym_4629).2.2 _ h.1).2.1 h
      rwa [aux_sym_6691 s ((m1 _ _).1.1 h.1).1 T hT, aux_sym_2832.aux_sym_324] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := aux_sym_6691 s s0 T hT
      rw [aux_sym_2832.aux_sym_324] at e
      have := ((aux_sym_2832.aux_lem_4573 a.G a.l (aux_sym_2832.aux_lem_7420 a.l aux_sym_8407) (aux_sym_2832.aux_lem_2776 β aux_sym_4629)).2.2 _ h.1).2.1 h
      rwa [← e, aux_sym_2832.aux_sym_3653 a.G a.l aux_sym_8407 ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := aux_sym_2832.aux_lem_7420 a.l hγ
  have k' : ∀ s, ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 s (aux_sym_9078.aux_sym_47 γ⁻¹.1 T)) ↔ aux_sym_2832.aux_sym_7570 h_step_36266 (aux_sym_2832.aux_sym_2836 s T) := fun s T hT => by
    have := aux_sym_2832.aux_sym_3653 a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (aux_sym_2832.aux_sym_9938 a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, aux_sym_47 ε (aux_sym_2902.aux_sym_297 e₂ p q) = aux_sym_2902.aux_sym_297 e₂ p (aux_sym_47 η q) := fun p q => by rw [aux_sym_2493 e, aux_sym_122.aux_sym_324]
  have l1 : ε ∈ E₂.aux_sym_5807 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := aux_eq_lem_12433 e₂ z
    rw [e, aux_eq_lem_9546, pd.1, pd.1, aux_eq_lem_13952, aux_eq_lem_13952, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := aux_eq_lem_12433 e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (aux_sym_122.aux_sym_7798 h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := aux_eq_lem_12433 e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨h_step_36266, G.map (aux_sym_5088 ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((aux_sym_2832.aux_lem_4573 a.G a.l i ((a.l.fld_664 g r _
      ((a.l.fld_164 g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [aux_lem_4935 x l1, ac, (h2 z hz).2]
end AuxNs1671.aux_sym_3156
