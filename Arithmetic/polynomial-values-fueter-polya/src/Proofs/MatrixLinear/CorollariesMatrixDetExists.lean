module

public import Proofs.MatrixLinear.CorollariesNcardAbsEq
public import Proofs.CoreArithmetic.CorollariesZmodEq414
public import Proofs.CombinatoricsGraph.CorollariesCardEq166
public import Proofs.MatrixLinear.CorollariesFieldMatrixLinearEq

@[expose] public section

namespace Corollaries

open scoped LinearAlgebra.Projectivization

theorem matrix_det_exists_of_prime_card_lem (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ p ∣ Nat.card G) :
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  classical
  have hcard : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G =
      Nat.card (G.map (zmodDef_406 p)) := by
    rw [← matrix_zmod_ne_zero_lem, Subgroup.relIndex_ker]
  have det_exists_lem_30 (g : GL (Fin 2) (ZMod p)) :
      zmodDef_406 p g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    rw [← matrix_zmod_ne_zero_lem, MonoidHom.mem_ker]
  have h_step_hyp_30152 (g) (hg : g ∈ G) : ¬ p ∣ orderOf g := fun hd ↦
    hG (hd.trans (Subgroup.orderOf_dvd_natCard G hg))
  have h2 : ∀ h : G.map (zmodDef_406 p), h ≠ 1 →
      {x : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2) | h • x = x}.ncard = 2 := by
    rintro ⟨h, hmem⟩ coeff_ne_zero_of_val_lem
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    exact ncard_abs_eq_of_zmod_lem (fun hc ↦ coeff_ne_zero_of_val_lem (Subtype.ext ((det_exists_lem_30 g).2 hc))) (h_step_hyp_30152 g hg)
  rcases card_exists_of_ncard_abs_lem h2 with
    h1 | ⟨x, y, hxy, hfix, ⟨h, hmem⟩, coeff_ne_zero_of_val_lem, hx, hy⟩ | ⟨hmem, h5⟩
  · refine Or.inl ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two],
      fun g hg ↦ Or.inl ?_⟩
    have : Subsingleton (G.map (zmodDef_406 p)) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      ((det_exists_lem_30 g).mp (congrArg Subtype.val
        (Subsingleton.elim (⟨_, Subgroup.mem_map_of_mem _ hg⟩ : G.map (zmodDef_406 p)) 1)))
    rw [← hc]
    exact Matrix.scalar_commute c (fun _ ↦ Commute.all _ _) _
  · obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    refine Or.inl ⟨2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1, ?_,
      matrix_det_zmod_ne_zero_lem_10 (fun hc ↦ coeff_ne_zero_of_val_lem (Subtype.ext ((det_exists_lem_30 g).2 hc)))
        (h_step_hyp_30152 g hg),
      fun g' hg' ↦ matrix_zmod_eq_lem_8 hxy hx hy
        (hfix ⟨_, Subgroup.mem_map_of_mem _ hg'⟩)⟩
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [nsmul_eq_mul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · refine Or.inr ⟨hcard ▸ hmem, fun g hg ↦ ?_⟩
    obtain ⟨e, he, deriv_coeff_nat_deg_le_lem_6⟩ := h5 ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    exact ⟨e, he, (det_exists_lem_30 _).mp (by rw [map_pow]; exact congrArg Subtype.val deriv_coeff_nat_deg_le_lem_6)⟩

end Corollaries
