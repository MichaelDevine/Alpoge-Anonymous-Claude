import Proofs.IntermediateField.IntermediateFieldSubmoduleIdeal2

noncomputable section

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs4539.AuxNs6542

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} (G : AuxNs6542 Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.aux_decl_200.M + 1) := G.auxDef_220

abbrev auxDef_620 (j : Fin (G.aux_decl_200.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev auxDef_705 (j : Fin (G.aux_decl_200.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem aux_eq_lem_13872 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.auxDef_620 (G.index p) = p.1 := by
  simp [auxDef_620]

@[simp]
theorem aux_eq_lem_14867 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.auxDef_705 (G.index p) = p.2 := by
  simp [auxDef_705]

theorem aux_eq_zero_lem_1227 : G.index (0, 0) = 0 := G.aux_eq_zero_lem_2103

theorem aux_le_lem_1633 (j : Fin (G.aux_decl_200.M + 1)) : Y.aux_sym_7565 (G.auxDef_620 j) ≤ G.aux_decl_200.aux_sym_7565 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [aux_eq_lem_13872]
  exact G.aux_sym_2419 p.1 p.2

theorem aux_mem_lem_941 (j : Fin (G.aux_decl_200.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.auxDef_705 j) ∈ G.aux_decl_200.aux_sym_7565 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [aux_eq_lem_14867]
  exact G.aux_sym_2929 p.1 p.2 m

theorem aux_lem_11953 (j j' : Fin (G.aux_decl_200.M + 1)) :
    G.aux_decl_200.x j' / G.aux_decl_200.x j =
      Y.x (G.auxDef_620 j') / Y.x (G.auxDef_620 j) * (G.g (G.auxDef_705 j') / G.g (G.auxDef_705 j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [aux_eq_lem_13872, aux_eq_lem_14867]
  exact G.aux_lem_31500 p.1 p'.1 p.2 p'.2

theorem aux_mem_lem_67 (j : Fin (G.aux_decl_200.M + 1)) :
    ∀ y ∈ G.aux_decl_200.aux_sym_7565 j,
      y ∈ Algebra.adjoin (Y.aux_sym_7565 (G.auxDef_620 j))
        (Set.range fun m => G.g m / G.g (G.auxDef_705 j)) := by
  set S := Algebra.adjoin (Y.aux_sym_7565 (G.auxDef_620 j)) (Set.range fun m => G.g m / G.g (G.auxDef_705 j))
  have hgen : ∀ j', G.aux_decl_200.x j' / G.aux_decl_200.x j ∈ S := by
    intro j'
    rw [aux_lem_11953]
    have h1 : G.g (G.auxDef_705 j') / G.g (G.auxDef_705 j) ∈ S := Algebra.subset_adjoin ⟨G.auxDef_705 j', rfl⟩
    have hm : Y.x (G.auxDef_620 j') / Y.x (G.auxDef_620 j) ∈ Y.aux_sym_7565 (G.auxDef_620 j) :=
      Algebra.subset_adjoin ⟨G.auxDef_620 j', rfl⟩
    have h2 : Y.x (G.auxDef_620 j') / Y.x (G.auxDef_620 j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.aux_sym_7565 (G.auxDef_620 j))
    exact S.mul_mem h2 h1
  have hle : G.aux_decl_200.aux_sym_7565 j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end aux_sym_5167.AuxNs5459.AuxNs4539.AuxNs6542
