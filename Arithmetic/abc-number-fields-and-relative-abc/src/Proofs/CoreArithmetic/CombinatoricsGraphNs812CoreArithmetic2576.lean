import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

theorem core_arithmetic_prop_lem_2576 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏) :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s (V := ArtinGaloisNs1088 T)).eval val ≤ (G.CoreArithmeticNs3364.M T.dep s (V := ArtinGaloisNs1088 T)).eval val := by
  rw [G.CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]
  exact inf_le_left

theorem core_arithmetic_le_lem_1644 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏)
    (a : Arithmetic2.CoreArithmeticNs2806 T.ι (ArtinGaloisNs1088 T)) :
    (G.CoreArithmeticNs3364.S T.dep s a).eval val ≤ (G.CoreArithmeticNs3364.M T.dep s (V := ArtinGaloisNs1088 T)).eval val := by
  cases a <;>
  · rw [G.CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]
    exact sup_le inf_le_left (core_arithmetic_prop_lem_2576 T s val)

theorem abs_eq_lem_506 : IsCoreArithmeticLePred336 := by
  intro T s 𝔏 _ val b x
  rw [up, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
  induction x with
  | atom a => exact core_arithmetic_le_lem_1644 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem core_arithmetic_prop_lem_310 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏] (val : ArtinGaloisNs1958 T → 𝔏)
    (β : G.WittSubspaceNs122 T.dep) :
    (G.CoreArithmeticNs3364.coreArithmeticDef_504 T.dep s β (V := ArtinGaloisNs1088 T)).eval val ≤ val ⟨(0 : ArtinGaloisNs1088 T), 0, Pi.single β 1, 0⟩ := by
  rw [G.CoreArithmeticNs3364.coreArithmeticDef_504, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]
  exact inf_le_right

theorem core_arithmetic_mem_lem_698 : IsCoreArithmeticLePred138 := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.WittSubspaceNs122 T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.CoreArithmeticNs3364.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002 val).1
      (le_refl ((ArtinGaloisJoinNs.coreArithmeticDef_104 (G.CoreArithmeticNs3364.coreArithmeticDef_504 T.dep s β₀ (V := ArtinGaloisNs1088 T)) (l.map (G.CoreArithmeticNs3364.coreArithmeticDef_504 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (core_arithmetic_prop_lem_310 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (core_arithmetic_prop_lem_310 T s val _)

end Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
