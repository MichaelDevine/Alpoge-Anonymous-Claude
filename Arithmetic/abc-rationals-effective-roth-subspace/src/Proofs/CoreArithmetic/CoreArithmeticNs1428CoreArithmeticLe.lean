import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088Part2

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

private theorem core_arithmetic_le_lem_6704 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏]
    (val : ArtinGaloisNs1958 T → 𝔏) (a : Arithmetic2.CoreArithmeticNs2806 T.ι (ArtinGaloisNs1088 T)) :
    (G.CoreArithmeticNs3364.S T.dep s a).eval val ≤ (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval val := by
  cases a <;>
  · rw [G.CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, G.CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]
    exact sup_le inf_le_left inf_le_left

theorem core_arithmetic_le_lem_146 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏]
    (val : ArtinGaloisNs1958 T → 𝔏) (b : Bool) (x : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) :
    (up T s b x).eval val ≤ (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval val := by
  rw [up, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
  induction x with
  | atom a => exact core_arithmetic_le_lem_6704 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem core_arithmetic_le_lem_178 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏]
    (val : ArtinGaloisNs1958 T → 𝔏) (β : G.WittSubspaceNs122 T.dep) :
    (G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have h_log_le_hyp_288 (β : G.WittSubspaceNs122 T.dep) :
      (G.CoreArithmeticNs3364.coreArithmeticDef_504 T.dep s β : ArtinGaloisJoinNs (ArtinGaloisNs1958 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.CoreArithmeticNs3364.coreArithmeticDef_504, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836]
    exact inf_le_right
  unfold G.CoreArithmeticNs3364.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (h_log_le_hyp_288 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002 val).1 le_rfl).1
    · exact ((ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002 val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem core_arithmetic_le_lem_5314 (T : Arithmetic2.WittSubspaceNs848) (s : CoreArithmeticNs3364) {𝔏 : Type} [Lattice 𝔏]
    (val : ArtinGaloisNs1958 T → 𝔏) (r : Arithmetic2.WittSubspaceNs74 T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
  refine ⟨((ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010 _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156]
  exact ((ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010 _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end ExplicitBounds.CoreArithmeticNs1428
