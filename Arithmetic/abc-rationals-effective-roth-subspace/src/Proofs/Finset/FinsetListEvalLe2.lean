import Proofs.ZMod.ZmodPrimeList2

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

private theorem eval_le_lem_29 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏]
    (val : aux_sym_6738 T → 𝔏) (a : aux_sym_5167.AuxNs4792 T.ι (aux_sym_3628 T)) :
    (G.AuxStruct286.S T.dep s a).eval val ≤ (G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval val := by
  cases a <;>
  · rw [G.AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, G.AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21]
    exact sup_le inf_le_left inf_le_left

theorem eval_le_lem (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏]
    (val : aux_sym_6738 T → 𝔏) (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) :
    (up T s b x).eval val ≤ (G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval val := by
  rw [up, aux_sym_7815.eval_eq_lem_132]
  induction x with
  | atom a => exact eval_le_lem_29 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_le_lem_2 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏]
    (val : aux_sym_6738 T → 𝔏) (β : G.aux_sym_788 T.dep) :
    (G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have h_step_14885 (β : G.aux_sym_788 T.dep) :
      (G.AuxStruct286.aux_sym_1920 T.dep s β : aux_sym_7815 (aux_sym_6738 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.AuxStruct286.aux_sym_1920, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_7815.eval_eq_lem_46]
    exact inf_le_right
  unfold G.AuxStruct286.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (h_step_14885 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((aux_sym_7815.eval_iff_of_list_lem val).1 le_rfl).1
    · exact ((aux_sym_7815.eval_iff_of_list_lem val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem eval_le_lem_23 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏]
    (val : aux_sym_6738 T → 𝔏) (r : aux_sym_5167.AuxNs441 T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, aux_sym_7815.eval_eq_lem_132]
  refine ⟨((aux_sym_7815.eval_iff_of_list_lem_2 _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← aux_sym_7815.eval_eq_lem_21]
  exact ((aux_sym_7815.eval_iff_of_list_lem_2 _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end aux_sym_4781.AuxNs2484
