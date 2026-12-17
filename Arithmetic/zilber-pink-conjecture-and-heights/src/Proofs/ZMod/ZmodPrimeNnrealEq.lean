import Proofs.Matrix.MatrixZmodPrime10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058 aux_sym_10020

namespace AuxNs3582
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

omit [Fintype σ] in
theorem eq_of_finset_lem_17 {β : σ} {T : Finset σ} (h : β ∉ T) : aux_sym_4076 (insert β T) = Pi.single β 1 + aux_sym_4076 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [aux_sym_4076, e, h]
  · simp [aux_sym_4076, e]

omit [Fintype σ] in
theorem finset_eq_zero_lem_14 : aux_sym_4076 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [aux_sym_4076]

theorem aux_eq_zero_lem_822 (d : AuxStruct249 ζ κ j E) : aux_sym_7006 ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (zmodDef_134 0 E) 0 (nnrealDef_67 n j 0 0) (d.aux_lem_10642 0)
  have w : nnrealDef_67 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [nnrealDef_67]
  simp only [zero_smul, aux_sym_10020.nnreal_eq_zero_lem_2] at h
  change ζ (zmodDef_134 0 E) (nnrealDef_67 n j 0 0) = 0
  rw [w]
  exact h

theorem eq_of_finset_lem_106 (d : AuxStruct249 ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    aux_sym_7006 ζ j E 0 (aux_sym_4076 (insert β T)) 0 = (d.aux_decl_299 β 0).up ⊞₂ aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0 := by
  have single := d.aux_eq_lem_10583 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.eq_of_nnreal_lem_356, eq_of_finset_lem_17 h, add_zero]

theorem aux_lem_23991 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (φ : aux_sym_340 M) : AuxNs4561 φ 0 0 0 := fun a => by
  rw [sub_zero, aux_sym_6440.aux_sym_8603]
  split_ifs
  · exact le_top
  · exact (AuxStruct26.Sub.aux_eq_lem_4588 φ).le

theorem aux_lem_32643 (d : AuxStruct249 ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, AuxNs6210 (d.aux_decl_299 β) D c)
    (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : AuxNs4561 ((u β).U (ξ β)).1 (d.aux_decl_299 β 0).up y ε) :
    AuxNs4561 (finsetProdDef_26 fun β => ((u β).U (ξ β)).1) (d.aux_decl_299 β 0).up y ε := by
  set f : σ → aux_sym_340 W.M := fun β => ((u β).U (ξ β)).1
  have aux_sym_1126 : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).aux_sym_306 (d.aux_lem_31114 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : finsetProdDef_26 f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [finsetProdDef_26, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => aux_sym_1126 a b))
  have aux_sym_472 : ∀ a, aux_sym_1256.Stab ((Finset.univ.toList.erase β).map f).prod ((d.aux_decl_299 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => aux_sym_1256.Stab φ _) (fun _ _ h h' => h.mul h') (aux_sym_1256.Stab.aux_sym_62 _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').of_witt_lem_50 (ξ β') fun z => (d.aux_lem_31114 ne z 0).1 a
  rw [split]
  simpa using h.mul (AuxNs4561.aux_lem_16479 aux_sym_472)

end AuxNs3582

open AuxNs3582 in
theorem aux_lem_7803 : AuxNs3582 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε h_step_9099 h_step_29784 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [finset_eq_zero_lem_14, aux_eq_zero_lem_822 d, h_step_9099, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact aux_lem_23991 _
  | insert β T hβ ih =>
    rw [eq_of_finset_lem_106 d hβ, h_step_29784 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((aux_lem_32643 d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
