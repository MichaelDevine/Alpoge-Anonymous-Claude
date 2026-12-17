module
public import Proofs.Submodule.SubmoduleLinearMapZmod
import Proofs.Submodule.SubmoduleZmodPrime3

@[expose] public section
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {N N₀ : aux_sym_10453 p m}

private theorem aux_lem_23250 (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (aux_sym_7019 p m)).Finite := aux_iff_lem_1587.1 hN
  refine AuxNs6279.aux_lem_19392 (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem aux_eq_lem_11951 (d : ℕ) : low p m d = aux_decl_431 (1 : aux_sym_2902 p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, AuxNs6279.gen (1 : aux_sym_2902 p m) (fun _ => m + 1) l = aux_sym_253 l := fun l => by
    rw [AuxNs6279.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (AuxNs6279.aux_lem_17924.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (AuxNs6279.aux_lem_27281 1 _ ⟨l, hl⟩)

theorem aux_lem_28873 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : aux_sym_2902 p m) (j : Fin d → ℕ),
    AuxNs4788.AuxStruct101 g d ∧ AuxNs4788.AuxStruct101 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = aux_decl_431 g j := by
  have chain := aux_lem_23250 (aux_lem_15755 d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, aux_sym_7945.aux_lem_851 d, aux_sym_7945.aux_lem_14983 (aux_sym_7945.aux_lem_851 d), fun _ => le_rfl, aux_eq_lem_11951 d⟩
  | head aux_sym_5928 _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := AuxNs6279.aux_lt_lem_34 hj aux_sym_5928
    refine ⟨g * g', _, aux_sym_7945.aux_lem_2273 hg hg', aux_sym_7945.aux_lem_14983 (aux_sym_7945.aux_lem_2273 hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem AuxNs3625.aux_lem_18055 (h : AuxNs3625 N) : ∃ g, AuxStruct11 g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := aux_iff_lem_159.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := aux_lem_28873 hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := aux_lem_28873 (N := N ⊓ low p m d) inf_le_right
    have aux_sym_1626 : aux_sym_3399 g d = aux_sym_3399 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [aux_sym_1626, ← eq]; exact aux_eq_lem_689 hd)⟩

theorem aux_lem_21045 (hN : N.FG) (le : N₀ ≤ N) {P : aux_sym_10453 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : aux_sym_2902 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ aux_decl_431 g j →
      P (aux_decl_431 g j) → P (aux_decl_431 g (Function.update j l (j l + 1)))) : P N := by
  have chain := aux_lem_23250 hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain aux_sym_5928 ih =>
    have below := ih (aux_lem_31501 hN aux_sym_5928.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := aux_iff_lem_159.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := aux_lem_28873 hd
    obtain ⟨g', l, -, pos, aux_sym_1626, rfl⟩ := AuxNs6279.aux_lt_lem_34 hj aux_sym_5928
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← aux_sym_1626] at up

end aux_sym_4249.AuxNs4096
