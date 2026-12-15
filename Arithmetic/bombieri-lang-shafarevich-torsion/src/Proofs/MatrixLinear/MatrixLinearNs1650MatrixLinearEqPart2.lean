module
public import Proofs.MatrixLinear.MatrixLinearNs1650Low
import Proofs.MatrixLinear.MatrixLinearCoverNsCoverMatrixLinear1422

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {N N₀ : CoreArithmeticNs3798 p m}

private theorem matrix_linear_eq_lem_9824 (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (IsSubmoduleIffPred42 p m)).Finite := zmod_iff_lem_78.1 hN
  refine MatrixLinearCoverNs.matrix_linear_prop_lem_1422 (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem supp_eq_lem_50 (d : ℕ) : low p m d = prod_eq_lem_8 (1 : MatrixLinearNs806 p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, MatrixLinearCoverNs.gen (1 : MatrixLinearNs806 p m) (fun _ => m + 1) l = convexMeasureDef_40 l := fun l => by
    rw [MatrixLinearCoverNs.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (MatrixLinearCoverNs.core_arithmetic_le_lem_3728.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (MatrixLinearCoverNs.matrix_linear_eventually_of_ideal_lem 1 _ ⟨l, hl⟩)

theorem core_arithmetic_prop_lem_3372 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : MatrixLinearNs806 p m) (j : Fin d → ℕ),
    MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = prod_eq_lem_8 g j := by
  have chain := matrix_linear_eq_lem_9824 (matrix_linear_le_lem_1164 d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, MatrixLinearNs2036.matrix_linear_le_lem_66 d, MatrixLinearNs2036.matrix_linear_eq_lem_6340 (MatrixLinearNs2036.matrix_linear_le_lem_66 d), fun _ => le_rfl, supp_eq_lem_50 d⟩
  | head polynomial_rings_iff_lem_290 _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := MatrixLinearCoverNs.matrix_linear_exists_lem_32 hj polynomial_rings_iff_lem_290
    refine ⟨g * g', _, MatrixLinearNs2036.matrix_linear_mem_lem_180 hg hg', MatrixLinearNs2036.matrix_linear_eq_lem_6340 (MatrixLinearNs2036.matrix_linear_mem_lem_180 hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem MatrixLinearNs1468.supp_abs_exists_lem (h : MatrixLinearNs1468 N) : ∃ g, MatrixLinearNs30 g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := core_arithmetic_prop_lem_3372 hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := core_arithmetic_prop_lem_3372 (N := N ⊓ low p m d) inf_le_right
    have statement_type_bridge : log_eventually_lem_8 g d = log_eventually_lem_8 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [statement_type_bridge, ← eq]; exact matrix_linear_le_lem_104 hd)⟩

theorem matrix_linear_prop_lem_1552 (hN : N.FG) (le : N₀ ≤ N) {P : CoreArithmeticNs3798 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : MatrixLinearNs806 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ prod_eq_lem_8 g j →
      P (prod_eq_lem_8 g j) → P (prod_eq_lem_8 g (Function.update j l (j l + 1)))) : P N := by
  have chain := matrix_linear_eq_lem_9824 hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain polynomial_rings_iff_lem_290 ih =>
    have below := ih (matrix_linear_eq_lem_13260 hN polynomial_rings_iff_lem_290.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := core_arithmetic_prop_lem_3372 hd
    obtain ⟨g', l, -, pos, statement_type_bridge, rfl⟩ := MatrixLinearCoverNs.matrix_linear_exists_lem_32 hj polynomial_rings_iff_lem_290
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← statement_type_bridge] at up

end PlacedTensorLiouville.MatrixLinearNs1650
