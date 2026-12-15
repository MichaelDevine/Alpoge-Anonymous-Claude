import Proofs.AbelianHeights.AbelianHeightsNs264AbelianHeights692
import Proofs.ArtinGalois.AbelianHeightsNs264ArtinGaloisEq
import Proofs.AbelianHeights.AbelianHeightsNs264MvpolyPolyLog
import Proofs.CoreArithmetic.AbelianHeightsNs264CoreArithmetic3526
import Proofs.CoreArithmetic.ConeCoreArithmetic132
import Proofs.CoreArithmetic.ConeCoreArithmetic2590
import Proofs.CoreArithmetic.PolynomialRingsNs966CoreArithmetic2590
import Proofs.ArtinGalois.HeightTransferComputableDvd4
import Proofs.ArtinGalois.HeightTransferPolynomialRingsEq

namespace Arithmetic2.AbelianHeightsNs264

open V.EffectiveForm MilnorWood MilnorWood.PolynomialRingsNs966

structure ArtinGaloisNs206 (G : ℕ → ℕ) : Prop where
  good : CoreArithmeticNs3170 G
  witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G
  core_arithmetic_eq_lem_18102 : HeightTransfer.PolynomialRingsNs70 G (jump G)
  core_arithmetic_eq_of_log_lem_2 : CoreArithmeticNs3494 G IsMvpolyPolyLogHeightExistsPred10

theorem core_arithmetic_prop_lem_1806 {G₀ G K : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (hK : CoreArithmeticNs3170 K) (le : ∀ b, jump^[9] G b ≤ K b) (h_le_hyp_12506 : ∀ b, G₀ b ≤ K b)
    (v : DivisorialModels.IsWittSubspaceEqPred666 G₀) : ArtinGaloisNs206 (jump K) := by
  have t := witt_subspace_prop_of_witt_mvpoly_lem_78 (h₀.abs_le_lem_2052 3) fun _ h => core_arithmetic_eq_lem_17696 _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump.jump.jump.jump
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → CoreArithmeticNs3494 A^[99 ^ 0] P → CoreArithmeticNs3494 K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.core_arithmetic_prop_lem_238 t PolynomialRingsNs966.core_arithmetic_prop_lem_2590 Cone.core_arithmetic_prop_lem_2590).next h₈)
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := down le (((((t.witt_subspace_eq_of_mvpoly_poly_lem_350.next h₄).next h₄.jump).next h₄.jump.jump).next h₄.jump.jump.jump).next h₈)
  have sum_eq_lem_636 := hK.core_arithmetic_eq_lem_22326 0 fun _ h => abelian_heights_prop_lem_662 h_le_hyp_12506 h (witt_subspace_eq_of_mvpoly_poly_lem_350.at hK 0) v
  have matrix_linear_le_lem_2338 := hK.core_arithmetic_eq_lem_22326 0 fun _ h => HeightTransfer.artin_galois_eq_lem_2762 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at hK 0) (small.at hK 0)
  have core_arithmetic_eq_lem_15206 := (hK.core_arithmetic_eq_lem_22326 1 fun _ h => abelian_heights_prop_lem_714 h (sum_eq_lem_636.at hK 1) (matrix_linear_le_lem_2338.at hK 1)).next hK
  have h₉ := hK.jump
  have h_eq_hyp_8590 := (witt_subspace_eq_of_mvpoly_poly_lem_350.next hK).at h₉ 0
  exact ⟨h₉, h_eq_hyp_8590, HeightTransfer.CoreArithmeticNs1490 _ _ (MatrixLinearNs1574 t.lift t.etale t.dual t.ext _ h₉ h_eq_hyp_8590), core_arithmetic_eq_lem_15206⟩

theorem core_arithmetic_le_of_mono_lem_2 {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : CoreArithmeticNs3170 f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem core_arithmetic_le_lem_4616 {m : ℕ} (hm : 3 ≤ m) : CoreArithmeticNs3170 (ack m)^[5] := core_arithmetic_le_of_mono_lem_2 (ack_mono_right m) fun x => by
  have := combinatorics_graph_le_lem_2290 hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem core_arithmetic_le_lem_6440 (b : ℕ) : DivisorialModels.coreArithmeticDef_2840 b ≤ (ack 16)^[5] b := by
  have zmod_exists_lem_60 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [DivisorialModels.coreArithmeticDef_2840, three]
  refine combinatorics_graph_le_lem_828 (m := 15) (by norm_num) (combinatorics_graph_le_lem_828 (m := 14) (by norm_num) (combinatorics_graph_le_lem_828 (m := 13) (by norm_num)
    (zmod_exists_lem_60 _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem core_arithmetic_exists_lem_492 : ∃ G, ArtinGaloisNs206 G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, jump (jump G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ abs_le_lem_322 k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, DivisorialModels.coreArithmeticDef_2840 b ≤ (ack m)^[5] b) → ∃ G, ArtinGaloisNs206 G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, jump (jump G) b ≤ ack (m + 4) (b + 5) := fun m hm h_le_hyp_12506 => by
    have le : ∀ b, jump^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (abs_le_lem_224 (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := core_arithmetic_prop_lem_1806 (core_arithmetic_le_lem_4616 (by norm_num)) (core_arithmetic_le_lem_4616 (m := m) (by omega)) le h_le_hyp_12506 core_arithmetic_eq_lem_3246.1.2.1
    have j₁ := combinatorics_graph_le_lem_828 (m := m) (by omega) fun _ => le_rfl
    generalize jump (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (combinatorics_graph_le_lem_828 (by omega) (combinatorics_graph_le_lem_828 (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) core_arithmetic_le_lem_6440

theorem ArtinGaloisNs206.core_arithmetic_eq_lem_3530 {G : ℕ → ℕ} (k : ArtinGaloisNs206 G) : CoreArithmeticNs3494 (jump G)^[99 ^ 1] IsMvpolyPolyLogHeightExistsPred54 :=
  k.good.jump.core_arithmetic_eq_lem_22326 0 fun _ h => abelian_heights_prop_lem_692 artin_galois_eq_lem_6768 k.good h k.witt_subspace_eq_of_mvpoly_poly_lem_350 k.core_arithmetic_eq_lem_18102 (k.core_arithmetic_eq_of_log_lem_2 _ fun _ => le_rfl)

theorem schemes_curves_prop_lem_20 : ExplicitInequalities :=
  have ⟨_, k, a, b⟩ := core_arithmetic_exists_lem_492
  ⟨k.core_arithmetic_eq_of_log_lem_2 _ a, k.core_arithmetic_eq_lem_3530.next k.good.jump (by norm_num) _ b⟩

theorem convex_measure_prop_lem_20 : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ IsMvpolyPolyLogHeightExistsPred54 G :=
  have ⟨_, k, _, b⟩ := core_arithmetic_exists_lem_492
  ⟨_, k.good.jump.core_arithmetic_le_lem_572 1 fun g => (k.good.jump.core_arithmetic_le_lem_926 (by norm_num) g).trans (b g),
    k.core_arithmetic_eq_lem_3530 _ fun _ => le_rfl⟩

end Arithmetic2.AbelianHeightsNs264
