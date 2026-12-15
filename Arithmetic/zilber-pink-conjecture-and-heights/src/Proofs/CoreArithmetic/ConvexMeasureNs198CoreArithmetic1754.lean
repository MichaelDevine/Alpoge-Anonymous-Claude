module

public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart3

public import Proofs.CoreArithmetic.MatrixLinearNs370GraphMatrix136

public import Proofs.MatrixLinear.ConvexMeasureNs2046AllPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (convex_measure_ne_zero_lem_28 convex_measure_mem_lem_68 matrix_linear_eq_lem_3368)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046 (CoreArithmeticNs1634 convex_measure_ne_zero_lem_112 abs_le_lem_580 convex_measure_eq_zero_lem_632)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (matrix_linear_eq_lem_896 convex_measure_eq_lem_5268 IsAbsExistsPred256 matrix_linear_eq_lem_5900 matrix_linear_eq_lem_4856)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime]

private theorem core_arithmetic_prop_lem_1754 {M₀ N : ConvexMeasureNs826 (AlgClosureLoc6 p)} (φ : M₀.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S) {J : Type} {x x' : J → M₀.F}
    (h : FilteredRingGrading.ConvexMeasureNs1104 (fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x j)) fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x' j)) :
    FilteredRingGrading.ConvexMeasureNs1104 x x' := by
  refine ⟨fun j => (ConvexMeasureNs826.convex_measure_iff_lem_266 φ hφ).1 (h.matrix_linear_eq_lem_3368 j), fun i j => ?_⟩
  have o := (ConvexMeasureNs826.convex_measure_iff_lem_266 φ hφ).1 (h.matrix_linear_eq_lem_3368 i)
  obtain ⟨k, k'⟩ := h.polynomial_rings_prop_lem_2038 i j
  rw [(h.matrix_linear_eq_lem_3368 i).polynomial_rings_iff_lem_330, ConvexMeasureNs826.convex_measure_eq_lem_2520, ConvexMeasureNs826.convex_measure_eq_lem_2520] at k k'
  exact ⟨(o.polynomial_rings_iff_lem_330 _).2 k, (o.polynomial_rings_iff_lem_330 _).2 k'⟩

private theorem core_arithmetic_eq_lem_14908 {W : primeZmodDef_40 p} (D : ConvexMeasureNs90 W) {γ : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ)
    (n : ℕ) : (D.B ConvexMeasureNs2046.all).F γ (e p n) = D.zmod_eq_of_measurable_lem_2 γ (artinGaloisDef_50 p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [sum_eq_lem_32, e, Finsupp.sum_single_index]

theorem core_arithmetic_mem_lem_1000 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (B' : ConvexMeasureNs198 p M')
    {𝒦 : Set (M.F × M'.F)} (h_step_hyp_13302 : ConvexMeasureNs372 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (IsZmodEventuallyPred p 0), B'.H γ (IsZmodEventuallyPred p 0)) ∈ 𝒦 := by
  have key := ConvexMeasureNs198.convex_measure_ne_zero_lem_28 B B' h_step_hyp_13302 1 0 (fun d hd => hF d fun h0 => hd (by simp [IsSuppSubsetPred2, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (IsZmodEventuallyPred p 0) (convex_measure_eq_lem_5268 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem core_arithmetic_eq_of_inj_lem_62 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    FilteredRingGrading.ConvexMeasureNs1104 (fun j : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (IsZmodEventuallyPred p (n j.1)) := by
  obtain ⟨C, -, hmem, h_witt_le_hyp⟩ := ConvexMeasureNs198.convex_measure_mem_lem_68 B (fun α => e p (n α)) (fun α => IsZmodEventuallyPred p (n α))
    (fun α => convex_measure_eq_lem_5268 _) (fun α β => by simp [matrix_linear_eq_lem_896, hn.eq_iff])
  exact ⟨fun j => ConvexMeasureNs198.matrix_linear_eq_lem_3368 B j.2.2 (convex_measure_eq_lem_5268 _) (by simp [matrix_linear_eq_lem_896]), fun i j =>
    ⟨h_witt_le_hyp _ _ i.2.2 _ (hmem _ _ j.2.2).1, h_witt_le_hyp _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem core_arithmetic_eq_lem_20384 (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, CoreArithmeticNs1634 t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem CoreArithmeticNs1634.inj_exists_lem {L : Type} {t : L → ℕ ↪ ℕ} (h : CoreArithmeticNs1634 t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : primeZmodDef_40 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : CoreArithmeticNs1634 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t)

include hq hs ht

theorem core_arithmetic_exists_lem_78 : ∃ (M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ ψ : M₀.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
    (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
    (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, MatrixLinearNs2468 i y) → ∃ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x = y (s α) ∧
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), ConvexMeasureNs2046.MatrixLinearNs2468 i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := ConvexMeasureNs2046.core_arithmetic_exists_of_matrix_lem_20 R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine ConvexMeasureNs2046.core_arithmetic_prop_of_matrix_disjoint_lem (I := fun α => IsZmodLePred12 p (s α) i)
      (fun α β h => ConvexMeasureNs2046.disjoint_eq_lem_44 (hs h)) hq
      (g := fun α k => ConvexMeasureNs2046.core_arithmetic_eq_lem_22754 ((ConvexMeasureNs2046.CombinatoricsGraphNs26.schemes_curves_nonempty_of_mvpoly_poly_lem i (s α) (t ⟨α, k⟩)).some.convexMeasureDef_662 p))
      (I' := fun α k => IsZmodLePred12 p (t ⟨α, k⟩) i) (fun α k => ConvexMeasureNs2046.CombinatoricsGraphNs26.move _)
      (fun a b h => ConvexMeasureNs2046.disjoint_eq_lem_44 (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := ConvexMeasureNs2046.MatrixLinearNs2468.combinatorics_graph_eq_lem_2520 hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem core_arithmetic_exists_lem_1154 [DecidableEq σ] (D : ConvexMeasureNs90 W) :
    ∃ (M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ ψ : M₀.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
    (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
    (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} → M₀.F), FilteredRingGrading.ConvexMeasureNs1104 x x' ∧ ∀ α γ,
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (α, γ)) = D.zmod_eq_of_measurable_lem_2 γ.1 (artinGaloisDef_50 p (s α 0)) ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l =>
          D.zmod_eq_of_measurable_lem_2 (γ.1 ∘ IsAbsExistsPred256 p √(q α)) (artinGaloisDef_50 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, deriv_coeff_nat_deg_le_lem_6⟩ := core_arithmetic_exists_lem_78 (W := W) hq hs ht
  set B := D.B ConvexMeasureNs2046.all
  have key : ∀ j : σ × {γ // ConvexMeasureNs1140 p γ}, ∃ z : M₀.F × M₀.F,
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        core_arithmetic_prop_lem_1546 Finset.univ (fun l => D.zmod_eq_of_measurable_lem_2 (j.2 ∘ IsAbsExistsPred256 p √(q j.1)) (artinGaloisDef_50 p (t ⟨j.1, l⟩ 0))) ∧
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ z.2 = B.H j.2 (IsZmodEventuallyPred p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := ConvexMeasureNs2046.abs_le_lem_580 B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := ConvexMeasureNs2046.convex_measure_ne_zero_lem_112 B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := core_arithmetic_mem_lem_1000 B₁ B₂ (ConvexMeasureNs2046.core_arithmetic_eq_of_prime_lem_124 φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (ConvexMeasureNs1140.const 1)).1 d, (hB₂ 1 (ConvexMeasureNs1140.const 1)).1 d hd]
        exact (deriv_coeff_nat_deg_le_lem_6 α _ (ConvexMeasureNs2046.supp_eventually_lem_12 D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (ConvexMeasureNs1140.const 1)).2 φ', (hB₂ 1 (ConvexMeasureNs1140.const 1)).2 φ' hφ']
        exact (deriv_coeff_nat_deg_le_lem_6 α _ (ConvexMeasureNs2046.combinatorics_graph_eventually_lem_16 D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, matrix_linear_eq_lem_4856], ?_, by rw [hx'.1, (hB₁ γ hγ).2, matrix_linear_eq_lem_5900]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [matrix_linear_eq_lem_4856, ← hcast, core_arithmetic_eq_lem_14908 D (hcast ▸ convex_measure_eq_zero_lem_632 hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, core_arithmetic_prop_lem_1754 φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (core_arithmetic_eq_lem_14908 D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact core_arithmetic_eq_of_inj_lem_62 B (n := fun α => s α 0) (ConvexMeasureNs2046.CoreArithmeticNs1634.inj_exists_lem hs)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
