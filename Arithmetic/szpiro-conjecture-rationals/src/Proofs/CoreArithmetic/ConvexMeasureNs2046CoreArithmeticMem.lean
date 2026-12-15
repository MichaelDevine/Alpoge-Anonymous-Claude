module

public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEq
public import Proofs.CoreArithmetic.ConvexMeasureNs2046GraphMatrix136
public import Proofs.CombinatoricsGraph.ConvexMeasureNs2046All

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_mem_lem_1000 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)}
    (h_step_hyp_13302 : ConvexMeasureNs372 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, MatrixLinearNs2146 p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (IsZmodEventuallyPred p 0), B'.H γ (IsZmodEventuallyPred p 0)) ∈ 𝒦 :=
  have h := B.convex_measure_ne_zero_lem_28 B' h_step_hyp_13302 1 0 (fun d hd => hF d fun e => hd (by simp [e, IsSuppSubsetPred2])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (matrix_linear_ne_zero_lem 0), h.2 _ (convex_measure_eq_lem_5268 0) (by simp [IsAbsZmodEqZeroPred])⟩

theorem core_arithmetic_eq_of_inj_lem_62 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : FilteredRingGrading.ConvexMeasureNs1104 (fun j : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (IsZmodEventuallyPred p (n j.1)) := by
  obtain ⟨𝒦, -, mem, polynomial_rings_prop_lem_2038⟩ := B.convex_measure_mem_lem_68 (fun α => e p (n α)) (fun α => IsZmodEventuallyPred p (n α))
    (fun _ => convex_measure_eq_lem_5268 _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.matrix_linear_eq_lem_3368 j.2.2 (convex_measure_eq_lem_5268 _) (by simp),
    fun i j => ⟨polynomial_rings_prop_lem_2038 _ _ i.2.2 _ (mem _ _ j.2.2).1, polynomial_rings_prop_lem_2038 _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem core_arithmetic_eq_lem_20384 (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, CoreArithmeticNs1634 t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem CoreArithmeticNs1634.inj_exists_lem {L : Type} {t : L → ℕ ↪ ℕ} (h : CoreArithmeticNs1634 t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : primeZmodDef_40 p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : CoreArithmeticNs1634 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t)
include hq hs ht

theorem core_arithmetic_exists_lem_78 : ∃ (M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ ψ : M₀.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
    (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
    (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, MatrixLinearNs2468 i y) → ∃ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x = y (s α) ∧
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x = (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := core_arithmetic_exists_of_matrix_lem_20 (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, MatrixLinearNs2468 i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, CombinatoricsGraphNs26 i (s α) (t ⟨α, l⟩) := fun α l => (CombinatoricsGraphNs26.schemes_curves_nonempty_of_mvpoly_poly_lem ..).some
      refine core_arithmetic_prop_of_matrix_disjoint_lem (I := fun α => IsZmodLePred12 p (s α) i) (fun _ _ ne => disjoint_eq_lem_44 (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjoint_eq_lem_44 (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.combinatorics_graph_eq_lem_2520 (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem core_arithmetic_exists_lem_1154 [DecidableEq σ] (D : ConvexMeasureNs90 W) : ∃ (M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (φ ψ : M₀.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170)
    (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
    (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} → M₀.F), FilteredRingGrading.ConvexMeasureNs1104 x x' ∧ ∀ α γ,
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (α, γ)) = D.zmod_eq_of_measurable_lem_2 γ.1 (artinGaloisDef_50 p (s α 0)) ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => D.zmod_eq_of_measurable_lem_2 (γ.1 ∘ IsAbsExistsPred256 p √(q α)) (artinGaloisDef_50 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := core_arithmetic_exists_lem_78 (W := W) hq hs ht
  have link : ∀ γ, ConvexMeasureNs1140 p γ → ∀ n, (D.B all).F γ (e p n) = D.zmod_eq_of_measurable_lem_2 γ (artinGaloisDef_50 p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (matrix_linear_ne_zero_lem n), e, matrix_linear_eq_lem_716]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ}, ∃ x x', ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x = (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x' = (D.B all).H j.2.1 (IsZmodEventuallyPred p (s j.1 0)) ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        core_arithmetic_prop_lem_1546 Finset.univ fun l => D.zmod_eq_of_measurable_lem_2 (j.2.1 ∘ IsAbsExistsPred256 p √(q j.1)) (artinGaloisDef_50 p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := abs_le_lem_580 (D.B all) (s α)
    obtain ⟨B', hB'⟩ := convex_measure_ne_zero_lem_112 (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := core_arithmetic_mem_lem_1000 B B' (core_arithmetic_eq_of_prime_lem_124 φ ψ hφ hψ)
      (fun d hd => (h α _ (supp_eventually_lem_12 D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (combinatorics_graph_eventually_lem_16 D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (matrix_linear_ne_zero_lem 0), matrix_linear_eq_lem_4856, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, matrix_linear_eq_lem_5900, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [matrix_linear_eq_lem_4856, link _ (convex_measure_eq_zero_lem_632 hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' h_step_hyp_46412 using key
  have comm := core_arithmetic_eq_of_inj_lem_62 (D.B all) hs.inj_exists_lem
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (convex_measure_eq_lem_2072 φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), h_step_hyp_46412 _⟩⟩
  · rw [hx, hx']; exact comm.matrix_linear_eq_lem_3368 j
  · rw [← convex_measure_prop_lem_716 φ hφ, ← convex_measure_prop_lem_716 φ hφ, hx, hx', hx, hx']; exact comm.polynomial_rings_prop_lem_2038 i j

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
