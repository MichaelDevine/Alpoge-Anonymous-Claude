module

public import Proofs.CoreArithmetic.TensorLiouvilleNs74CoreArithmeticNs882

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : CoreArithmeticNs3752}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem CoreArithmeticNs882.log_exp_card_le_lem_10 [Nonempty M] (ha : CoreArithmeticNs882 a μ φ) (convexMeasureDef_462 : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → EuclideanPlaneR2) (hk : ∀ u, CoreArithmeticNs3734 a φ (y₀ u) convexMeasureDef_462) (q : Q → EuclideanPlaneR2) (hG : 0 < G) :
    (ext a μ φ convexMeasureDef_462 q).ex F G ≤
      a.ex F G * Real.exp ((PolynomialRingsNs1990 (Sum.elim y₀ q) - PolynomialRingsNs1990 y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ convexMeasureDef_462 y₀
  have h₁ : CoreArithmeticNs882 a₁ μ (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 y₀) := core_arithmetic_eq_lem_11440 convexMeasureDef_462 y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.IsAbsExistsPred156 ha ?_ fun s => (core_arithmetic_eq_lem_1140 convexMeasureDef_462 y₀ s).le).combinatorics_graph_le_lem_722 F hG
    rintro (v | u)
    exacts [core_arithmetic_eq_lem_17594 v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 core_arithmetic_eq_lem_15176
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have h_step_hyp_2540 : a₁.IsCombinatoricsGraphNeZeroPred6 T c := fun x hx u hu v core_arithmetic_eq_lem_15176 => by
    obtain ⟨s, rfl⟩ := h₁.lin_indep_matrix_det_exists_lem hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v core_arithmetic_eq_lem_15176
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, core_arithmetic_eq_lem_15176⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v core_arithmetic_eq_lem_15176
    exact ⟨u, rfl⟩
  have h_eq_hyp_1442 := CoreArithmeticNs3752.log_exp_card_le_lem_8 F a₁ T c h_step_hyp_2540 (hmem u₀) q hG
  rw [convex_measure_le_lem_560 _ y₀ hrange, convex_measure_le_lem_560 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at h_eq_hyp_1442
  have h_step_hyp_6472 : (ext a μ φ convexMeasureDef_462 q).TensorLiouvilleNs146 (a₁.IsTensorLiouvillePropPred4 (.inr u₀) (c (.inr u₀)) q) := by
    refine (core_arithmetic_eq_lem_11440 convexMeasureDef_462 q).IsAbsExistsPred156 (h₁.IsTensorLiouvillePropPred4 _ _ q) ?_ fun s =>
      ((core_arithmetic_eq_lem_1140 convexMeasureDef_462 q s).trans ((sum_eq_lem_1594 _ _ q s).trans (core_arithmetic_eq_lem_1140 convexMeasureDef_462 y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (h_step_hyp_6472.combinatorics_graph_le_lem_722 F hG).trans (h_eq_hyp_1442.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem combinatorics_graph_ne_lem_80 {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem CoreArithmeticNs882.log_exp_card_le_lem_16 [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : CoreArithmeticNs882 a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : CoreArithmeticNs3734 a φ (a.y v₀) Prod.snd) (q : Q → EuclideanPlaneR2) (hG : 0 < G) :
    a.ex F G * Real.exp ((PolynomialRingsNs1990 (Sum.elim a.y q) - PolynomialRingsNs1990 a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.core_arithmetic_eq_zero_lem_800, zero_mul]
    exact CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _
  let y₀ : Unit → EuclideanPlaneR2 := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := IsCoreArithmeticPropPred72 a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : CoreArithmeticNs882 a₁ (fun s => μ s.1) φ₁ := core_arithmetic_eq_lem_11440 _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.IsAbsExistsPred156 h₁ (fun v => (core_arithmetic_eq_lem_17594 v).ext _ _) fun s => (core_arithmetic_eq_lem_1140 _ y₀ s).ge).combinatorics_graph_le_lem_722 F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ h_le_hyp_10960 using fun v => combinatorics_graph_ne_lem_80 (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [h_le_hyp_10960 v g x (not_exists.1 hx)]
  have hC := CoreArithmeticNs3752.log_exp_card_le_lem_26 F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [convex_measure_le_lem_560 a₁.y a.y hrange, convex_measure_le_lem_560 (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have h_step_hyp_6472 : (a₁.IsTensorLiouvillePropPred4 (.inr ()) (fun m : M => m) q).TensorLiouvilleNs146 (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.IsTensorLiouvillePropPred4 _ _ q).IsAbsExistsPred156 (core_arithmetic_eq_lem_11440 _ q) ?_ fun s =>
      (((sum_eq_lem_1594 _ _ q s).trans (core_arithmetic_eq_lem_1140 _ y₀ s)).trans (core_arithmetic_eq_lem_1140 _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(core_arithmetic_eq_lem_17594 v).ext _ _, hk.ext _ _, core_arithmetic_prop_lem_2020 _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (h_step_hyp_6472.combinatorics_graph_le_lem_722 F hG))

end action
end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
