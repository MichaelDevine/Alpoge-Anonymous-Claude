module
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEq
public import Proofs.TensorLiouville.AbelianHeightsNs156MatrixLinear848

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MatrixLinearNs1572 MvPolynomial

variable {S : Set (EuclideanSpace ℝ (Fin 2))}

private theorem tensor_liouville_mem_of_euclid_lem {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ {a, b, c}) :
    c ∈ euclidAbsDef (a 1 - b 1) (b 0 - a 0) ((a 1 - b 1) * a 0 + (b 0 - a 0) * a 1) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (collinear_iff_of_mem (Set.mem_insert a _)).1 h
  obtain ⟨r, hr⟩ := core_arithmetic_eq_lem_15176 b (by simp)
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15176 c (by simp)
  have hb : ∀ i, b i = r * v i + a i := fun i => by rw [hr]; simp
  have hc : ∀ i, c i = s * v i + a i := fun i => by rw [hs]; simp
  simp only [euclidAbsDef, Set.mem_ofPred_eq, hb, hc]
  ring

private theorem tensor_liouville_ne_zero_of_euclid_lem {a b : EuclideanSpace ℝ (Fin 2)} (h : a ≠ b) :
    a 1 - b 1 ≠ 0 ∨ b 0 - a 0 ≠ 0 := by
  by_contra! h'
  exact h (PiLp.ext fun i => by fin_cases i <;> simp <;> linarith [h'.1, h'.2])

private theorem tensor_liouville_exists_of_euclid_lem_4 (hS : IsEuclidExistsPred S) (hinf : S.Infinite)
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : ¬ Collinear ℝ {a, b, c}) : ∃ g p, IsEuclidPropPred g S p := by
  have hab : a ≠ b := by rintro rfl; exact h (by simpa using collinear_pair ℝ a c)
  have hac : a ≠ c := by rintro rfl; exact h (by simpa [Set.insert_comm] using collinear_pair ℝ b a)
  have hbc : b ≠ c := by rintro rfl; exact h (by simpa using collinear_pair ℝ a b)
  have := (hinf.sdiff (Set.toFinite {a, b, c})).to_subtype
  let e := Infinite.natEmbedding (S \ {a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))
  let q : Fin 17 → EuclideanSpace ℝ (Fin 2) := fun i => e i
  have hq : ∀ i, q i ∈ S ∧ q i ≠ a ∧ q i ≠ b ∧ q i ≠ c := fun i => by
    have hi := (e i).2
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    exact hi
  let p : Fin 20 → EuclideanSpace ℝ (Fin 2) := Fin.cons a (Fin.cons b (Fin.cons c q))
  have hpS : ∀ i, p i ∈ S := Set.range_subset_iff.1 <| by
    simp [p, Set.insert_subset_iff, Set.range_subset_iff, ha, hb, hc, fun i => (hq i).1]
  have hp : Function.Injective p := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_,
      Fin.cons_injective_iff.2 ⟨?_, fun i j hij => Fin.val_injective (e.injective
        (Subtype.val_injective hij))⟩⟩⟩ <;>
      simp [hab, hac, hbc, fun i => (hq i).2.1, fun i => (hq i).2.2.1,
        fun i => (hq i).2.2.2]
  choose t ht using fun i j => hS (p i) (hpS i) (p j) (hpS j)
  let g := Finset.univ.sup fun k : Fin 20 × Fin 20 => max (t k.1 k.2).num.natAbs (t k.1 k.2).den
  refine ⟨g, p, hS, ⟨hp, hpS, fun i j => ⟨t i j, ?_, ht i j⟩⟩, h⟩
  have hle : max (t i j).num.natAbs (t i j).den ≤ g :=
    Finset.le_sup (f := fun k : Fin 20 × Fin 20 => max (t k.1 k.2).num.natAbs (t k.1 k.2).den)
      (Finset.mem_univ (i, j))
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

private theorem tensor_liouville_exists_lem_8 (hS : IsEuclidExistsPred S) (hinf : S.Infinite) :
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ S ⊆ euclidAbsDef a b c) ∨ ∃ g p, IsEuclidPropPred g S p := by
  obtain ⟨a, ha, b, hb, hab⟩ := hinf.nontrivial
  by_cases hc : ∃ c ∈ S, ¬ Collinear ℝ {a, b, c}
  · obtain ⟨c, hc, hcol⟩ := hc
    exact .inr (tensor_liouville_exists_of_euclid_lem_4 hS hinf ha hb hc hcol)
  · push Not at hc
    exact .inl ⟨_, _, _, tensor_liouville_ne_zero_of_euclid_lem hab,
      fun c hc' => tensor_liouville_mem_of_euclid_lem (hc c hc')⟩

private theorem mvpoly_poly_ne_zero_lem_18 (hS : S.Finite) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, eval (fun i => z i) P = 0 := by
  refine ⟨∏ z ∈ hS.toFinset, (X 0 - C (z 0)), Finset.prod_ne_zero_iff.2 fun z _ h0 => ?_,
    fun z hz => ?_⟩
  · simpa using congrArg (eval fun _ => z 0 + 1) h0
  · rw [map_prod]
    exact Finset.prod_eq_zero (hS.mem_toFinset.2 hz) (by simp)

private theorem mvpoly_poly_ne_zero_lem_226 {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hS : S ⊆ euclidAbsDef a b c) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, eval (fun i => z i) P = 0 := by
  refine ⟨C a * X 0 + C b * X 1 - C c, fun h0 => ?_, fun z hz => ?_⟩
  · have h₀ := congrArg (eval ![0, 0]) h0
    have h₁ := congrArg (eval ![1, 0]) h0
    have h₂ := congrArg (eval ![0, 1]) h0
    simp at h₀ h₁ h₂
    rcases hab with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  · have : a * z 0 + b * z 1 = c := hS hz
    simp [this]

theorem ncard_abs_eq_lem_2 : IsCoreArithmeticEqPred552 := by
  refine fun B => ⟨fun hB S hS hinf => ?_, fun hB S hS => ?_⟩
  · rcases tensor_liouville_exists_lem_8 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · exact .inl ⟨a, b, c, hab, by simp [Set.sdiff_eq_empty.2 hsub]⟩
    · rcases hB g S p hp with ⟨Γ, ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩, hΓ⟩ | hfin
      · exact .inl ⟨a, b, c, hab, hΓ⟩
      · exact .inr ⟨c, r, hr, hΓ⟩
      · simp [hinf.encard_eq] at hfin
  · rcases S.finite_or_infinite with hfin | hinf
    · exact mvpoly_poly_ne_zero_lem_18 hfin
    · rcases tensor_liouville_exists_lem_8 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
      · exact mvpoly_poly_ne_zero_lem_226 hab hsub
      · obtain ⟨P, hP, -, h_step_hyp_36616⟩ := hB g S p hp
        exact ⟨P, hP, h_step_hyp_36616⟩

theorem abs_eq_lem_318 : IsCoreArithmeticEqPred214 := by
  refine fun B => ⟨fun hB S hS hinf => ?_, fun hB S hS hd => ?_, fun hB S hS hinf => ?_⟩
  · rcases tensor_liouville_exists_lem_8 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · exact .inl ⟨a, b, c, hab, by simp [Set.sdiff_eq_empty.2 hsub]⟩
    · rcases hB g S p hp with ⟨Γ, ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩, hΓ⟩ | hN
      · exact .inl ⟨a, b, c, hab, hΓ⟩
      · exact .inr ⟨c, r, hr, hΓ⟩
      · exact absurd (hN.convex_measure_eq_of_measurable_lem (hp.2.1.1.ne (by decide : (0 : Fin 20) ≠ 1))) hinf
  · have hinf : S.Infinite := fun hf => by
      have h₁ := hf.isClosed.closure_eq
      rw [hd.closure_eq] at h₁
      exact Set.infinite_univ (h₁ ▸ hf)
    rcases tensor_liouville_exists_lem_8 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · have hc : IsClosed (euclidAbsDef a b c) := isClosed_eq (by fun_prop) (by fun_prop)
      have hu : ∀ z, z ∈ euclidAbsDef a b c := fun z => hc.closure_subset_iff.2 hsub (hd z)
      have h₀ := hu !₂[0, 0]
      have h₁ := hu !₂[1, 0]
      have h₂ := hu !₂[0, 1]
      simp [euclidAbsDef] at h₀ h₁ h₂
      rcases hab with ha | hb
      · exact ha (by linarith)
      · exact hb (by linarith)
    · obtain ⟨y, hy⟩ := hB g S p hp 0 1 one_pos
      obtain ⟨z, hz, h_step_hyp_3496⟩ := hd.inter_open_nonempty _ Metric.isOpen_ball
        (Metric.nonempty_ball.2 (by positivity : (0 : ℝ) < 1 / (B g + 1)))
      exact (hy hz).2 h_step_hyp_3496
  · rcases tensor_liouville_exists_lem_8 hS hinf with ⟨a, b, c, hab, hsub⟩ | ⟨g, p, hp⟩
    · exact .inl ⟨a, b, c, hab, by rwa [Set.inter_eq_left.2 hsub]⟩
    · have h_ne_hyp_230 : p 0 ≠ p 1 := hp.2.1.1.ne (by decide)
      have h_prod_mem_hyp_4 : ∀ Γ, TensorLiouvilleNs52 (B g) (S \ Γ) p → (S ∩ Γ).Infinite := fun Γ hN hfin =>
        hinf (by rw [← Set.inter_union_sdiff S Γ]; exact hfin.union (hN.convex_measure_eq_of_measurable_lem h_ne_hyp_230))
      rcases hB g S p hp with hN | ⟨Γ, ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩, -, hN⟩
      · exact absurd (hN.convex_measure_eq_of_measurable_lem h_ne_hyp_230) hinf
      · exact .inl ⟨a, b, c, hab, h_prod_mem_hyp_4 _ hN⟩
      · exact .inr ⟨c, r, hr, h_prod_mem_hyp_4 _ hN⟩

end Corollaries.AbelianHeightsNs156
