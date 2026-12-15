module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs184Part2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs138
open TensorLiouvilleNs162
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s s' : I → ℝ}

theorem abs_eventually_lem_10 (x : TensorLiouvilleNs184 𝒰 X o s) {y : ∀ i, X i} {D : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (x.val i) ≤ D) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (o i) ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨D + C, (h.and hC).mono fun i ⟨h1, h2⟩ => ?_⟩
  have e := mul_le_mul_of_nonneg_left (dist_triangle (y i) (x.val i) (o i)) (abs_nonneg (s i))
  rw [mul_add] at e
  linarith

theorem tendsto_eq_lem_554 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := by
  obtain ⟨CoreArithmeticNs2664, hx⟩ := x.bdd
  obtain ⟨CombinatoricsGraphNs194, hy⟩ := y.bdd
  rw [TensorLiouvilleNs162.abs_eq_lem_18]
  refine tendsto_eq_lem_214 (C := CoreArithmeticNs2664 + CombinatoricsGraphNs194) 𝒰 ((hx.and hy).mono fun i ⟨h1, h2⟩ => ?_)
  have e := mul_le_mul_of_nonneg_left (dist_triangle_right (x.val i) (y.val i) (o i))
    (abs_nonneg (s i))
  rw [mul_add] at e
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem abs_eventually_lem_6 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (x.val i) (y.val i) ≤ dist (mk x) (mk y) + 1 :=
  (tendsto_eq_lem_554 x y).eventually (Iic_mem_nhds (lt_add_one _))

theorem tendsto_abs_iff_lem {x y : TensorLiouvilleNs184 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ tendsto_eq_lem_554 x y, fun h => tendsto_nhds_unique (tendsto_eq_lem_554 x y) h⟩

theorem abs_eventually_lem {x y : TensorLiouvilleNs184 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  tendsto_abs_iff_lem.2 <| tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

theorem tensor_liouville_eventually_of_abs_lem (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : TensorLiouvilleNs162 𝒰 X o s → TensorLiouvilleNs162 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : TensorLiouvilleNs184 𝒰 X o s, ∃ y : TensorLiouvilleNs184 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : TensorLiouvilleNs184 𝒰 X o s) (y : TensorLiouvilleNs184 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  obtain ⟨C₀, hC₀⟩ := ho
  let g : TensorLiouvilleNs184 𝒰 X o s → TensorLiouvilleNs184 𝒰 Y o' s' := fun x =>
    { val := fun i => f i (x.val i)
      bdd := by
        obtain ⟨C, hC⟩ := x.bdd
        refine ⟨K * C + C₀, (hf.and (hC.and hC₀)).mono fun i ⟨h1, h2, h3⟩ => ?_⟩
        have e1 := mul_le_mul_of_nonneg_left
          (dist_triangle (f i (x.val i)) (f i (o i)) (o' i)) (abs_nonneg (s' i))
        have e2 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        have matrix_linear_eq_lem_9940 := h1 (x.val i) (o i)
        rw [mul_add] at e1
        linarith }
  have key : ∀ x y, dist (mk (g x)) (mk (g y)) ≤ K * dist (mk x) (mk y) := fun x y =>
    le_of_tendsto_of_tendsto (tendsto_eq_lem_554 (g x) (g y)) ((tendsto_eq_lem_554 x y).const_mul (K : ℝ))
      (hf.mono fun i hi => hi (x.val i) (y.val i))
  let F : TensorLiouvilleNs162 𝒰 X o s → TensorLiouvilleNs162 𝒰 Y o' s' :=
    SeparationQuotient.lift (fun x => mk (g x)) fun x y h => by
      have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
      have := key x y
      rw [hxy, dist_self, mul_zero] at this
      exact dist_le_zero.1 this
  refine ⟨F, LipschitzWith.of_dist_le_mul fun p q => ?_, fun x => ⟨g x, fun _ => rfl⟩,
    fun x y h => ?_⟩
  · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    exact key x y
  · show mk (g x) = mk y
    exact abs_eventually_lem (h.mono fun i hi => hi.symm)

end PlacedTensorLiouville.TensorLiouvilleNs138
