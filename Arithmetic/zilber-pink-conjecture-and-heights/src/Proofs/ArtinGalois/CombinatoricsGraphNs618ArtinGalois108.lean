module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Abs46
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : CoreArithmeticNs2422} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.AnalyticZeroFree.Field.Quantitative.Chain2.artin_galois_prop_lem_108 (C : Chain2 g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    ConvexMeasureNs1910 n (C.S r τ').convex_measure_eq_lem_2594 :=
  (C.S r τ').measurable_lt_lem_22 fun i => C.val_le_lem_24 r τ' i

theorem _root_.AnalyticZeroFree.Field.Quantitative.Chain2.card_exists_lem_50 (C : Chain2 g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').convex_measure_eq_lem_2594 = 0 := by
  funext m μ
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.core_arithmetic_eq_zero_lem_604 τ' i, if_neg (by omega)]

section WittSubspaceNs1054
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

def val_iff_lem_8 (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem artin_galois_lt_lem_918 {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.absDef_46 r (G.val_iff_lem_8 r hr j) = j := by
  unfold val_iff_lem_8
  split_ifs with h1 h2 h3 <;> simp [absDef_46] <;> omega

theorem artin_galois_eq_lem_4160 (C : Chain2 g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.coreArithmeticDef_1562 C r (G.val_iff_lem_8 r hr j, τ') = (C.S (G.n - j) τ').convex_measure_eq_lem_2594 := by
  unfold coreArithmeticDef_1562
  by_cases hj : j ≤ G.n
  · rw [G.artin_galois_lt_lem_918 hr hj]
  · have h : G.absDef_46 r (G.val_iff_lem_8 r hr j) = G.n := by
      unfold val_iff_lem_8
      split_ifs with h1 h2 h3 <;> simp [absDef_46] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem core_arithmetic_iff_lem_1022 {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.val_iff_lem_8 r hr i = G.val_iff_lem_8 r hr j) :
    i = j := by
  rw [← G.artin_galois_lt_lem_918 hr hi, ← G.artin_galois_lt_lem_918 hr hj, h]

theorem artin_galois_eq_lem_5400 {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.absDef_46 r α < G.n) :
    G.val_iff_lem_8 r hr (G.absDef_46 r α) = α := by
  rcases α with _ | a | b
  · simp [absDef_46, val_iff_lem_8]
  · have := a.2
    simp [absDef_46, val_iff_lem_8, a.2]
  · have := b.2
    simp only [absDef_46] at hα ⊢
    unfold val_iff_lem_8
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem artin_galois_eq_lem_5580 {k : ℕ} (hk : k < G.n) : MatrixLinearNs1134 (G.X k) := by
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω))) G.deriv_norm_eventually_lem
  exact (convex_measure_iff_lem_316.1 h1).1 ⟨k, hk⟩

end WittSubspaceNs1054

theorem artin_galois_eq_lem_9324 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.ArtinGaloisNs814 ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.ArtinGaloisNs814 ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem artin_galois_prop_lem_2950 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (C : Chain2 g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.ArtinGaloisNs814 sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (hω : w.ArtinGaloisNs846 sc.ω)
    (Z : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)) (IsConvexMeasureExistsPred82 : ∀ i ∈ s, MatrixLinearNs1134 (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → towerBound → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.val_iff_lem_8 r hr (cd i)) = w.artinGaloisDef_1058 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.artinGaloisDef_1328 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.ArtinGaloisNs2986 sc (G.coreArithmeticDef_1562 C r) V (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (IsConvexMeasureExistsPred82 i₀ hi₀))
  have h_step_hyp_49662 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.matrix_linear_eq_of_mvpoly_poly_lem 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_step_hyp_49662] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.val_iff_lem_8 r hr (cd i), lb i)
  have matrix_linear_eq_zero_lem_1192 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.core_arithmetic_iff_lem_1022 hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.coreArithmeticDef_1562 C r α = 0 := by
    intro α hα
    by_cases h : G.absDef_46 r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.artin_galois_eq_lem_5400 hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.absDef_46 r α.1) α.2).convex_measure_eq_lem_2594 = 0
      rw [show G.n - G.absDef_46 r α.1 = 0 by omega]
      exact C.card_exists_lem_50 _
  have ha : ∀ α, ConvexMeasureNs1910 sc.n (G.coreArithmeticDef_1562 C r α) := fun α => C.artin_galois_prop_lem_108 _ _
  let J' : ∀ i, w.ArtinGaloisNs814 sc.ω (e i).2 (q i) sc.n (G.coreArithmeticDef_1562 C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.ArtinGaloisNs814 sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.artin_galois_eq_lem_4160 C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => artin_galois_eq_lem_9324 (G.artin_galois_eq_lem_4160 C hr (cd i) (lb i)).symm (J i)
  have key := w.artin_galois_prop_of_card_lem_80 (sc := sc) s hcard (by nlinarith) e matrix_linear_eq_zero_lem_1192 (G.coreArithmeticDef_1562 C r) ha0 ha J' hω hε₀ Z IsConvexMeasureExistsPred82 V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ h_log_hyp_136 (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end AnalyticZeroFree.Field.CoreArithmeticNs3528
