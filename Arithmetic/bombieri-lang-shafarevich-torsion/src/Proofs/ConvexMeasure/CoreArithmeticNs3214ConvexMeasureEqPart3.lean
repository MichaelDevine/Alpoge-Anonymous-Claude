import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ConvexMeasureNs1344
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V}
theorem convex_measure_eq_zero_lem_20 (r : ℝ) (a b : V) : G.q (r • a) b = G.q a (r • b) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smulₛₗ, map_smul, Complex.conj_ofReal]
  rfl
variable [FiniteDimensional ℂ V] {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) (L : PolynomialRingsNs32) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDetLtPred c)
include L hc
theorem core_arithmetic_eq_lem_236 (s s' : K.S) (g : E n → ℂ) (h0 : ∀ x ∉ c.source, G.q (K.ι s x) (K.ι s' x) = 0)
    (h1 : ∀ y ∈ c.target, G.q (G.rep (K.ι s) c y) (G.rep (K.ι s') c y) = g y) (h2 : ∀ y ∉ c.target, g y = 0) : K.P.Q s s' = ∫ y, g y := by
  have a := (L.CoreArithmeticNs2762 n V G Z K).2.2.2.2.2.2.2.1 s s'
  have b := ((L.CoreArithmeticNs3264 n V G Z).1 _ _ ((K.range (K.ι s)).1 ⟨s, rfl⟩) ((K.range (K.ι s')).1 ⟨s', rfl⟩)).2 K.μ K.convex_measure_eq_lem_7024 c hc _ subset_rfl c.open_source.measurableSet
  rw [c.image_source_eq_target] at b
  have z : ∀ x ∉ c.source, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det = 0 := fun x hx => by rw [h0 x hx, zero_div]
  exact a.trans ((setIntegral_eq_integral_of_forall_compl_eq_zero z).symm.trans (b.trans
    ((setIntegral_congr_fun c.open_target.measurableSet fun y hy => h1 y hy).trans (setIntegral_eq_integral_of_forall_compl_eq_zero h2))))
variable {A : Set (E n)} (hA : A ⊆ c.target) {χ : E n → ℝ} (hχ : ConvexMeasureNs42 A χ)
include hA hχ
theorem core_arithmetic_prop_lem_2 (s : K.S) : ConvexMeasureNs42 A fun y => χ y • G.rep (K.ι s) c y :=
  (L.CoreArithmeticNs3312.2 n V A c.target (G.rep (K.ι s) c) hχ.1 c.open_target hA fun y hy =>
    (((L.D2 n V G Z).2.2.1 _ ((K.range (K.ι s)).1 ⟨s, rfl⟩)).2 c hc y hy).1.contDiffWithinAt).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ hχ
theorem matrix_linear_eventually_lem_2 {κ : E n → ℝ} (hκ : ConvexMeasureNs466 κ) {ε : ℝ} (e : 0 < ε) {X : K.S →L[ℂ] K.S}
    (hX : ∀ s, K.ι (X s) = G.ext c fun y => χ y • integralDef_4 κ ε (fun z => χ z • G.rep (K.ι s) c z) y) (u v : K.S) : K.P.Q (X u) v = K.P.Q u (X v) := by
  obtain ⟨C, m⟩ := L.ArtinGaloisNs896.2 n V G κ hκ
  have t := core_arithmetic_prop_lem_2 K L hc hA hχ
  have o : ∀ s, ∀ x ∉ c.source, K.ι (X s) x = 0 := fun s x hx => (congrFun (hX s) x).trans (Set.indicator_of_notMem hx _)
  have r : ∀ s, ∀ y ∈ c.target, G.rep (K.ι (X s)) c y = χ y • integralDef_4 κ ε (fun z => χ z • G.rep (K.ι s) c z) y := fun s y hy => by
    have matrix_linear_eq_zero_of_norm_lem_2 : ConvexMeasureNs42 A fun y => χ y • integralDef_4 κ ε (fun z => χ z • G.rep (K.ι s) c z) y :=
      ⟨hχ.1, hχ.2.1.smul (m ε e A _ (t s)).1.2.1, fun y h => by simp only [hχ.2.2 y h, zero_smul]⟩
    rw [hX]
    exact ((L.D2 n V G Z).2.2.2 c A _ hc hA matrix_linear_eq_zero_of_norm_lem_2).2.1 y hy
  have z : ∀ s, ∀ y ∉ c.target, χ y • G.rep (K.ι s) c y = 0 := fun s y hy => (t s).2.2 y fun h => hy (hA h)
  have a := core_arithmetic_eq_lem_236 K L hc (X u) v (fun y => G.q (integralDef_4 κ ε (fun z => χ z • G.rep (K.ι u) c z) y) (χ y • G.rep (K.ι v) c y))
    (fun x hx => by simp only [o u x hx, map_zero, ContinuousLinearMap.zero_apply]) (fun y hy => by rw [r u y hy]; exact convex_measure_eq_zero_lem_20 _ _ _)
    fun y hy => by simp only [z v y hy, map_zero]
  have b := core_arithmetic_eq_lem_236 K L hc u (X v) (fun y => G.q (χ y • G.rep (K.ι u) c y) (integralDef_4 κ ε (fun z => χ z • G.rep (K.ι v) c z) y))
    (fun x hx => by simp only [o v x hx, map_zero]) (fun y hy => by rw [r v y hy]; exact (convex_measure_eq_zero_lem_20 _ _ _).symm)
    fun y hy => by simp only [z u y hy, map_zero, ContinuousLinearMap.zero_apply]
  exact a.trans (((m ε e A _ (t u)).2.2.2.2.2.2.2 A _ 0 (t v)).2.2.trans b.symm)
end ConvexMeasureNs1344
theorem convex_measure_eq_lem_1890 : PolynomialRingsNs32 → IsNormExistsPred14 := by
  intro L n V _ _ _ G Z K m c A χ κ p hκ
  have matrix_linear_le_lem_2338 : ∀ l, IsDetLtPred (c l) := fun l => ((L.D1 n Z).1 _ (p.artin_galois_prop_lem_1672 l)).1
  have ta : ∀ l, ConvexMeasureNs42 (A l) fun y => χ l y • (1 : V →L[ℂ] V) := fun l =>
    ⟨(p.test l).1, (p.test l).2.1.smul contDiff_const, fun y h => by simp only [(p.test l).2.2 y h, zero_smul]⟩
  obtain ⟨C₀, mvpolyPolyDef_182⟩ := L.ArtinGaloisNs896.2 n V G κ hκ
  have e : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have op : ∀ k : ℕ, IsConvexMeasureExistsPred112 (V := V) (integralDef_4 κ (1 / ((k : ℝ) + 1))) 1 := fun k A f t =>
    ⟨⟨_, (mvpolyPolyDef_182 _ (e k) A f t).1⟩, (mvpolyPolyDef_182 _ (e k) A f t).2.2.1.trans_eq (one_mul _).symm, fun A' f' a t' => ((mvpolyPolyDef_182 _ (e k) A f t).2.2.2.2.2.2.2 A' f' a t').1⟩
  choose C _ hC using fun l => L.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (p.sub l) (ta l) (ta l)
  choose X b hX using fun l (k : ℕ) => hC l _ 1 zero_le_one (op k)
  refine ⟨fun k => ∑ l, X l k, fun k s => ?_, ⟨∑ l, C l * 1, fun k => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => b l k)⟩, fun k u v => ?_⟩
  · show K.ι ((∑ l, X l k) s) = _
    rw [ContinuousLinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => hX l k s
  · simp only [MatrixLinearNs696.Q, ContinuousLinearMap.sum_apply, sum_inner, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun l _ => ConvexMeasureNs1344.matrix_linear_eventually_lem_2 K L (matrix_linear_le_lem_2338 l) (p.sub l) (p.test l) hκ (e k) (hX l k) u v
end ProjectiveVarieties.CoreArithmeticNs3214
