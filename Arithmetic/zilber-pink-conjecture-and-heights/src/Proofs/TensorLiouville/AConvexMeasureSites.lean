import Proofs.CoreArithmetic.CoreArithmeticNs3758CoreArithmeticEq
import Proofs.TensorLiouville.GPolynomialRingsDvd

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def ConvexMeasureSitesNs2 (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, MatrixLinearNs1204 z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem tensor_liouville_eq_zero_of_submodule_lem {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace CombinatoricsGraphNs12
variable (M : CombinatoricsGraphNs12 κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, MatrixLinearNs1204 u S) (matrix_linear_prop_lem_2132 : MatrixLinearNs1204 z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * CoreArithmeticNs2378 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ CoreArithmeticNs2378 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → CoreArithmeticNs2378 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → CoreArithmeticNs2378 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub matrix_linear_prop_lem_2132 red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArtinGaloisNs2632 ρ φ₁) (matrix_linear_le_lem_1950 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      CoreArithmeticNs1322 (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, ConvexMeasureSitesNs2 (CoreArithmeticNs632 bs a 0) w ∧ ∀ k, PolynomialRingsNs748 ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ ConvexMeasureSitesNs2 (CoreArithmeticNs632 bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ CoreArithmeticNs100 κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ CoreArithmeticNs100 κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ CoreArithmeticNs2378 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, log_eventually_lem_8, sum_exists_of_lin_indep_lem, polynomialRingsDef_504⟩ := M.mvpoly_poly_ne_zero_of_finrank_compact_lem bs 𝒰 c0 h0 sub matrix_linear_prop_lem_2132 red
  have P := M.convexMeasureDef_606 x₀ m0
  obtain ⟨r, e, b, combinatorics_graph_eq_lem_5482, O, E, matrix_linear_eq_lem_6810, hb, e0, id⟩ := M.matrixDef_10 R F D (fun b φ v m => submodule_iff_lem_102.2 fun i n =>
    submodule_iff_lem_102.1 m i fun k => n (matrix_linear_le_lem_1950 φ v i k)) m0
  obtain ⟨l1, sqrtNormIntegralDef⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (sum_exists_of_lin_indep_lem.mono fun _ => And.left)
  have coreArithmeticDef_1410 := polynomialRingsDef_504 x₀ m0 z0 r b e matrix_linear_eq_lem_6810 (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have det_eq_lem_342 := fun k => O.det_eq_lem_342 P E (σ k)
  have mvpolyPolyDef_182 : Monotone fun k => ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have combinatoricsGraphDef_120 : ∀ k i, e i ∈ ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [submodule_matrix_mem_lem_30, O.matrix_linear_mem_lem_1588, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨submodule_matrix_mem_lem_30.2 (det_eq_lem_342 k).top, sum_mem fun i _ => coreArithmeticDef_1410 i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  have ok : ∀ k, ConvexMeasureSitesNs2 (CoreArithmeticNs632 bs a 0) (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.matrix_linear_le_of_matrix_lem_2 _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, tensor_liouville_eq_zero_of_submodule_lem fun _ => E.zmod_exists_lem_60 _⟩
  obtain ⟨B, hB⟩ := M.IsMatrixLinearPropPred m0 (det_eq_lem_342 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, det_eq_lem_342 r, fun P => E.zmod_exists_lem_60 _, mvpolyPolyDef_182, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      matrix_linear_eventually_lem_144 P two_pos ((det_eq_lem_342 (k + 1)).tensor_liouville_prop_lem_2 P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [submodule_matrix_mem_lem_30, MatrixLinearNs718.submoduleAbsDef, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, combinatoricsGraphDef_120] at n
    exact n.false
  · simpa [t0.ne'] using sum_mem_lem_1728 (N := fun _ : Unit => t • N) (fun _ => (det_eq_lem_342 (k + 1)).up P (det_eq_lem_342 r) (mvpolyPolyDef_182 h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ CoreArithmeticNs632 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ CoreArithmeticNs632 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, polynomial_rings_le_lem_1128⟩ := ((lim.eventually ((M.lt _ fun y h => matrix_exists_lem_156 (M.convexMeasureDef_606 y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨polynomial_rings_le_lem_1128, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨tensor_liouville_ne_zero_lem_34 P.toSchemesCurvesNs156 F D _ _ (hb i).2.2 (hb i).2.1,
    tensor_liouville_ne_zero_lem_34 P.toSchemesCurvesNs156 F D _ _ (matrix_linear_eq_zero_lem_1080 P.toSchemesCurvesNs156 (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have matrix_linear_lt_lem_352 : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (MatrixLinearNs718.submoduleAbsDef e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [matrix_linear_le_lem_2088, t1.eventually sum_exists_of_lin_indep_lem] with q h1 h2 k i n
    refine ⟨M.artin_galois_eq_lem_4852 _ _ ((id k).1 _ h1.1) _ ((combinatoricsGraphDef_120 k i).2 n), polynomialRingsDef_504 _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) matrix_linear_eq_lem_6810
      (fun i => ⟨(hb i).1, M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.matrix_linear_eq_lem_1942] using M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) e0
  have matrix_linear_eq_lem_12402 := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (log_eventually_lem_8 _ (mvpoly_poly_tot_deg_exists_lem_18 _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (log_eventually_lem_8 _ (mvpoly_poly_tot_deg_exists_lem_18 _).1 _ (mvpoly_poly_tot_deg_exists_lem_18 i).1 (matrix_linear_eq_lem_6810 h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => matrix_linear_lt_lem_352.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.core_arithmetic_eq_zero_lem_780, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, t1.eventually sum_exists_of_lin_indep_lem, t1.eventually (l1.eventually hO), t1.eventually sqrtNormIntegralDef]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 core_arithmetic_eq_lem_23628
  have k := M.polynomial_rings_eq_lem_5700 q.2 _ _ _ (M.polynomial_rings_le_lem_176 x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) combinatorics_graph_eq_lem_5482 fun i => Real.exp_pos _)
  refine ⟨_, h5, core_arithmetic_eq_lem_23628, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) e0)
  have u1 := fun i => g2 _ _ (M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) (hb i).2.2)
  have core_arithmetic_eq_lem_20322 := fun i => g2 _ _ (M.cont_mem_lem_20 (F.artin_galois_eq_lem_4852 h1.1) (matrix_linear_eq_zero_lem_1080 P.toSchemesCurvesNs156 (hb i).2.2))
  have IsPolynomialRingsIffPred48 : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (mvpoly_poly_tot_deg_exists_lem_18 i).1 _ (mvpoly_poly_tot_deg_exists_lem_18 i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, core_arithmetic_eq_lem_20322, IsPolynomialRingsIffPred48, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end CombinatoricsGraphNs12
end PureShimura.N.A
namespace PureShimura.N.CoreArithmeticNs3758
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
def ArtinGaloisNs636 (D : PolynomialRingsNs280) (B : ℝ) (Y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : PolynomialRingsNs280} {m : ℕ} {N : Fin m → IsPolynomialRingsEqPred490 D.n ℤ}
theorem tensor_liouville_exists_lem_58 (s2 : MatrixLinearNs2372.CoreArithmeticNs2740) (P : matrixLinearDef_768 D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (IsPolynomialRingsEqPred490 D.n ℝ))
    (χ : IsPolynomialRingsEqPred490 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (rho D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.PolynomialRingsNs6 P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x i, bs.repr x i = (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (matrix_linear_eq_lem_8980 P).1 (matrix_linear_eq_lem_8980 P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.PolynomialRingsNs6 P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, mvpoly_poly_eq_lem_1986, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : artinGaloisDef_1108 ℝ P⁻¹ = submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [mvpoly_poly_eq_lem_1986, e] at h ⊢
    refine (congrFun ((matrix_eq_lem_1592 _ _).trans (congrArg matrix_linear_prop_of_prime_lem_26 (matrix_iff_lem_134 φ _ x).symm)) i).trans ?_
    rw [matrix_linear_prop_of_prime_lem_26, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (artinGaloisDef_1108 ℝ P *ᵥ a) v = a ⬝ᵥ ((artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 y * artinGaloisDef_1108 ℝ P) *ᵥ artinGaloisDef_1108 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [ideal_eq_lem_78, mulVec_mulVec, mul_assoc, (matrix_linear_eq_lem_8980 P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have linear_recurrence_eq_lem_486 := fun v => k (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (artinGaloisDef_1108 ℝ P), (matrix_linear_eq_lem_8980 P).1, one_mulVec] at linear_recurrence_eq_lem_486
  simp only [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (linear_recurrence_eq_lem_486 x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((linear_recurrence_eq_lem_486 v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (artinGaloisDef_1108 ℝ P⁻¹), (matrix_linear_eq_lem_8980 P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem card_prod_eq_lem_8 : CombinatoricsGraphNs324 D := matrixLinearDef_510 artin_galois_eq_lem_2426 core_arithmetic_eq_lem_13940 core_arithmetic_eq_lem_18636 CoreArithmeticNs1438.core_arithmetic_eq_lem_16762
  (MatrixLinearNs1484.core_arithmetic_le_lem_5768 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 (CoreArithmeticNs2508.abelian_heights_le_lem_94 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478) CoreArithmeticNs1438.core_arithmetic_eq_lem_16762)
section
variable {x₀ E w : IsPolynomialRingsEqPred490 D.n ℝ} (M : CombinatoricsGraphNs324 D) (m0 : x₀ ∈ D.X) (T : A.CoreArithmeticNs1322 (polynomial_rings_eq_lem_48 D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.ev w 2)
include hN
theorem tensor_liouville_eq_zero_lem_42 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.matrixLinearDef_184 (hN i) (hN j)
  have b := (matrix_linear_le_lem_2088 M m0 T (hN i) (hN j) (hN k)).1
  rw [matrix_sum_eq_zero_lem_8, matrix_sum_eq_zero_lem_8, matrix_sum_eq_zero_lem_8, ← map_mul, ← map_mul] at b
  rw [matrix_sum_eq_zero_lem_8, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (tac_step_4 : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ArtinGaloisNs636 D B (∑ j, t j • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j))))
include tac_step_4
theorem pos' (ev : IsContSubmoduleExpEqZeroPred) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.SchemesCurvesNs116 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), tac_step_4 _ h⟩
  rw [sum_eq_lem_1310]
  generalize ∑ j, (z j).re • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) = S at a
  generalize ∑ j, (z j).im • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (mvpoly_poly_eq_lem_10 S) *ᵥ mvpoly_poly_eq_lem_10 Y = 0 := (matrix_linear_mem_lem_1208 S Y).trans ((congrArg mvpoly_poly_eq_lem_10 (T.matrixLinearDef_184 a b.1)).trans (map_zero (matrixLinearDef_406 _)))
  have e : D.e2 (mvpoly_poly_eq_lem_10 S + I • mvpoly_poly_eq_lem_10 Y) = D.e2 (mvpoly_poly_eq_lem_10 S) * D.e2 (I • mvpoly_poly_eq_lem_10 Y) := (congrArg matrixLinearDef_1088 (matrix_linear_eq_lem_7480 _ _)).trans (core_arithmetic_eq_lem_11994
    (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, mulVec_smul, c, smul_zero, sum_eq_zero_lem_176]))
    (by simp only [matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, (matrix_linear_le_lem_2088 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, (matrix_linear_le_lem_2088 M m0 T a a b.1).2, smul_zero]))
  have := matrix_linear_iff_lem_826 (g := D.e2 (I • mvpoly_poly_eq_lem_10 Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (matrix_linear_le_lem_2088 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem norm_sum_le_of_compact_lem_2 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (matrix_linear_mem_of_norm_lem_8 : IsInfPlaceExistsPred6) {K : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.SchemesCurvesNs116 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := matrix_linear_mem_of_norm_lem_8 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := tac_step_4 t h x (cp.2 hx)
  rw [core_arithmetic_eq_of_matrix_lem_184] at k
  obtain rfl := (((artinGaloisDef_260 D).2.2 x (cp.2 hx)).2.2.2 _ y ((artinGaloisDef_260 D).1 _ (by
    rw [matrix_linear_eq_zero_lem_1314, smul_pow, pow_three' (ad D.L ℂ _), (matrix_linear_le_lem_2088 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) from
    funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def MatrixLinearNs1262 (D : PolynomialRingsNs280) (w : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ x₀ ∈ D.X, CombinatoricsGraphNs1064.G.CoreArithmeticNs1322 D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.CoreArithmeticNs1322 (polynomial_rings_eq_lem_48 D x₀) x₀ E w
theorem submodule_iff_lem_16 (P : matrixLinearDef_768 D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (IsPolynomialRingsEqPred490 D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.PolynomialRingsNs6 P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) (m : ℕ) (w : Option (Fin m) → IsPolynomialRingsEqPred490 D.n ℝ) (S : Fin m → IsPolynomialRingsEqPred490 D.n ℝ)
      (C : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ MatrixLinearNs1262 D (w none) ∧
      (∀ o, A.ConvexMeasureSitesNs2 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, matrixLinearDef_666 V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → IsPolynomialRingsEqPred490 D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → ArtinGaloisNs636 D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (∑ j, t j • S j)) x y := by
  have M : CombinatoricsGraphNs324 D := card_prod_eq_lem_8
  obtain ⟨φ, R⟩ := IsMvpolyPolyCoeffNeZeroPred (D := D)
  obtain ⟨bs, χ, C, mvpoly_poly_eq_lem_1986, matrix_linear_le_lem_1950, h0, matrix_linear_exists_lem_470⟩ := tensor_liouville_exists_lem_58 MatrixLinearNs2372.combinatorics_graph_eq_lem_5674 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, linear_recurrence_eq_lem_360, mvpolyPolyDef_182, v0, vr, ⟨a, ok, combinatoricsGraphDef_88⟩, hs, tac_step_4, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, matrix_linear_exists_lem_470 y k⟩) R matrix_linear_le_lem_1950
  obtain ⟨p1, p2, -, matrix_linear_le_lem_512⟩ := T.matrix_linear_eq_of_matrix_lem_4 (M.convexMeasureDef_606 x₀ m0) rfl linear_recurrence_eq_lem_360
  choose combinatoricsGraphDef_88 u u1 core_arithmetic_eq_lem_20322 using combinatoricsGraphDef_88
  have e := fun k => matrix_linear_exists_of_submodule_lem_4 (combinatoricsGraphDef_88 k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := MatrixLinearNs444.cone_2 _ r (fun k => artin_galois_le_lem_2234 (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => mvpolyPolyDef_182 u v)
    (le_bot_iff.1 (matrix_linear_iff_lem_238.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.CoreArithmeticNs632 bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)), A.CoreArithmeticNs100 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.submodule_iff_lem_102.trans (forall_congr' fun i => by rw [mvpoly_poly_eq_lem_1986, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨matrix_linear_mem_lem_2604 m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨core_arithmetic_eq_lem_20322 _, (u1 _).ge.trans ((mvpolyPolyDef_182 (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (tac_step_4 x hx _ (A.sum_mem_lem_1728 hY ht)).imp fun y q =>
      ⟨q.1, ((ideal_eq_lem_78 _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, core_arithmetic_eq_lem_20322, _, Y, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ => ⟨x, core_arithmetic_eq_lem_20322, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, h_lt_hyp_1872,
        a3 Y ((e _).ge u4.1) ▸ h_eq_hyp_2792⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact matrix_linear_le_lem_512 v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end PureShimura.N.CoreArithmeticNs3758
namespace PureShimura.CombinatoricsGraphNs1064.G
open Matrix Filter Topology PureShimura.L NormedSpace
theorem sum_lt_lem_40 {D : PolynomialRingsNs280} {x h : IsPolynomialRingsEqPred490 D.n ℝ} (t : CoreArithmeticNs1322 D.L x h) {X : IsPolynomialRingsEqPred490 D.n ℚ} (hX : matrix_linear_prop_of_prime_lem_26 X ∈ submoduleDef_176 D.L h)
    (e : ∀ u ∈ ConvexMeasureNs1494 D.L h 1, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 X) *ᵥ u = u) : ∃ π : Fin 5 → CoreArithmeticNs1920 D.n ℚ,
    (∀ E : Fin 5 → CoreArithmeticNs1920 D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 X) * E i = (polynomial_rings_dvd_of_mvpoly_poly_lem i : ℝ) • E i) ↔ E = fun i => submoduleMatrixMatrixDef_2 (π i)) ∧
    (∀ u, matrix_linear_prop_of_prime_lem_26 u ∈ ConvexMeasureNs1494 D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.MatrixLinearNs62 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, zmodDef_180⟩ := t.val_lt_lem_128 hX e
  have h_step_hyp_1498 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (hg.matrix_linear_nonempty_lem_12 eg hx).2 (matrix_linear_eq_lem_4694 (h := matrix_linear_prop_of_prime_lem_26 X) (hg.matrix_linear_nonempty_lem_12 eg hx) (by
    rw [zmodDef_180, hg.matrixDef_210 eg, mulVec_mulVec, mul_assoc, h_step_hyp_1498, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = polynomial_rings_dvd_of_mvpoly_poly_lem i := fun s m => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := c.norm_le_of_matrix_abs_lem_2 s m
    have h2 := (hg.core_arithmetic_eq_lem_90 eg).matrix_linear_le_of_matrix_lem_2 (matrix_linear_prop_of_prime_lem_26 X) v
    rw [core_arithmetic_eq_lem_15176, mulVec_smul, zmodDef_180, mulVec_mulVec h, h_step_hyp_1498, one_mulVec] at h2
    exact t.coreArithmeticDef_22 (coeff_iff_lem_68.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (polynomial_rings_dvd_of_mvpoly_poly_lem i) • c.E (polynomial_rings_dvd_of_mvpoly_poly_lem i) := fun f =>
    (c.ext f (∑ i, f (polynomial_rings_dvd_of_mvpoly_poly_lem i) • fun x : ℝ => if x = polynomial_rings_dvd_of_mvpoly_poly_lem i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [core_arithmetic_eq_lem_19316.eq_iff]).trans (by simp only [map_sum, map_smul, MatrixLinearNs1762.E])
  let ι : CoreArithmeticNs1920 D.n ℚ →+* CoreArithmeticNs1920 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have matrix_linear_le_lem_2338 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (polynomial_rings_dvd_of_mvpoly_poly_lem i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((polynomial_rings_dvd_of_mvpoly_poly_lem i - polynomial_rings_dvd_of_mvpoly_poly_lem j)⁻¹ : ℚ) : ℝ) • (id - (polynomial_rings_dvd_of_mvpoly_poly_lem j : ℝ) • 1)) fun j _ =>
        ⟨(polynomial_rings_dvd_of_mvpoly_poly_lem i - polynomial_rings_dvd_of_mvpoly_poly_lem j)⁻¹ • (ad D.L ℚ X - polynomial_rings_dvd_of_mvpoly_poly_lem j • 1), by
          show _ = c.F _
          rw [matrix_linear_le_lem_2338, map_sub, matrix_linear_le_lem_2338, map_one, map_smul, map_sub, map_smul, map_one, c.id, matrix_eq_lem_2154]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (polynomial_rings_dvd_of_mvpoly_poly_lem i : ℝ) - polynomial_rings_dvd_of_mvpoly_poly_lem j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (core_arithmetic_eq_lem_19316.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (core_arithmetic_eq_lem_19316.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 X) *ᵥ E j *ᵥ v = (polynomial_rings_dvd_of_mvpoly_poly_lem j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (polynomial_rings_dvd_of_mvpoly_poly_lem i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show submoduleMatrixMatrixDef_2 (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.matrix_linear_eq_zero_lem_204 (k j) (Rat.cast_injective.ne (core_arithmetic_eq_lem_19316.ne n))) (by simp), c.matrix_linear_eq_zero_lem_1474 (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show submoduleMatrixMatrixDef_2 (π i) = _ from hπ i, c.matrix_linear_lt_lem_158]
  · have := c.matrix_linear_eq_zero_lem_1474 (a := polynomial_rings_dvd_of_mvpoly_poly_lem 4) ((e _ ha).trans (by rw [show polynomial_rings_dvd_of_mvpoly_poly_lem 4 = 1 by norm_num [polynomial_rings_dvd_of_mvpoly_poly_lem], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from matrix_eq_lem_1592 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, MatrixLinearNs1762.E, MatrixLinearNs1762.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, core_arithmetic_eq_lem_19316.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := det_mem_lem_16 D ((-2 * Real.log s) • matrix_linear_prop_of_prime_lem_26 X)
  rw [matrix_linear_eq_zero_lem_1314, show (-2 * Real.log s) • ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matrix_linear_le_lem_2338, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [polynomial_rings_dvd_of_mvpoly_poly_lem, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (matrix_linear_prop_of_prime_lem_26 z)
    rw [show ι α *ᵥ _ = _ from matrix_eq_lem_1592 _ _, matrix_eq_lem_2154, matrix_eq_lem_2154] at this
    rw [map_mul, map_mul]
    exact this

end PureShimura.CombinatoricsGraphNs1064.G
