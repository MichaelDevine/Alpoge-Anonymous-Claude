import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.CoreArithmetic.NArtinGaloisStruct252
import Proofs.PolynomialRings.NMatrixLinearNs2450
import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.N.CoreArithmeticNs322 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 absDef_314)
open MatrixLinearNs2372.Count2 (polynomial_rings_eq_lem_5644)
open PureShimura.N.PolynomialRingsNs328 (polynomialRingsDef_854 IsConvexMeasureExistsPred2)

section
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e) {a : CoreArithmeticNs1920 D.n ℂ} {b : CoreArithmeticNs1920 D'.n ℂ}
theorem core_arithmetic_eq_lem_15232 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → CoreArithmeticNs1920 D.n ℂ} {b : X → CoreArithmeticNs1920 D'.n ℂ} (u : PolynomialRingsRingNs 𝓡 a) (v : PolynomialRingsRingNs 𝓡 b) :
    PolynomialRingsRingNs 𝓡 fun x => matrixLinearDef_962 ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [core_arithmetic_eq_lem_25100]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem core_arithmetic_prop_lem_2150 {α : Type} {x : IsPolynomialRingsEqPred490 D.n α} {x' : IsPolynomialRingsEqPred490 D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (tendstoDef_18 e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [core_arithmetic_eq_lem_24196]
  exacts [u i, v i]
include h
theorem core_arithmetic_eq_lem_23618 (u : MatrixLinearNs34 D a) (v : MatrixLinearNs34 D' b) : MatrixLinearNs34 E (matrixLinearDef_962 ℂ e (a, b)) := ⟨by rw [det_eq_zero_lem_10]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := core_arithmetic_iff_lem_196 e z
  rw [inj_lt_lem_12, core_arithmetic_eq_lem_2720 h, core_arithmetic_eq_lem_2720 h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem core_arithmetic_eq_lem_21202 {x y x' y'} (u : IsTensorLiouvilleMemPred2 D a x y) (v : IsTensorLiouvilleMemPred2 D' b x' y') : IsTensorLiouvilleMemPred2 E (matrixLinearDef_962 ℂ e (a, b)) (tendstoDef_18 e x x') (tendstoDef_18 e y y') :=
  ⟨(core_arithmetic_iff_lem_788 h _ _).2 ⟨u.1, v.1⟩, by rw [core_arithmetic_eq_lem_17730 h, core_arithmetic_eq_lem_12130, core_arithmetic_eq_lem_12130, inj_lt_lem_12, core_arithmetic_eq_lem_4378, inj_lt_lem_12, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : CoreArithmeticNs3622 g} {α α' κ κ' : Type}
def coreArithmeticDef_2468 : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] ArtinGaloisNs1088 g := ⟨⟨OptimalSubvarieties.tau_2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def IsSumLtPred24 {G : ℕ} : ArtinGaloisNs1088 G →ₗ[ℂ] OptimalSubvarieties.EuclideanPlaneR2 G → ℂ := ⟨⟨OptimalSubvarieties.matrix_linear_eq_lem_166, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sum_mem_of_mvpoly_poly_lem_16 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem matrix_linear_mem_lem_328 {x : B.P r} (h : x ∈ B.X r) : B.IsMatrixLinearLePred x ∈ B.E.X := (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.1 h.1.2, h.2⟩

structure IsAbsExistsPred250 (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r)) (z₀ : IsPolynomialRingsEqPred490 B.E.n ℝ)
    (G : (Fin K → ℂ) → CoreArithmeticNs1920 B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (ArtinGaloisNs2926 : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, IsPolynomialRingsMemPred8 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ IsMvpolyPolyNeZeroPred28 Z ∧ IsMvpolyPolyNeZeroPred28 A
  pm : ∀ (σ : Type) ζ, MatrixLinearNs2564 (polynomialRingsDef_854 σ) ζ → PolynomialRingsRingNs (polynomialRingsDef_854 σ) (fun x => G (ζ x)) ∧ ArtinGaloisNs40 (polynomialRingsDef_854 σ) fun x => ArtinGaloisNs2926 (ζ x)
  aut : ∀ ζ, MatrixLinearNs34 B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (ArtinGaloisNs2926 ζ → ArtinGaloisNs2926 (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • mvpoly_poly_eq_lem_10 (B.IsMatrixLinearLePred (X ζ))‖ ≤ c ∧ ArtinGaloisNs2926 ζ
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => diff_deriv_eq_lem (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ IsTensorLiouvilleMemPred2 B.E (G (ζ s)) z₀ (B.IsMatrixLinearLePred (X (ζ s))) ∧ ConvexMeasureNs1122 (F (polynomial_rings_eq_lem_5644 (ζ s))) (Θ (X (ζ s))) ∧
      (ArtinGaloisNs2926 (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  matrix_linear_eq_lem_6810 : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), MatrixLinearNs2564 (coreArithmeticDef_1116 q) F
def CoreArithmeticNs684 (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A ArtinGaloisNs2926 𝔉 c F,
  IsAbsExistsPred250 (K := K) (κ := κ) Θ X Λ z₀ G Z A ArtinGaloisNs2926 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem core_arithmetic_mem_lem_588 {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {h_step_hyp_30212 : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' h_step_hyp_30212), MatrixLinearNs2564 (coreArithmeticDef_1116 q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ h_step_hyp_30212) : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉),
      MatrixLinearNs2564 (coreArithmeticDef_1116 q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => core_arithmetic_iff_lem_476.1 fun j => core_arithmetic_iff_lem_476.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem core_arithmetic_eq_lem_224 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (abelian_heights_le_lem_94 : N.IsAbsExistsPred366) {θ : ArtinGaloisNs1088 (g + r) → α → ℂ} {θ' : IsPolynomialRingsEqPred490 B.D.n ℝ → α' → ℂ} {𝔊 h_step_hyp_57518} (h : abelianHeightsDef_240 θ 𝔊) (h' : ArtinGaloisNs78 θ' h_step_hyp_57518)
    {c₁ : ℝ} (hc : 0 < c₁) : CoreArithmeticNs684 (artin_galois_exists_lem_240 θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ h_step_hyp_57518 ∧ OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', h_step_hyp_30212, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := nu_2 B.sum_prod_eq_lem_184
  obtain ⟨C, hC⟩ := ν.IsMvpolyPolyCardExistsPred10 c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.sum_prod_eq_lem_184.2.2.2.2.1.2.2 (PolynomialRingsNs328.sumDef_200 (D := B.CoreArithmeticNs3580))
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), IsConvexMeasureExistsPred2 (G (f' ζ)) x₀), Λ ∘ₗ f, tendstoDef_18 B.e (B.π τ₀) x₀,
    fun ζ => matrixLinearDef_962 ℂ B.e (B.CoreArithmeticNs3580.e2 (n (coreArithmeticDef_2468 (Λ (f ζ)) - τ₀)), G (f' ζ)), coreArithmeticDef_2656 ℂ B.e ∘ₗ (n ∘ₗ coreArithmeticDef_2468 ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    sum_mem_of_mvpoly_poly_lem_16 (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_step_hyp_30212 ∧ OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(core_arithmetic_iff_lem_788 B.card_prod_le_lem_40 _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => core_arithmetic_prop_lem_2150 (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.IsMatrixSumEqPred2 _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨core_arithmetic_eq_lem_15232 (MatrixLinearNs2564.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (polynomial_rings_mem_lem_50 p (A ∘ₗ f) k) (MatrixLinearNs2564.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => core_arithmetic_eq_lem_23618 B.card_prod_le_lem_40 ((artinGaloisDef_260 _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (core_arithmetic_mem_lem_588 _ h.matrix_linear_eq_lem_6810 (fun _ m => m.1) q m i.1)
        (core_arithmetic_mem_lem_588 _ h'.matrix_linear_eq_lem_6810 (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (polynomial_rings_mem_lem_50 p (n ∘ₗ coreArithmeticDef_2468 ∘ₗ Λ ∘ₗ f) k) (MatrixLinearNs2564.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (tendstoDef_18 B.e (n (coreArithmeticDef_2468 (Λ (f t)))) (Z (f' t))) * _
    rw [core_arithmetic_mem_lem_314 B.card_prod_le_lem_40, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (coreArithmeticDef_2468 _), add_sub_assoc]
  · obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(core_arithmetic_eq_lem_20322 j).1, (core_arithmetic_eq_lem_20322 j).2.trans mvpoly_poly_eq_lem_1986⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans polynomial_rings_eq_lem_4406⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans polynomial_rings_exists_lem_690) fun k => (v2 k).trans polynomial_rings_eq_lem_4406, ?_, u1⟩
    change ‖tendstoDef_18 B.e (n (coreArithmeticDef_2468 (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • mvpoly_poly_eq_lem_10 (tendstoDef_18 B.e _ _)‖ ≤ b
    rw [core_arithmetic_eq_lem_12130, core_arithmetic_eq_lem_16358, core_arithmetic_eq_lem_11070]
    exact (pi_norm_le_iff_of_nonneg matrix_linear_eq_lem_4104).2 (core_arithmetic_prop_lem_2150 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans polynomial_rings_eq_lem_3516))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans polynomial_rings_eq_lem_4406))
  · have p := core_arithmetic_iff_lem_476.2 a
    have p1 := polynomial_rings_mem_lem_50 p (IsSumLtPred24 ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := PolynomialRingsNs328.abs_ne_zero_of_mvpoly_poly_lem_22 artinGaloisDef_260 h'.mem abelian_heights_le_lem_94 (h'.pm _ _ _ (polynomial_rings_mem_lem_50 p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨core_arithmetic_iff_lem_476.1 (Sum.rec p1 (core_arithmetic_iff_lem_476.2 d1)), ?_⟩
    filter_upwards [d2, (core_arithmetic_iff_lem_476.1 (polynomial_rings_mem_lem_50 p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330
    have matrix_eq_zero_lem_198 : OptimalSubvarieties.tau_2 (Λ (f (ζ t))) ∈ absDef_314 g := ⟨(h.IsMatrixSumEqPred2 _).submatrix _, MatrixLinearNs2372.Count2.matrix_linear_prop_of_matrix_norm_lem_2 (mul_pos hc hc) (matrix_linear_eq_lem_5254 hc m.2.2.2.1)
      ((h.IsMatrixSumEqPred2 _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (combinatorics_graph_eq_lem_3330 (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := core_arithmetic_le_lem_3474.2 _ d3
    refine ⟨⟨⟨h.IsMatrixSumEqPred2 _, matrix_eq_zero_lem_198⟩, d3.1⟩, core_arithmetic_eq_lem_21202 B.card_prod_le_lem_40 (ν.tr _ t₀ _ matrix_eq_zero_lem_198) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (core_arithmetic_le_lem_3474.1 ?_)))⟩
    · rw [artin_galois_exists_lem_240, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show IsConvexMeasureExistsPred2 _ _ = IsConvexMeasureExistsPred2 _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end MixedShimura.N
