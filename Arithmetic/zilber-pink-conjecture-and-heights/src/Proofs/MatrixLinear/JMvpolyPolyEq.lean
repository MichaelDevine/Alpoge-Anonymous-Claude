import Proofs.PolynomialRings.JPolynomialRingsEqPart2
import Proofs.MatrixLinear.OptimalSubvarietiesSumLeCard

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.N.CoreArithmeticNs322 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622 MixedShimura.N Metric MvPolynomial
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142)
open OptimalSubvarieties (zmodDef_96 convex_measure_eq_lem_4402)
open PureShimura.N.PolynomialRingsNs328 (IsConvexMeasureExistsPred2 witt_eq_of_prime_lem_20)
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {α α' β : Type}

def mvpoly_poly_eq_lem_1986 (T : ArtinGaloisNs1088 (g + g + (r + r))) : ArtinGaloisNs1088 (g + r) := T.submatrix (convex_measure_eq_lem_4402 g r g r ∘ .inl) (convex_measure_eq_lem_4402 g r g r ∘ .inl)
def polynomial_rings_eq_lem_4406 (T : ArtinGaloisNs1088 (g + g + (r + r))) : ArtinGaloisNs1088 (g + r) := T.submatrix (convex_measure_eq_lem_4402 g r g r ∘ .inr) (convex_measure_eq_lem_4402 g r g r ∘ .inr)
theorem matrix_linear_eq_lem_5382 (s T : ArtinGaloisNs1088 (g + r)) : mvpoly_poly_eq_lem_1986 (zmodDef_96 s T) = s := by ext i j; simp [zmodDef_96, mvpoly_poly_eq_lem_1986]
theorem matrix_linear_eq_lem_12758 (s T : ArtinGaloisNs1088 (g + r)) : polynomial_rings_eq_lem_4406 (zmodDef_96 s T) = T := by ext i j; simp [zmodDef_96, polynomial_rings_eq_lem_4406]
def matrixLinearDef_1150 : (ArtinGaloisNs1088 (g + r) × ArtinGaloisNs1088 (g + r)) →ₗ[ℂ] ArtinGaloisNs1088 (g + g + (r + r)) where
  toFun p := zmodDef_96 p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g r g r).surjective j <;> simp [zmodDef_96]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g r g r).surjective j <;> simp [zmodDef_96]
open Classical in
def coreArithmeticDef_2648 (θ : ArtinGaloisNs1088 (g + r) → α → ℂ) (T : ArtinGaloisNs1088 (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = zmodDef_96 (mvpoly_poly_eq_lem_1986 T) (polynomial_rings_eq_lem_4406 T) then 0 else 1) fun i => θ (mvpoly_poly_eq_lem_1986 T) i.1 * θ (polynomial_rings_eq_lem_4406 T) i.2
theorem abs_exists_lem_510 {θ : ArtinGaloisNs1088 (g + r) → α → ℂ} {𝔊 h_step_hyp_57518} (h : abelianHeightsDef_240 θ 𝔊) (h' : abelianHeightsDef_240 θ h_step_hyp_57518) : abelianHeightsDef_240 (coreArithmeticDef_2648 θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ h_step_hyp_57518, T = zmodDef_96 s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', h_step_hyp_55408, h_step_hyp_30212, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, matrixLinearDef_1150 ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), sum_mem_of_mvpoly_poly_lem_16 (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ h_step_hyp_55408,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_step_hyp_30212}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.IsMatrixSumEqPred2 _) transpose_zero (h'.IsMatrixSumEqPred2 _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (core_arithmetic_mem_lem_588 _ h.matrix_linear_eq_lem_6810 (fun _ m => m.1) q m i.1) (core_arithmetic_mem_lem_588 _ h'.matrix_linear_eq_lem_6810 (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change zmodDef_96 (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g r g r).surjective j <;>
      simp only [zmodDef_96, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := matrix_linear_eq_lem_12146 e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(core_arithmetic_eq_lem_20322 j).1, (core_arithmetic_eq_lem_20322 j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change coreArithmeticDef_2648 θ (zmodDef_96 (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [coreArithmeticDef_2648, matrix_linear_eq_lem_5382, matrix_linear_eq_lem_12758, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ zmodDef_96 (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e)
include q
theorem matrix_linear_eq_lem_4070 {a b x y x' y'} (u : IsTensorLiouvilleMemPred2 E (matrixLinearDef_962 ℂ e (a, b)) (tendstoDef_18 e x x') (tendstoDef_18 e y y')) : IsTensorLiouvilleMemPred2 D a x y ∧ IsTensorLiouvilleMemPred2 D' b x' y' := by
  have v := u.2
  rw [core_arithmetic_eq_lem_17730 q, core_arithmetic_eq_lem_12130, core_arithmetic_eq_lem_12130, inj_lt_lem_12, core_arithmetic_eq_lem_4378, inj_lt_lem_12, core_arithmetic_iff_lem_662] at v
  exact ⟨⟨((core_arithmetic_iff_lem_788 q _ _).1 u.1).1, v.1⟩, ((core_arithmetic_iff_lem_788 q _ _).1 u.1).2, v.2⟩
theorem abs_exists_lem_276 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) {θ : IsPolynomialRingsEqPred490 D.n ℝ → α → ℂ} {θ' : IsPolynomialRingsEqPred490 D'.n ℝ → α' → ℂ} {𝔊 h_step_hyp_57518} (h : ArtinGaloisNs78 θ 𝔊) (h' : ArtinGaloisNs78 θ' h_step_hyp_57518) :
    ArtinGaloisNs78 (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ h_step_hyp_57518, y = tendstoDef_18 e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', h_step_hyp_30212, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (core_arithmetic_iff_lem_788 q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => core_arithmetic_eq_lem_21202 q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have combinatorics_graph_eq_lem_5482 := fun ζ m ζ' m' => witt_eq_of_prime_lem_20 artinGaloisDef_260 m0 (core_arithmetic_eq_lem_23618 q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, tendstoDef_18 e x₀ x₁, fun ζ => matrixLinearDef_962 ℂ e (G (f ζ), G' (f' ζ)), coreArithmeticDef_2656 ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    sum_mem_of_mvpoly_poly_lem_16 (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_step_hyp_30212}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => core_arithmetic_prop_lem_2150 (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => core_arithmetic_eq_lem_15232 (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => core_arithmetic_eq_lem_23618 q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (core_arithmetic_mem_lem_588 _ h.matrix_linear_eq_lem_6810 (fun _ m => m.1) q m i.1)
        (core_arithmetic_mem_lem_588 _ h'.matrix_linear_eq_lem_6810 (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (tendstoDef_18 _ (Z (f t)) (Z' (f' t))) * _
    rw [core_arithmetic_mem_lem_314 q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [combinatorics_graph_eq_lem_5482 _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans mvpoly_poly_eq_lem_1986⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans polynomial_rings_eq_lem_4406⟩,
      Sum.rec (fun k => (core_arithmetic_eq_lem_20322 k).trans mvpoly_poly_eq_lem_1986) fun k => (v2 k).trans polynomial_rings_eq_lem_4406, ?_, t _ m.1 _ m.2⟩
    change ‖tendstoDef_18 e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • mvpoly_poly_eq_lem_10 (tendstoDef_18 e _ _)‖ ≤ b
    rw [core_arithmetic_eq_lem_12130, core_arithmetic_eq_lem_16358, core_arithmetic_eq_lem_11070]
    exact (pi_norm_le_iff_of_nonneg matrix_linear_eq_lem_4104).2 (core_arithmetic_prop_lem_2150 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (wittMvpolyPolyDef_84.trans mvpoly_poly_eq_lem_1986))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans polynomial_rings_eq_lem_4406))
  · rw [combinatorics_graph_eq_lem_5482 _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (matrix_linear_eq_lem_4070 q w).1)) (congrFun (v.1 (matrix_linear_eq_lem_4070 q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := core_arithmetic_iff_lem_196 e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (matrix_linear_eq_lem_4070 q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (matrix_linear_eq_lem_4070 q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [MatrixLinearNs806.artin_galois_exists_lem_240, core_arithmetic_eq_lem_6668, core_arithmetic_exists_lem_1236, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact combinatorics_graph_eq_lem_5482 _ z _ z'⟩
end

def CoreArithmeticNs3552 (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ ConvexMeasureNs1540 (l p) p ∧ MatrixLinearNs466 (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ submoduleAbsDef (l p') p' ∧ ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, ArtinGaloisNs1668 k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef k p) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (k ⊓ l p') p) fun t => diff_deriv_eq_lem (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem CoreArithmeticNs3552.SchemesCurvesNs32 {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, CoreArithmeticNs3552 Θ β δ ε (𝔊 i)) {h_step_hyp_57518 : Set (B.P r)}
    (hc : ∀ p ∈ h_step_hyp_57518, ∃ i, p ∈ 𝔊 i) : CoreArithmeticNs3552 Θ β δ ε h_step_hyp_57518 := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := OptimalSubvarieties.N.sum_le_of_card_lem_18 C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def ConvexMeasureNs1340 (PP : Finset (matrixLinearDef_768 B.D.n)) (c : ℝ) (p : B.P r) : Prop := OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c p.1 ∧ ∃ P ∈ PP, B.D.PolynomialRingsNs6 P c p.2
variable {B₂ : CoreArithmeticNs3622 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def combinatoricsGraphDef_306 (s p : B.P r) : B₂.P (r + r) := (zmodDef_96 s.1 p.1, MatrixLinearNs806.card_abs_prod_le_lem e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem matrix_linear_prop_lem_2426 (matrix_linear_eq_lem_1456 : IsCoreArithmeticExistsPred430) (cn : IsMvpolyPolyCardExistsPred24) {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    CoreArithmeticNs3552 (r := r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) β δ ε {p | ConvexMeasureNs1340 PP c p} := by
  choose c' F u v w using fun P => matrix_linear_eq_lem_1456 g r B P c hc
  have := fun P => (v P).to_subtype
  exact CoreArithmeticNs3552.SchemesCurvesNs32 (fun i : Σ P : PP, F P => show CoreArithmeticNs3552 _ _ _ _ {p | PolynomialRingsNs6 i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 sqrtNormIntegralDef
theorem abs_mem_lem_204 {𝔊} (h : CoreArithmeticNs684 Θ 𝔊) (P : matrixLinearDef_768 B.E.n) : CoreArithmeticNs3552 Θ β δ ε {p ∈ 𝔊 | OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c p.1 ∧ B.E.PolynomialRingsNs6 P c (B.IsMatrixLinearLePred p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := matrix_linear_exists_lem_1354 (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)), OptimalSubvarieties.finrankSubmoduleDef_2 U T < m ∧ OptimalSubvarieties.finrankSubmoduleDef_8 U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := MatrixLinearNs2450.SchemesCurvesNs32 (fun i : Fin m × Fin m => card_le_of_mvpoly_poly_lem_20 (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (h_step_hyp_57518 := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, matrix_linear_le_lem_238, rfl, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, core_arithmetic_eq_lem_20322, hd N _ p n1 u1.2.1 u1.2.2 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := matrix_linear_mem_lem_2132 a b l1 sqrtNormIntegralDef r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864 prop_fld_2136 fun t m => (prop_fld_1418 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, matrix_linear_le_lem_238, rfl,
    fun t m => (prop_fld_1418 t m).1, t2⟩
theorem abs_exists_lem_314 (matrix_linear_eq_lem_1456 : IsCoreArithmeticExistsPred430) (matrix_linear_eq_lem_976 : IsCoreArithmeticExistsPred226) (q : MatrixLinearNs806.MatrixLinearStruct24 e) {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    CoreArithmeticNs3552 (artin_galois_exists_lem_240 (coreArithmeticDef_2648 (OptimalSubvarieties.co M)) (MatrixLinearNs806.artin_galois_exists_lem_240 e θ θ)) β δ ε {z | ∃ s p : B.P r, ConvexMeasureNs1340 PP c s ∧ ConvexMeasureNs1340 PP c p ∧ z = combinatoricsGraphDef_306 e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := matrixLinearDef_8 (g := g) (r := r) a.G.artin_galois_eq_lem_7100 a.G.sum_eq_of_diff_lem hM hc
  choose n' i' h_step_hyp_57518 coreArithmeticDef_2204 artin_galois_eq_lem_10278 using ComplexAnalyticStruct18 b.aut b.abelian_heights_le_lem_94 hM b.slice b.IsMvpolyPolyCardExistsPred10 b.artin_galois_eq_lem_4962 h3 hθ
  choose 𝒞 s1 s2 using fun P => b.mvpoly_poly_ne_zero_of_finrank_compact_lem B.D P c hc
  choose Q c' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun P P' => matrix_linear_eq_lem_976 _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => matrix_linear_eq_lem_1456 _ (r + r) B₂ (Q P P') _ (lt_min hc (witt_subspace_eq_lem_336 P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine CoreArithmeticNs3552.SchemesCurvesNs32 (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    abs_mem_lem_204 a b l1 sqrtNormIntegralDef (u i.2.1.1 i.2.1.2) hε (core_arithmetic_eq_lem_224 b.aut b.abelian_heights_le_lem_94 (abs_exists_lem_510 (g1 i.1.1) (g1 i.1.2))
      (abs_exists_lem_276 q b.aut (coreArithmeticDef_2204 _ i.2.2.1.1.2) (coreArithmeticDef_2204 _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, core_arithmetic_eq_lem_20322⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, wittMvpolyPolyDef_84, u4⟩, d', h_lt_hyp_1872, h_eq_hyp_2792⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, h_le_hyp_13770⟩, j', h_step_hyp_22606⟩ := And.intro (artin_galois_eq_lem_10278 d _ u4) (artin_galois_eq_lem_10278 d' _ h_eq_hyp_2792)
  have m₂ := ((a.l.val_fld_366 g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := core_arithmetic_exists_lem_182 P P' _ _ t t'
  have c0 := lt_min hc (witt_subspace_eq_lem_336 P P')
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := w P P' (combinatoricsGraphDef_306 e s p) ⟨m₂.1, (a.G.f.val_fld_578 _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.val_fld_214 _ Unit _ _ χ (witt_subspace_eq_lem_336 P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, wittMvpolyPolyDef_84⟩, j⟩, ⟨⟨d', h_lt_hyp_1872⟩, j'⟩), ⟨o, matrix_linear_le_lem_2040⟩⟩), ⟨⟨_, u1, _, core_arithmetic_eq_lem_20322, rfl⟩, ⟨_, h_le_hyp_13770, _, h_step_hyp_22606, rfl⟩, m₂⟩, polynomial_rings_le_lem_1078.1, polynomial_rings_le_lem_1078.2.2⟩
end MixedShimura.J
