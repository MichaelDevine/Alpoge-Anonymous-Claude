import Proofs.MatrixLinear.MatrixLinearNs2538ConvexMeasureNs1330
import Proofs.PolynomialRings.MatrixLinearNs1610PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2538
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 Module
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24)
variable {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} {y : IsPolynomialRingsEqPred490 D'.n ℝ} {G : MatrixLinearNs1520 E.n}

variable (e) in
def IsSubmoduleAbsExistsPred2 (G : MatrixLinearNs1520 E.n) : MatrixLinearNs1520 D.n := (G.comap (coreArithmeticDef_2656 ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def tensorKronecker (G : MatrixLinearNs1520 E.n) : MatrixLinearNs1520 D'.n := (G.comap (coreArithmeticDef_2656 ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem artin_galois_iff_lem_76 {a} : a ∈ IsSubmoduleAbsExistsPred2 e G ↔ ∃ b, tendstoDef_18 e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem abs_sum_iff_lem_2 {b} : b ∈ tensorKronecker e G ↔ tendstoDef_18 e 0 b ∈ G := Iff.rfl
theorem matrix_linear_iff_lem_416 (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ tendstoDef_18 e x y = tendstoDef_18 e (φ ∘ x) (φ ∘ y) := core_arithmetic_eq_lem_16482 x y φ
theorem matrix_linear_iff_lem_264 : y ∈ matrixLinearDef_666 (tensorKronecker e G) ↔ tendstoDef_18 e 0 y ∈ matrixLinearDef_666 G := by
  simp only [L.matrix_linear_iff_lem_1258, matrix_linear_iff_lem_416, abs_sum_iff_lem_2]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem matrix_linear_iff_lem_256 : x ∈ matrixLinearDef_666 (IsSubmoduleAbsExistsPred2 e G) ↔ ∃ y, tendstoDef_18 e x y ∈ matrixLinearDef_666 G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.matrix_linear_iff_lem_1258.2 fun φ => artin_galois_iff_lem_76.2 ⟨_, matrix_linear_iff_lem_416 φ ▸ L.matrix_linear_iff_lem_1258.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.submodule_iff_lem_198 (W := ((matrixLinearDef_666 G).comap (coreArithmeticDef_2656 ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := artin_galois_iff_lem_76.1 u; ⟨(matrix_linear_prop_of_prime_lem_26 a, matrix_linear_prop_of_prime_lem_26 b), (congrArg (· ∈ matrixLinearDef_666 G) (core_arithmetic_eq_lem_21598 a b)).mp (L.submodule_iff_lem_144 u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def idealIdealDef (x : IsPolynomialRingsEqPred490 D.n ℝ) (W : Set (IsPolynomialRingsEqPred490 E.n ℝ)) : Set (IsPolynomialRingsEqPred490 D'.n ℝ) := {y | tendstoDef_18 e x y ∈ W}
variable (e) in
def artin_galois_eq_lem_2998 (Z : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (V : Set (IsPolynomialRingsEqPred490 D'.n ℝ)) : Set (IsPolynomialRingsEqPred490 E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = tendstoDef_18 e x y}
theorem polynomial_rings_mem_lem_214 {Z V} : tendstoDef_18 e x y ∈ artin_galois_eq_lem_2998 e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def matrixLinearDef_174 : matrixLinearDef_768 D.n × matrixLinearDef_768 D'.n →* matrixLinearDef_768 E.n :=
  MonoidHom.mk' (fun p => mvpoly_poly_eq_lem_28 e p.1 p.2) fun p q => Units.ext (map_mul (matrixLinearDef_962 ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def IsMatrixLinearIffPred64 (Γ : Subgroup (matrixLinearDef_768 D.n)) (Γ' : Subgroup (matrixLinearDef_768 D'.n)) (Δ : Subgroup (matrixLinearDef_768 E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = mvpoly_poly_eq_lem_28 e α β

variable (h : MatrixLinearStruct24 e)
include h
theorem matrix_linear_eq_lem_7956 (a : E.ConvexMeasureNs1540 G (tendstoDef_18 e x y)) : D.ConvexMeasureNs1540 (IsSubmoduleAbsExistsPred2 e G) x :=
  ⟨((core_arithmetic_iff_lem_788 h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := artin_galois_iff_lem_76.1 u; let ⟨_, v⟩ := artin_galois_iff_lem_76.1 v
    artin_galois_iff_lem_76.2 ⟨_, (congrArg (· ∈ G) (core_arithmetic_eq_lem_24304 h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, matrix_linear_iff_lem_256.2 ⟨y, a.2.2⟩⟩
theorem matrix_linear_eq_lem_9980 (a : E.ConvexMeasureNs1540 G (tendstoDef_18 e x y)) : D'.ArtinGaloisNs1668 (tensorKronecker e G) y ∧ idealIdealDef e x (E.submoduleAbsDef G (tendstoDef_18 e x y)) = D'.submoduleAbsDef (tensorKronecker e G) y := by
  obtain ⟨b, c⟩ := (core_arithmetic_iff_lem_788 h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => matrix_linear_iff_lem_264.2 ?_⟩, Set.ext fun t => and_congr ((core_arithmetic_iff_lem_788 h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (abs_sum_iff_lem_2.1 u) _ (abs_sum_iff_lem_2.1 v)
    rwa [core_arithmetic_eq_lem_24304 h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.matrix_linear_iff_lem_510 a.2.1 _ a.2.2 _ (matrix_linear_iff_lem_264.1 (L.submodule_iff_lem_144 u))
    rwa [core_arithmetic_eq_lem_24304 h, mulVec_zero] at this
  · rw [core_arithmetic_eq_lem_4378, sub_self, matrix_linear_iff_lem_264]
theorem matrix_linear_iff_lem_356 {a b} : tendstoDef_18 e a b ∈ E.pp (tendstoDef_18 e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨tendstoDef_18 e s t, u ▸ v ▸ core_arithmetic_eq_lem_24304 h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := core_arithmetic_iff_lem_196 e z
  obtain ⟨u, v⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 ((core_arithmetic_eq_lem_24304 h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem matrix_linear_eq_lem_12734 (a : E.ConvexMeasureNs1540 G (tendstoDef_18 e x y)) : E.finrankDef_12 G (tendstoDef_18 e x y) = D.finrankDef_12 (IsSubmoduleAbsExistsPred2 e G) x + D'.finrankDef_12 (tensorKronecker e G) y := by
  let Q := (matrixLinearDef_666 G ⊓ E.pp (tendstoDef_18 e x y)).comap (coreArithmeticDef_2656 ℝ e)
  have q : finrank ℝ ↥(matrixLinearDef_666 G ⊓ E.pp (tendstoDef_18 e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := coreArithmeticDef_2656 ℝ e) (fun z => let ⟨s, t, k⟩ := core_arithmetic_iff_lem_196 e z; ⟨(s, t), k.symm⟩)
      (matrixLinearDef_666 G ⊓ E.pp (tendstoDef_18 e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((core_arithmetic_iff_lem_662 _ _ _ _).1 k).1 ((core_arithmetic_iff_lem_662 _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = matrixLinearDef_666 (IsSubmoduleAbsExistsPred2 e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨matrix_linear_iff_lem_256.2 ⟨_, u.1⟩, ((matrix_linear_iff_lem_356 h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := matrix_linear_iff_lem_256.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.matrix_linear_iff_lem_510 a.2.1 _ a.2.2 _ (L.matrix_linear_iff_lem_510 a.2.1 _ a.2.2 _ v)
    rw [core_arithmetic_eq_lem_24304 h, core_arithmetic_eq_lem_24304 h, L.matrix_linear_eq_lem_10982 (matrix_linear_eq_lem_7956 h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (matrix_linear_iff_lem_356 h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (matrixLinearDef_666 (tensorKronecker e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨matrix_linear_iff_lem_264.1 u.1, (matrix_linear_iff_lem_356 h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨matrix_linear_iff_lem_264.2 u.1.1, ((matrix_linear_iff_lem_356 h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.finrank_eq_lem_152 (L.abelian_heights_eq_lem_404 a), L.finrank_eq_lem_152 (L.abelian_heights_eq_lem_404 (matrix_linear_eq_lem_7956 h a)), L.finrank_eq_lem_152 (matrix_linear_eq_lem_9980 h a).1] at r
  omega
theorem matrix_linear_le_lem_1408 (a : E.ConvexMeasureNs1540 G (tendstoDef_18 e x y)) : E.sd (tendstoDef_18 e x y) ≤ D.sd x + D'.finrankDef_12 (tensorKronecker e G ⊓ D'.submoduleDef_14 y) y := by
  obtain ⟨b, c⟩ := (core_arithmetic_iff_lem_788 h x y).1 a.1
  have k : E.submoduleDef_14 (tendstoDef_18 e x y) ≤ ((D.submoduleDef_14 x).prod (D'.submoduleDef_14 y)).map (coreArithmeticDef_2656 ℚ e) := matrix_linear_le_lem_1848 ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.matrix_linear_eq_lem_13516 b).2.1 _ u.1 _ v.1, (L.matrix_linear_eq_lem_13516 c).2.1 _ u.2 _ v.2⟩, (core_arithmetic_eq_lem_24304 h _ _ _ _).symm⟩,
    L.matrix_linear_iff_lem_1258.2 fun φ => ⟨(_, _), ⟨L.matrix_linear_iff_lem_1258.1 (L.matrix_linear_eq_lem_13516 b).2.2 φ, L.matrix_linear_iff_lem_1258.1 (L.matrix_linear_eq_lem_13516 c).2.2 φ⟩, (matrix_linear_iff_lem_416 φ).symm⟩⟩
  have k' : ∀ s t, tendstoDef_18 e s t ∈ E.submoduleDef_14 (tendstoDef_18 e x y) → s ∈ D.submoduleDef_14 x ∧ t ∈ D'.submoduleDef_14 y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 w; ⟨abelianHeightsDef_260 ▸ v.1, complexAnalyticDef_38 ▸ v.2⟩
  exact (matrix_linear_eq_lem_12734 h (L.matrix_linear_eq_lem_13516 a.1)).le.trans (add_le_add (finrank_submodule_le_lem_26 fun s u => (artin_galois_iff_lem_76.1 u).elim fun t w => (k' s t w).1)
    (finrank_submodule_le_lem_26 fun t u => ⟨matrix_linear_le_lem_1848 a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (matrixLinearDef_768 D.n)} {Γ' : Subgroup (matrixLinearDef_768 D'.n)} {Δ : Subgroup (matrixLinearDef_768 E.n)} (v : ConvexMeasureNs1330)
include v
theorem matrix_linear_exists_lem_814 : IsMatrixLinearIffPred64 e (D.core_arithmetic_eq_of_matrix_lem_476 3) (D'.core_arithmetic_eq_of_matrix_lem_476 3) (E.core_arithmetic_eq_of_matrix_lem_476 3) := core_arithmetic_iff_lem_34 h v.lv dvd_rfl
theorem matrix_linear_exists_lem_410 (a : SchemesCurvesGaloisNs D.L D.y₀ Γ) (a' : SchemesCurvesGaloisNs D'.L D'.y₀ Γ') : ∃ Δ, IsMatrixLinearIffPred64 e Γ Γ' Δ ∧ SchemesCurvesGaloisNs E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (matrixLinearDef_174 e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (core_arithmetic_iff_lem_870 h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * matrixLinearDef_174 e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (matrix_linear_exists_lem_814 h v _).1 k
  obtain ⟨i, w, l⟩ := b α (polynomial_rings_eq_lem_90 v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (polynomial_rings_eq_lem_90 v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ)} {𝓕' : Set (IsPolynomialRingsEqPred490 D'.n ℝ → ℂ)} {𝓖 : Set (IsPolynomialRingsEqPred490 E.n ℝ → ℂ)} (g : IsMatrixLinearIffPred64 e Γ Γ' Δ)
  (a : ConvexMeasureSitesNs D Γ 𝓕) (a' : ConvexMeasureSitesNs D' Γ' 𝓕') (b : ConvexMeasureSitesNs E Δ 𝓖) {W : Set (IsPolynomialRingsEqPred490 E.n ℝ)} {Z : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {V : Set (IsPolynomialRingsEqPred490 D'.n ℝ)}
include g a' b
theorem matrix_linear_eq_lem_10638 (w : MatrixLinearNs2372.F.Closed2 E.X 𝓖 W) (u : x ∈ D.X) : MatrixLinearNs2372.F.Closed2 D'.X 𝓕' (idealIdealDef e x W) := by
  obtain ⟨c, d⟩ := linear_recurrence_iff_lem_94.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨fun y t => ((core_arithmetic_iff_lem_788 h x y).1 (c t)).2, fun y t n => ?_⟩, artin_galois_eq_lem_3646.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := d _ ((core_arithmetic_iff_lem_788 h x y).2 ⟨u, t⟩) n
    exact ⟨_, polynomial_rings_mem_lem_244 h v.ch f1 u, f2, fun s k => linear_recurrence_eq_lem_228 _ k⟩
  · have := b.core_arithmetic_eq_lem_90 w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_248] at this
theorem sum_eq_lem_20 (s : WittSubspaceNs904 E.L E.y₀ Δ W) (f : MatrixLinearNs2372.F.Subvariety D'.X 𝓕' V) (l : V ⊆ idealIdealDef e x W) (u : y ∈ V) :
    ∃ G, E.ConvexMeasureNs1540 G (tendstoDef_18 e x y) ∧ W = abelian_heights_le_lem_94 Δ (E.submoduleAbsDef G (tendstoDef_18 e x y)) ∧ V ⊆ abelian_heights_le_lem_94 Γ' (D'.submoduleAbsDef (tensorKronecker e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.ConvexMeasureNs1540 G (tendstoDef_18 e x t) ∧
    W = abelian_heights_le_lem_94 Δ (E.submoduleAbsDef G (tendstoDef_18 e x t))}).image fun G => abelian_heights_le_lem_94 Γ' (idealIdealDef e x (IsAbsExistsPred6 E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(matrix_linear_exists_lem_634 m).2, (matrix_linear_eq_lem_9980 h m).2]
      exact (a'.mvpoly_poly_le_of_submodule_lem _ _ (matrix_linear_eq_lem_9980 h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.matrix_linear_eq_lem_274 v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, polynomial_rings_mem_lem_546 _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := matrix_linear_exists_lem_714 v.lv (b.g1 j) m.2.1
  have o : ∀ r, tendstoDef_18 e x r ∈ IsAbsExistsPred6 E.L E.y₀ G → tendstoDef_18 e x (arithmeticAction β r) ∈ IsAbsExistsPred6 E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_248]⟩
  have m' : E.ConvexMeasureNs1540 G' (tendstoDef_18 e x (arithmeticAction β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (matrix_linear_exists_lem_634 m').2, ← d, polynomial_rings_eq_lem_3604 j, (matrix_linear_exists_lem_634 m).2], z.trans ?_⟩
  rw [← (matrix_linear_eq_lem_9980 h m').2, ← (matrix_linear_exists_lem_634 m').2]
  exact (polynomial_rings_eq_lem_3604 i _).ge.trans (matrix_linear_subset_lem_24 fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem matrix_linear_eq_lem_7424 (z : MatrixLinearNs2372.F.Closed2 D.X 𝓕 Z) (w : MatrixLinearNs2372.F.Closed2 D'.X 𝓕' V) : MatrixLinearNs2372.F.Closed2 E.X 𝓖 (artin_galois_eq_lem_2998 e Z V) := by
  obtain ⟨c, d⟩ := linear_recurrence_iff_lem_94.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := linear_recurrence_iff_lem_94.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (core_arithmetic_iff_lem_788 h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    artin_galois_eq_lem_3646.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e p
    rcases not_and_or.1 (mt polynomial_rings_mem_lem_214.2 n) with n | n
    · obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := d x ((core_arithmetic_iff_lem_788 h x y).1 t).1 n
      exact ⟨_, polynomial_rings_mem_lem_274 h v.ch f1, by rwa [core_arithmetic_eq_lem_6668], fun _ ⟨r, s, _, _, k⟩ => by rw [k, core_arithmetic_eq_lem_6668]; exact linear_recurrence_eq_lem_228 r s⟩
    · obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := d' y ((core_arithmetic_iff_lem_788 h x y).1 t).2 n
      exact ⟨_, polynomial_rings_mem_lem_628 h v.ch f1, by rwa [core_arithmetic_exists_lem_1236], fun _ ⟨_, _, r, s, k⟩ => by rw [k, core_arithmetic_exists_lem_1236]; exact linear_recurrence_eq_lem_228 r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.core_arithmetic_eq_lem_90 z i s, _, a'.core_arithmetic_eq_lem_90 w j t, k ▸ core_arithmetic_iff_lem_100 _ _ _ _⟩

end PureShimura.MatrixLinearNs2538
