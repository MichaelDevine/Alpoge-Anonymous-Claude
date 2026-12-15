import Proofs.PolynomialRings.TPolynomialRingsDvd
import Proofs.PolynomialRings.PolynomialRingsNs58ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticGenNsGenArtinGaloisSubset

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622 Module
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F
open OptimalSubvarieties (subsetEqualIndicator)
open OptimalSubvarieties.PolynomialRingsNs58 (up computable_eq_lem_108 polynomial_rings_prop_lem_1244 abs_mem_lem_6 ideal_prime_eq_zero_lem matrix_linear_iff_of_matrix_lem_58)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

theorem submodule_surj_eq_lem_4 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem matrix_linear_eq_lem_13812 : Countable (B.L r) :=
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := submodule_surj_eq_lem_4 (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ)
  have : Countable (MatrixLinearNs2372.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := submodule_surj_eq_lem_4 (IsPolynomialRingsEqPred490 B.E.n ℚ)
  inferInstance
theorem ideal_submodule_iff_lem {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem matrix_linear_le_lem_2412 {l l' : B.L r} (h : l ≤ l') (z : B.P r) : submoduleAbsDef l z ⊆ submoduleAbsDef l' z := fun _ t => ⟨OptimalSubvarieties.submodule_exists_lem_20 h.1 _ t.1, t.2.1, WittSubspaceNs26.submodule_iff_lem_134 h.2 t.2.2⟩
theorem submodule_iff_lem_124 {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : CoreArithmeticNs3622.deriv_sum_eq_zero_lem V z ≤ CoreArithmeticNs3622.deriv_sum_eq_zero_lem W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (abelian_heights_eq_lem_2914 : 3 ∣ M)
include a x poly_exists_lem_24 abelian_heights_eq_lem_2914
theorem schemes_curves_mem_lem_394 {κ : Type} {θ : B.P r → κ → ℂ} (mvpolyPolyDef_182 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (θ x) (θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) {δ} (v : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) : matrix_linear_eq_lem_120 γ δ z ∈ B.X r ∧ ConvexMeasureNs1122 (θ z) (θ (matrix_linear_eq_lem_120 γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (poly_exists_lem_24 g r B).1 γ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) δ (core_arithmetic_le_lem_6248 x.lv _ abelian_heights_eq_lem_2914 v)
  ⟨(t z m).1, (mvpolyPolyDef_182 z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨OptimalSubvarieties.matrix_linear_mem_lem_1500 _ m.1, WittSubspaceNs26.matrix_linear_mem_lem_1500 ((matrix_linear_mem_lem_328 B m.1).2 m.2)⟩, rfl⟩⟩

theorem schemes_curves_prop_lem_444 (y : CoreArithmeticStruct132) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (absDef_436 : MeasurableExpNormStruct) {B₂ : CoreArithmeticNs3622 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (combinatorics_graph_eq_lem_5482 : MatrixLinearStruct24 e)
    (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 h_step_hyp_7054 ζ}
    (mvpolyPolyDef_182 : ArtinGaloisNs80 (B.X r) θ 𝒯) (polynomial_rings_eq_lem_2330 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, ConvexMeasureNs1122 (θ x) (θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) x))
    (h_step_hyp_46472 : ArtinGaloisNs80 (B₂.X (r + r)) Θ h_step_hyp_7054)
    (h_step_hyp_27272 : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), ConvexMeasureNs1122 (Θ x) (Θ z) ↔ z ∈ abelian_heights_le_lem_94 M (submoduleAbsDef (subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲), ⊥) x))
    (al : ∀ l x, ArtinGaloisNs1668 l x → subsetEqualIndicator g 𝔲 ≤ l.1 → Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧
      dim (B.X r) (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) + finrank ℚ 𝔲 = finrankDef_12 l x)
    (al₂ : ∀ l x, ArtinGaloisNs1668 l x → subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲) ≤ l.1 → Subvariety (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧
      dim (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) + finrank ℚ (core_arithmetic_eq_lem_20322 𝔲) = finrankDef_12 l x)
    (polynomial_rings_lt_lem_158 : ∀ W (𝒞 : Set (Set (B.P r))), Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (polynomial_rings_eq_lem_4332 : Spec (B₂.X (r + r)) Θ (PolynomialRingsNs272 M (core_arithmetic_eq_lem_20322 𝔲)) (coreArithmeticDef_62 M (core_arithmetic_eq_lem_20322 𝔲)) (CoreArithmeticNs2664 M) ζ)
    (zp : IsAbsEqPred30 (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M (core_arithmetic_eq_lem_20322 𝔲)))
    (c2 : ∀ W, Closed2 (B.X r ×ˢ B.X r) (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (θ p.1) (θ p.2)) W ↔ Closed2 (B.X r ×ˢ B.X r) (polynomial_rings_iff_lem_218 fun p => Θ (combinatoricsGraphDef_306 e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 θ) (SchemesCurvesNs872 M 𝔲 p) ∧ IsAbsEqPred30 (B.X r) (polynomial_rings_iff_lem_218 θ) (SchemesCurvesNs872 M 𝔲 p) := by
  have no := (a.G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1
  have h_eq_hyp_1334 := (a.G.f.val_fld_4112 _ _ _ _ _ h_step_hyp_46472).1
  have m : ∀ z ∈ B.X r, combinatoricsGraphDef_306 e p z ∈ B₂.X (r + r) := fun z t => (combinatorics_graph_mem_lem_270 combinatorics_graph_eq_lem_5482).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, combinatoricsGraphDef_306 e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (combinatorics_graph_mem_lem_270 combinatorics_graph_eq_lem_5482).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have norm_sum_eq_lem_28 := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have core_arithmetic_eq_lem_17954 := @abs_iff_lem_194 g r M 𝔲 B B₂ e a y combinatorics_graph_eq_lem_5482 p IsMatrixSumEqPred2 absDef_436
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have absDef_436 := (absDef_436 g r B B B₂ e E₂ e₂ combinatorics_graph_eq_lem_5482 p₂).1 p hp
  have cl : ∀ W, Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) W ↔ Closed2 (B.X r) (polynomial_rings_iff_lem_218 fun z => Θ (combinatoricsGraphDef_306 e p z)) W := fun W => ⟨fun c =>
    core_arithmetic_eq_lem_22754 ((c2 (B.X r ×ˢ W)).1 (polynomial_rings_prop_lem_32 (polynomial_rings_eq_lem_2618 (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (core_arithmetic_eq_lem_22754 c Prod.snd id (Set.prod_mono_right (computable_eq_lem_108 c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => mvpolyPolyDef_182.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (computable_eq_lem_108 c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => linear_recurrence_iff_lem_94.2 ⟨computable_eq_lem_108 c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (linear_recurrence_iff_lem_94.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (linear_recurrence_iff_lem_94.1 (polynomial_rings_prop_of_mvpoly_poly_lem_548 (v := θ p) (ψ := θ) (core_arithmetic_eq_lem_22754 (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (combinatoricsGraphDef_306 e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (combinatoricsGraphDef_306 e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨computable_eq_lem_108 c h, v q h⟩, w'⟩⟩⟩
  have abelianHeightsDef_244 : Closed2 (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (up (B₂.X (r + r)) Θ (combinatoricsGraphDef_306 e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.val_fld_366 g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, ConvexMeasureNs1540 (𝔥, ⊤) (combinatoricsGraphDef_306 e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (matrix_linear_mem_lem_328 B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (matrix_linear_eq_lem_468 a.l (matrix_linear_iff_lem_210 IsMatrixSumEqPred2) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (matrix_linear_iff_lem_798 a.l IsMatrixSumEqPred2 hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : Closed2 (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => combinatoricsGraphDef_306 e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => polynomial_rings_mem_lem_384 c (artin_galois_mem_lem_1248 ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := core_arithmetic_iff_lem_196 e t
      have s := matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := schemes_curves_mem_lem_394 a x poly_exists_lem_24 abelian_heights_eq_lem_2914 h_step_hyp_27272 ((combinatorics_graph_mem_lem_270 combinatorics_graph_eq_lem_5482).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert polynomial_rings_prop_lem_1244 c' ((c2 _).1 (polynomial_rings_eq_lem_2618 (IsSubmoduleIffPred (φ := fun q : B.P r × B.P r => θ q.1) (mvpolyPolyDef_182.ne p hp) fun q t => mvpolyPolyDef_182.ne _ t.1) fun q t => mvpolyPolyDef_182.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, polynomial_rings_dvd_lem_56 _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, OptimalSubvarieties.C.matrix_linear_eq_lem_12252 (polynomial_rings_mem_lem_384 ((c2 _).2 (IsSubmoduleIffPred (h_step_hyp_46472.ne _ (m _ u.2)) fun q t => h_step_hyp_46472.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, polynomial_rings_dvd_lem_56 _⟩ u (polynomial_rings_mem_lem_270 v (polynomial_rings_dvd_lem_56 _))).2 s⟩
  have core_arithmetic_le_lem_1128 : ∀ W, Closed2 (B.X r) (polynomial_rings_iff_lem_218 θ) W → {z ∈ B.X r | combinatoricsGraphDef_306 e p z ∈ up (B₂.X (r + r)) Θ (combinatoricsGraphDef_306 e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (matrix_linear_iff_of_matrix_lem_58 m ((cl W).1 c) h.1).1 h.2, fun h => ⟨computable_eq_lem_108 c h, (matrix_linear_iff_of_matrix_lem_58 m ((cl W).1 c) (computable_eq_lem_108 c h)).2 h⟩⟩
  have hy : OptimalSubvarieties.K.CoreArithmeticGenNs.MatrixLinearNs104 (B.X r) (polynomial_rings_iff_lem_218 θ) (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (up (B₂.X (r + r)) Θ (combinatoricsGraphDef_306 e p)) :=
    ⟨fun W W₁ => by ext T; simp only [OptimalSubvarieties.PolynomialRingsNs58.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [OptimalSubvarieties.PolynomialRingsNs58.up], ⟨fun W c => ⟨polynomial_rings_prop_lem_1244 abelianHeightsDef_244 ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, computable_eq_lem_108 c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← core_arithmetic_le_lem_1128 W c, e, core_arithmetic_le_lem_1128 W₁ c₁], fun W' c => ⟨_, (cl _).2 (ideal_prime_eq_zero_lem m c.1), abs_mem_lem_6 m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have polynomial_rings_eq_lem_3844 : ∀ l z, ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p z) → subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲) ≤ l.1 → Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M {w | ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p w)}) ∧
      dim (B.X r) (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 M {w | ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(CoreArithmeticNs3622.deriv_sum_eq_zero_lem (submoduleAbsDef l (combinatoricsGraphDef_306 e p z)) (combinatoricsGraphDef_306 e p z) ⊓ CoreArithmeticNs3622.deriv_sum_eq_zero_lem (combinatoricsGraphDef_306 e p '' B.X r) (combinatoricsGraphDef_306 e p z)) := fun l z h u => by
    have t := (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 h).2
    obtain ⟨k, o, u', q⟩ := convex_measure_eq_lem_120 a y combinatorics_graph_eq_lem_5482 IsMatrixSumEqPred2 h u
    obtain ⟨k₁, o₁, q₁, d⟩ := absDef_436 k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := absDef_436 (𝔭, ⊤) z ⟨(p2 _ t.1).1.matrix_linear_prop_lem_2132 a.l, (matrix_linear_mem_lem_328 B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
    rw [show submoduleAbsDef (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (matrix_linear_mem_lem_328 B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (matrix_linear_mem_lem_328 B s.1).2 s.2, L.matrix_linear_mem_lem_2534⟩⟩] at q₂
    have q₃ : submoduleAbsDef l (combinatoricsGraphDef_306 e p z) ∩ submoduleAbsDef k₂ (combinatoricsGraphDef_306 e p z) = submoduleAbsDef k₁ (combinatoricsGraphDef_306 e p z) := by
      rw [show submoduleAbsDef k₂ (combinatoricsGraphDef_306 e p z) = _ from q₂, show submoduleAbsDef k₁ (combinatoricsGraphDef_306 e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 s).2, rfl⟩
    rw [← q, ← show submoduleAbsDef k₂ (combinatoricsGraphDef_306 e p z) = combinatoricsGraphDef_306 e p '' B.X r from q₂, ← (sqrtNormIntegralDef _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((norm_sum_eq_lem_28 _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (sqrtNormIntegralDef _ _ B₂ k₁ (combinatoricsGraphDef_306 e p z) o₁).2.1, show finrankDef_12 k₁ (combinatoricsGraphDef_306 e p z) = _ from d]
    exact al k z o u'
  have schemesCurvesDef_666 : ∀ S, SchemesCurvesNs872 M 𝔲 p S → Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := core_arithmetic_eq_lem_17954.1 h
    exact (polynomial_rings_eq_lem_3844 l z k u).1
  have am : ∀ z ∈ B.X r, ConvexMeasureNs1540 (tensorLiouvilleDef_70 (core_arithmetic_eq_lem_20322 𝔲) (combinatoricsGraphDef_306 e p z)) (combinatoricsGraphDef_306 e p z) := fun z t => ((l1 _ _ B₂).1 _ (matrix_linear_iff_lem_210 IsMatrixSumEqPred2) _ (m z t)).1
  let F := fun z => abelian_heights_le_lem_94 M {w | ConvexMeasureNs1540 (tensorLiouvilleDef_70 (core_arithmetic_eq_lem_20322 𝔲) (combinatoricsGraphDef_306 e p z)) (combinatoricsGraphDef_306 e p w)}
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ z ∈ B.X r, SchemesCurvesNs872 M 𝔲 p (F z) := fun z t => core_arithmetic_eq_lem_17954.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have artin_galois_le_lem_820 : ∀ S, SchemesCurvesNs872 M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := core_arithmetic_eq_lem_17954.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (matrix_linear_subset_lem_24 fun t k => ?_).trans (matrix_linear_eq_lem_8302 a fun _ s => (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 s).2)
    have submodule_eq_lem_196 := (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 s).2
    have i' := OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l i
    have mt := (schemes_curves_mem_lem_394 a x poly_exists_lem_24 abelian_heights_eq_lem_2914 polynomial_rings_eq_lem_2330 (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 k).2 (inv_mem i) (inv_mem j)).1
    have matrixLinearDef_962 : matrix_linear_eq_lem_120 γ δ (matrix_linear_eq_lem_120 γ⁻¹ δ⁻¹ t) = t := by simpa using norm_exists_lem_180 a (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i') δ⁻¹ (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 k).2
    obtain ⟨γ', c, δ', d, f⟩ := matrix_linear_exists_lem_746 a combinatorics_graph_eq_lem_5482 x.lv hp i' (core_arithmetic_le_lem_6248 x.lv _ abelian_heights_eq_lem_2914 j)
    have k' := ((ad _ _ (am _ (schemes_curves_mem_lem_394 a x poly_exists_lem_24 abelian_heights_eq_lem_2914 polynomial_rings_eq_lem_2330 submodule_eq_lem_196 i j).1)).2 _).2 k
    rw [f w submodule_eq_lem_196, ← (artin_galois_mem_lem_78 poly_exists_lem_24 l1 (matrix_linear_iff_lem_210 IsMatrixSumEqPred2) c d (m w submodule_eq_lem_196)).2.1, ← matrixLinearDef_962, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (matrix_linear_le_lem_2412 (artin_galois_le_lem_2424 a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, matrixLinearDef_962.symm⟩
    rwa [Set.mem_setOf_eq, ← norm_exists_lem_180 a c δ' (m _ mt), ← q, norm_exists_lem_180 a c δ' ⟨z.1.1, (matrix_linear_mem_lem_328 B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @matrix_linear_eq_lem_13812 _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := polynomial_rings_lt_lem_158 W (F '' W) h ((Set.countable_range fun l => abelian_heights_le_lem_94 M {w | ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (schemesCurvesDef_666 _ (matrix_linear_eq_zero_of_norm_lem_2 z (computable_eq_lem_108 h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, artin_galois_mem_lem_1248 (am z (computable_eq_lem_108 h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | SchemesCurvesNs872 M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨matrix_linear_eq_zero_of_norm_lem_2 z (computable_eq_lem_108 h.1 u), v⟩, fun S s => artin_galois_le_lem_820 S s.1 z (s.2 u)⟩
  have polynomial_rings_prop_lem_664 : ∀ W, Subvariety (B.X r) (polynomial_rings_iff_lem_218 θ) W → ∀ z ∈ W, W ⊆ F z →
      defect (B₂.X (r + r)) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M (core_arithmetic_eq_lem_20322 𝔲)) (up (B₂.X (r + r)) Θ (combinatoricsGraphDef_306 e p) W) + finrank ℚ (core_arithmetic_eq_lem_20322 𝔲) + dim (B.X r) (polynomial_rings_iff_lem_218 θ) (F z) =
        defect (B.X r) (polynomial_rings_iff_lem_218 θ) (SchemesCurvesNs872 M 𝔲 p) W + finrankDef_12 (tensorLiouvilleDef_70 (core_arithmetic_eq_lem_20322 𝔲) (combinatoricsGraphDef_306 e p z)) (combinatoricsGraphDef_306 e p z) := fun W h z u v => by
    have t := computable_eq_lem_108 h.1 u
    obtain ⟨s1, s2⟩ := polynomial_rings_eq_lem_4332.least _ (m z t)
    have c := (polynomial_rings_eq_lem_4332.sub _ s1.1).1.1
    have c' := (cl _).2 (ideal_prime_eq_zero_lem m c)
    have witt_subspace_eq_lem_2272 : ∀ w ∈ F z, combinatoricsGraphDef_306 e p w ∈ coreArithmeticDef_62 M (core_arithmetic_eq_lem_20322 𝔲) (combinatoricsGraphDef_306 e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, polynomial_rings_not_lem_24⟩ := schemes_curves_mem_lem_394 a x poly_exists_lem_24 abelian_heights_eq_lem_2914 polynomial_rings_eq_lem_2330 (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 f).2 b d
      exact (polynomial_rings_mem_lem_384 c' ⟨(matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 f).2, artin_galois_mem_lem_1248 (((ad _ _ (am z t)).2 _).2 f)⟩ n1 polynomial_rings_not_lem_24).2
    rw [artin_galois_eq_of_abs_lem_16 a.G.f.val_fld_2810 no (le W h z u v), artin_galois_eq_of_abs_lem_16 a.G.f.val_fld_2810 h_eq_hyp_1334 (PolynomialRingsNs272 := PolynomialRingsNs272 M (core_arithmetic_eq_lem_20322 𝔲)) (Z := coreArithmeticDef_62 M (core_arithmetic_eq_lem_20322 𝔲) (combinatoricsGraphDef_306 e p z))
      (W := up (B₂.X (r + r)) Θ (combinatoricsGraphDef_306 e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => polynomial_rings_mem_lem_384 c (witt_subspace_eq_lem_2272 w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, polynomial_rings_dvd_lem_56 _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := OptimalSubvarieties.K.CoreArithmeticGenNs.mvpoly_poly_ideal_eq_lem hy h.1
    unfold CoreArithmeticNs3622.coreArithmeticDef_62
    omega
  refine ⟨⟨schemesCurvesDef_666, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((OptimalSubvarieties.K.CoreArithmeticGenNs.core_arithmetic_iff_lem_10 hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(OptimalSubvarieties.K.CoreArithmeticGenNs.core_arithmetic_iff_lem_10 hy o.1.1).1 o.1, OptimalSubvarieties.K.CoreArithmeticGenNs.mono hy o.2.1, fun W' c1 c2 matrix_linear_eq_lem_12938 => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := OptimalSubvarieties.K.CoreArithmeticGenNs.surj_eq_lem hy c1.1 (matrix_linear_eq_lem_12938.trans (OptimalSubvarieties.K.CoreArithmeticGenNs.IsAbsExistsPred156 hy hV.1).2)
  have s := (OptimalSubvarieties.K.CoreArithmeticGenNs.core_arithmetic_iff_lem_10 hy c).2 c1
  have matrixLinearDef_1370 := (OptimalSubvarieties.K.CoreArithmeticGenNs.core_arithmetic_iff_lem_1016 hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s matrixLinearDef_1370 (OptimalSubvarieties.K.CoreArithmeticGenNs.core_arithmetic_eq_lem_114 hy c hV.1 matrix_linear_eq_lem_12938)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (matrixLinearDef_1370.1 u)
  have submodule_eq_lem_196 := (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 f).2
  have d1 := polynomial_rings_prop_lem_664 W o.1 w (polynomial_rings_mem_lem_384 o.1.1 u submodule_eq_lem_196 (OptimalSubvarieties.C.matrix_linear_eq_lem_3008 (schemes_curves_mem_lem_394 a x poly_exists_lem_24 abelian_heights_eq_lem_2914 polynomial_rings_eq_lem_2330 submodule_eq_lem_196 b d).2))
    (v.trans (artin_galois_le_lem_820 _ (matrix_linear_eq_zero_of_norm_lem_2 w submodule_eq_lem_196) _ ⟨γ, b, δ, d, w, am w submodule_eq_lem_196, rfl⟩))
  have d2 := polynomial_rings_prop_lem_664 W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (polynomial_rings_eq_lem_3844 _ w (am w submodule_eq_lem_196) le_sup_right).2
  have core_arithmetic_le_lem_3474 : dim _ _ (F z₁) + _ = _ := (polynomial_rings_eq_lem_3844 _ w f le_sup_right).2
  have combinatorics_graph_eq_lem_3330 := ideal_submodule_iff_lem (submodule_iff_lem_124 (matrix_linear_le_lem_2412 (artin_galois_le_lem_2424 a f le_sup_right) (combinatoricsGraphDef_306 e p w)) (combinatoricsGraphDef_306 e p w)) (CoreArithmeticNs3622.deriv_sum_eq_zero_lem (combinatoricsGraphDef_306 e p '' B.X r) (combinatoricsGraphDef_306 e p w))
  rw [(sqrtNormIntegralDef _ _ B₂ _ _ (ad _ _ (am w submodule_eq_lem_196)).1).2.1, (sqrtNormIntegralDef _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((norm_sum_eq_lem_28 _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (computable_eq_lem_108 c u₁)))).2.2.1] at combinatorics_graph_eq_lem_3330
  omega
omit poly_exists_lem_24 abelian_heights_eq_lem_2914

theorem schemes_curves_eq_lem_148 (y : CoreArithmeticStruct132) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) : IsCoreArithmeticEqPred2290 := by
  intro poly_exists_lem_24 l1 _ absDef_436 _ mvpolyPolyDef_182 _ al polynomial_rings_lt_lem_158 S sp zp g
  refine OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 (g + g)) (a.b.val_fld_5882 (g + g))))
    (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al g) (polynomial_rings_lt_lem_158 g)))) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 (g + g)) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al (g + g)) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_step_hyp_3864, hg₂⟩, mu⟩, mvpolyPolyDef_182, al, polynomial_rings_lt_lem_158⟩, h_step_hyp_46472, al₂, sp, zp⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B p hp
  obtain ⟨B₂, e, combinatorics_graph_eq_lem_5482⟩ : ∃ (B₂ : CoreArithmeticNs3622 (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), MatrixLinearStruct24 e :=
    let ⟨D, e, combinatorics_graph_eq_lem_5482⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.abs_prod_exists_lem_2 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, combinatorics_graph_eq_lem_5482⟩
  obtain ⟨h_step_hyp_214⟩ := mu (r + r) _ (matrix_linear_iff_lem_210 𝒟.symm)
  have b := ((S.C B.D).base M m0 abelian_heights_eq_lem_2914).1
  have b₂ := ((S.C B₂.D).base M m0 abelian_heights_eq_lem_2914).1
  obtain ⟨⟨𝒯, mvpolyPolyDef_182⟩, polynomial_rings_eq_lem_2330⟩ := mvpolyPolyDef_182 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ b
  obtain ⟨⟨h_step_hyp_7054, h_step_hyp_46472⟩, h_step_hyp_27272⟩ := h_step_hyp_46472 _ _ h_step_hyp_214 abelian_heights_eq_lem_2914 B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ h_step_hyp_214 abelian_heights_eq_lem_2914 B₂
  exact schemes_curves_prop_lem_444 a x poly_exists_lem_24 abelian_heights_eq_lem_2914 y l1 sqrtNormIntegralDef absDef_436 combinatorics_graph_eq_lem_5482 𝒟.symm mvpolyPolyDef_182 polynomial_rings_eq_lem_2330 h_step_hyp_46472 h_step_hyp_27272 (al r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ b) (al₂ _ _ h_step_hyp_214 abelian_heights_eq_lem_2914 B₂ _ _ _ b₂)
    (polynomial_rings_lt_lem_158 r 𝔲 𝒟 abelian_heights_eq_lem_2914 B _ _ _ b).2 sp (zp _ _ h_step_hyp_214 abelian_heights_eq_lem_2914 B₂)
    (log_height_finrank_exists_lem_10 a x combinatorics_graph_eq_lem_5482 abelian_heights_eq_lem_2914 (a.b.val_fld_5832 g r M c 𝒮 hg) (a.b.val_fld_5832 _ _ M c₂ h_step_hyp_3864 hg₂) 𝒟 h_step_hyp_214 b b₂) hp
end MixedShimura.T
