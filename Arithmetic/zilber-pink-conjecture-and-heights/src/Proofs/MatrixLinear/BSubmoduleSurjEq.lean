import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear486
import Proofs.ArtinGalois.MatrixLinearNs192SumEq12
import Proofs.MatrixLinear.PolynomialRingsNs1360MatrixEq724
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.PolynomialRings.PureShimuraPolynomialRingsExists
import Proofs.MatrixLinear.ConvexMeasureNs386MatrixMatrix278
import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMatrix

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open PureShimura hiding abelian_heights_le_lem_94
open MixedShimura MixedShimura.CoreArithmeticNs3622 Function
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : CoreArithmeticNs3622 g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem submodule_surj_eq_lem_4 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem matrix_linear_eq_lem_13812 : Countable (B.L r) :=
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := submodule_surj_eq_lem_4 (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ)
  have : Countable (MatrixLinearNs2372.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := submodule_surj_eq_lem_4 (IsPolynomialRingsEqPred490 B.E.n ℚ)
  inferInstance
theorem matrix_linear_eq_lem_768 (x : B.P r) : (abelian_heights_le_lem_94 M {x}).Countable := by
  have : Countable (CoreArithmeticNs1920 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (matrixLinearDef_768 B.D.n) := Units.val_injective.countable
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → MatrixLinearNs2372.artinGaloisDef_1040 (g + r) → ℤ))
  have : Countable (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n => matrix_linear_eq_lem_120 c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem coprime_eventually_lem (𝔩 : MatrixLinearNs2372.Lie (g + r)) : OptimalSubvarieties.subsetEqualIndicator g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open MatrixLinearNs806.MatrixLinearNs1610 PureShimuraBounds.U in
theorem abs_exists_lem_540 (lv : F.CanonicalHeights) (D : PolynomialRingsNs280) : ∀ j (E : PolynomialRingsNs280) (e : Fin j × Fin D.n ≃ Fin E.n), PolynomialRingsNs1360.PolynomialRingsNs922 e → ∀ δ : Fin j → matrixLinearDef_768 D.n,
    (∀ i, δ i ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) → ∃ η ∈ E.core_arithmetic_eq_of_matrix_lem_476 3, ∀ p, arithmeticAction η (PolynomialRingsNs1360.matrixLinearDef_486 e p) = PolynomialRingsNs1360.matrixLinearDef_486 e fun i => arithmeticAction (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := PolynomialRingsNs1360.tensorPower D j
    obtain ⟨η, u, v⟩ := abs_exists_lem_540 lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (core_arithmetic_iff_lem_34 (h.card_prod_le_lem_40.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [PolynomialRingsNs1360.matrix_linear_eq_lem_9378 e, PolynomialRingsNs1360.matrix_linear_eq_lem_9378 e, core_arithmetic_iff_lem_100, v]; rfl

variable (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4)
include a
theorem abs_mem_lem_188 : ∀ j (γ : Fin j → MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)), (∀ i, OptimalSubvarieties.MatrixLinearNs1276 (γ i)) → ∃ η : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g * j + r * j), OptimalSubvarieties.MatrixLinearNs1276 η ∧
    ∀ p, (∀ i, p i ∈ OptimalSubvarieties.absDef_574 g r) → MatrixLinearNs2372.arithmeticAction η.1 (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j p) = OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j fun i => MatrixLinearNs2372.arithmeticAction (γ i).1 (p i)
  | 0, _, _ => ⟨1, OptimalSubvarieties.tensor_liouville_eq_lem_816 (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := abs_mem_lem_188 j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.val_fld_366 (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (OptimalSubvarieties.MatrixLinearNs192.matrix_linear_prop_of_matrix_abs_lem_6 j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (OptimalSubvarieties.zmodDef_96 · _) (v _ fun _ => h _))⟩
theorem matrix_linear_mem_lem_720 (h : x ∈ B.X r) (u : z ∈ abelian_heights_le_lem_94 M {x}) : x ∈ abelian_heights_le_lem_94 M {z} := by
  obtain ⟨_, rfl, v, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 h) u
  exact v
theorem matrix_linear_mem_lem_2652 {W} (h : W ⊆ B.X r) (u : z ∈ abelian_heights_le_lem_94 M W) (v : w ∈ abelian_heights_le_lem_94 M {z}) : w ∈ abelian_heights_le_lem_94 M W :=
  matrix_linear_eq_lem_8302 a h (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 u) v)
theorem submodule_eq_lem_250 (h : x ∈ B.X r) : submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨OptimalSubvarieties.matrix_linear_mem_lem_1500 _ h.1, L.matrix_linear_mem_lem_328 h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine OptimalSubvarieties.ConvexMeasureNs386.matrix_linear_eq_lem_5806 (a.l.val_fld_5166 g r _ u.1.1).1 (a.l.val_fld_5166 g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (coprime_eventually_lem ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.tensorLiouvilleDef_94 _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.submodule_eq_zero_lem_6.le u.2.2))).trans (L.tensorLiouvilleDef_94 _ _))
include l1
omit a in
theorem abs_mem_lem_86 (h : x ∈ B.X r) : ConvexMeasureNs1540 (tensorLiouvilleDef_70 ⊥ x) x := ((l1 g r B).1 ⊥ IsMatrixSumEqPred2 x h).1
omit a in
theorem abs_mem_lem_114 (h : ConvexMeasureNs1540 l x) : ArtinGaloisNs1668 l x ∧ x ∈ submoduleAbsDef l x ∧ submoduleAbsDef l x ⊆ B.X r ∧ submoduleAbsDef l x = {z | ConvexMeasureNs1540 l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem matrix_linear_subset_lem_26 (h : ConvexMeasureNs1540 l x) : submoduleAbsDef (tensorLiouvilleDef_70 ⊥ x) x ⊆ submoduleAbsDef l x := fun _ u =>
  have s := artin_galois_le_lem_2424 a h (coprime_eventually_lem _)
  ⟨⟨u.1.1, OptimalSubvarieties.linear_recurrence_iff_lem_90 s.1 u.1.2⟩, L.submodule_exists_lem_20 s.2 u.2⟩
variable (L : MatrixLinearNs2280 B r M θ)
include L
theorem matrix_linear_eq_zero_lem_1174 (h : x ∈ B.X r) : MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M {x}) ∧
    MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ IsMatrixSumEqPred2 x h
  have := L.alg _ _ n
  rwa [submodule_eq_lem_250 a h, e, finrank_bot] at this
theorem matrix_linear_mem_lem_970 (h : x ∈ B.X r) (u : z ∈ abelian_heights_le_lem_94 M {x}) : z ∈ B.X r := OptimalSubvarieties.PolynomialRingsNs58.computable_eq_lem_108 (matrix_linear_eq_zero_lem_1174 a l1 L h).1.1 u
theorem IsAbsExistsPred10 {W} (c : MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) W) (h : x ∈ W) (u : z ∈ abelian_heights_le_lem_94 M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := matrix_linear_mem_lem_970 a l1 L h.1 u
  exact ⟨m, fun f v => (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem matrix_linear_exists_lem_1094 {W P} (s : MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ abelian_heights_le_lem_94 M P) :
    ∃ z ∈ P, W ⊆ coreArithmeticDef_62 M ⊥ z := by
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := L.mod
  have := matrix_linear_eq_lem_13812 (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := WittSubspaceNs26.polynomial_rings_exists_lem_576 a.G.f.val_fld_3504 mvpolyPolyDef_182 (𝒞 := coreArithmeticDef_62 M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => abelian_heights_le_lem_94 M {z | ConvexMeasureNs1540 l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (abs_mem_lem_114 l1 (abs_mem_lem_86 l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (abs_mem_lem_114 l1 (abs_mem_lem_86 l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := artin_galois_exists_lem_600 a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (abs_mem_lem_114 l1 (abs_mem_lem_86 l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem abs_mem_lem_132 (h : x ∈ B.X r) : IsLeast {S | PolynomialRingsNs272 M ⊥ S ∧ x ∈ S} (coreArithmeticDef_62 M ⊥ x) := by
  refine ⟨⟨⟨_, _, abs_mem_lem_86 l1 h, coprime_eventually_lem _, rfl⟩, artin_galois_mem_lem_1248 (abs_mem_lem_114 l1 (abs_mem_lem_86 l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := abs_mem_lem_114 l1 o
  refine (matrix_linear_subset_lem_24 fun p q => ?_).trans (matrix_linear_eq_lem_8302 a s)
  obtain ⟨p', q', rfl⟩ := (artin_galois_mem_lem_78 t l1 IsMatrixSumEqPred2 (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) (core_arithmetic_le_lem_6248 y.lv _ L.core_arithmetic_eq_of_matrix_lem_476.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((abs_mem_lem_114 l1 (e.le m)).2.2.2.le (matrix_linear_subset_lem_26 a l1 (e.le m) q')), rfl⟩
end MixedShimuraBounds.B
