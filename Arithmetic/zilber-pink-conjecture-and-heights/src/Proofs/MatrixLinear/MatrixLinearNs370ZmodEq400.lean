module

public import Proofs.CombinatoricsGraph.WittSubspaceNs122PolynomialRingsLe

import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_mem_lem_294 convex_measure_prop_of_surj_lem_8 convex_measure_eq_lem_5106 matrix_linear_prop_of_matrix_zmod_lem_10)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (ConvexMeasureFlatNs2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs2 (convex_measure_eq_lem_3348)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : MatrixLinearNs806 p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_eq_lem_400 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : towerBound) :
    sum_eq_lem_32 q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => artinGaloisDef_50 q (ι l) ω) a := rfl

theorem matrix_linear_eq_of_lin_indep_lem_4 {R : Type} [CommRing R] (g : MatrixLinearDigitsNs R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem matrix_exists_lem_84 {R : Type} [CommRing R] [Nontrivial R] {g g' : MatrixLinearDigitsNs R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have core_arithmetic_eq_lem_15176 : LinearIndependent R v := matrix_linear_eq_of_lin_indep_lem_4 g s
  have hv' : LinearIndependent R v' := matrix_linear_eq_of_lin_indep_lem_4 g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span core_arithmetic_eq_lem_15176
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem submodule_zmod_eq_lem_24 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) '' Finset.range d) := by
  have himage : ∀ g' : MatrixLinearNs806 p j, matrix_linear_exists_lem g' '' ↑(Finset.range d) =
      (g' : IsSubmoduleIffPred42 p j ≃ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : IsSubmoduleIffPred42 p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : IsSubmoduleIffPred42 p j ≃ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : IsSubmoduleIffPred42 p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v core_arithmetic_eq_lem_15176 => le ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : IsSubmoduleIffPred42 p j ≃ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : MatrixLinearNs806 p j) : IsSubmoduleIffPred42 p j ≃ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, core_arithmetic_eq_lem_15176⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_submodule_zmod_lem_12 {a : IsSubmoduleIffPred42 p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s)) :
    IsConvexMeasureEqPred184 (sum_eq_lem_32 _ ι a) fun ω (l : s) => matrixLinearDef_1116 ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [zmod_eq_lem_400]
  | add a b _ _ ha hb => simp only [zmod_eq_lem_400, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [zmod_eq_lem_400, map_smul] at ha ⊢; rw [ha]

theorem sum_zmod_eq_lem_24 {R : Type} [CommRing R] [Fintype R] {E : σ → towerBound → R} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E ω := by
  have := hM.invertible
  have h_eq_hyp_9734 : (fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.mulVec, dotProduct]
  rw [h_eq_hyp_9734]
  exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE _

theorem prime_integral_eq_lem {R : Type} [AddCommGroup R] [Fintype R] {E : σ → towerBound → R}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) (E b)) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure MatrixLinearNs2216 (x : ConvexMeasureNs1340 W (j + 1)) (m : ℝ) : Prop where
  convex_measure_eq_lem_1910 : ConvexMeasureStruct116 x
  flat : Le x x
  abs_eq_lem_1510 : Le x (IsMvpolyPolyIdealEqZeroPred12 W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, MatrixLinearNs1134 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : ConvexMeasureNs1340 W (j + 1)) (g : MatrixLinearNs806 p j)
    (s : Finset ℕ) : W.M.F := core_arithmetic_prop_lem_1546 s fun l => x (matrixLinearDef_1116 ι g l)

variable {x y : ConvexMeasureNs1340 W (j + 1)} {m : ℝ}

theorem matrix_linear_eq_lem_10644 (hx : Eqv x) (g' : MatrixLinearNs806 p j) : rho _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold CoreArithmeticNs962.V
  rw [PlacedTensorLiouville.MatrixLinearNs370.abs_eq_lem_178]
  refine convex_measure_eq_lem_5068 fun l _ => ?_
  rw [hx _ _ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_2434 ι g l), PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.disjoint_eq_lem_74]

theorem matrix_linear_eq_lem_11914 (hx : Eqv x) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold CoreArithmeticNs962.V
  rw [PlacedTensorLiouville.MatrixLinearNs370.abs_eq_lem_178]
  refine convex_measure_eq_lem_5068 fun l hl => ?_
  rw [hx _ _ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_2434 ι g l)]
  congr 1
  exact PlacedTensorLiouville.MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hσ hdisj.symm
    (PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_prop_of_supp_zmod_lem_2 ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem matrix_linear_prop_lem_978 {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) :
    MatrixLinearNs2216 (G.up (j + 1)) (j * absDef_16 η) :=
  let ⟨convex_measure_eq_lem_1910, flat, complex_analytic_le_lem_14, unit, mass, _⟩ := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3170.zmod_lt_lem_36 h hG (Nat.le_succ j)
  ⟨convex_measure_eq_lem_1910, flat, complex_analytic_le_lem_14, unit, mass⟩

theorem convex_measure_exists_lem_52 (hx : ConvexMeasureStruct116 x) {E : σ → towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y :=
  convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.coreArithmeticDef_824 _ ((convex_measure_iff_lem_316.1 hE).1 α), Eqv.polynomial_rings_exists_lem hx.eqv ((convex_measure_iff_lem_316.1 hE).1 α)⟩

private theorem matrix_linear_eq_lem_1042 {Γ : Type} [Fintype Γ] {E : σ → towerBound → Γ}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    MatrixLinearNs1134 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem sum_eq_of_zmod_lem_32 {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    sum_eq_lem_32 q ι (∑ β, c β • a β) = matrix_linear_prop_of_mvpoly_poly_lem_16 c fun β => sum_eq_lem_32 q ι (a β) := by
  funext ω
  simp only [zmod_eq_lem_400, map_sum, map_smul, matrix_linear_prop_of_mvpoly_poly_lem_16, smul_eq_mul]

private theorem matrix_linear_eq_of_matrix_lem_296 {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → towerBound → R)
    (a : σ) (r : σ → R) :
    (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M.updateRow a r α) E) = Function.update (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E) a (matrix_linear_prop_of_mvpoly_poly_lem_16 r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem zmod_prop_of_prime_lem_2 (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have zmodDef_48 : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact zmodDef_48 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem matrix_linear_eq_of_prime_zmod_lem_4 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}
    {j : ℕ} {x : ConvexMeasureNs1340 W (j + 1)} {m : ℝ} (hx : CoreArithmeticNs962.MatrixLinearNs2216 x m) {A B : towerBound → ZMod (p ^ (j + 1))}
    (hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    CoreArithmeticNs3666.box (x fun ω => A ω + u * B ω) (x B) = CoreArithmeticNs3666.box (x A) (x B) := by
  have hB : MatrixLinearNs1134 B := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.1 hAB).2.1
  have h_step_hyp_44770 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (convex_measure_eq_lem_4216 ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) h_step_hyp_44770
  rwa [hx.unit u B hB] at key

private theorem matrix_linear_eq_of_prime_zmod_lem_6 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}
    {j : ℕ} {x : ConvexMeasureNs1340 W (j + 1)} {m : ℝ} (hx : CoreArithmeticNs962.MatrixLinearNs2216 x m) {A B : towerBound → ZMod (p ^ (j + 1))}
    (hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) (c : ZMod (p ^ (j + 1))) :
    CoreArithmeticNs3666.box (x fun ω => A ω + c * B ω) (x B) = CoreArithmeticNs3666.box (x A) (x B) := by
  have := zmod_prop_of_prime_lem_2 p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact matrix_linear_eq_of_prime_zmod_lem_4 hx hAB u
  · have hAB' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_11714 hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have matrix_linear_le_lem_796 : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, matrix_linear_eq_of_prime_zmod_lem_4 hx hAB' (-u), matrix_linear_le_lem_796, matrix_linear_eq_of_prime_zmod_lem_4 hx hAB 1]

theorem matrix_linear_eq_of_matrix_zmod_lem_40 (hx : MatrixLinearNs2216 x m) {E : σ → towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) E)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => x (E α) := by
  have h_step_hyp_39880 : ∀ F : σ → towerBound → ZMod (p ^ (j + 1)), (MatrixLinearNs1134 fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ core_arithmetic_prop_lem_1546 ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := convex_measure_exists_lem_52 hx.convex_measure_eq_lem_1910 hF
      MatrixLinearNs2036.ConvexMeasureFlatNs2.convex_measure_eq_lem_3348 ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (N α) E ω) ∧
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (matrix_linear_prop_of_mvpoly_poly_lem_16 (N α) E)) = core_arithmetic_prop_lem_1546 Finset.univ fun α => x (E α)
  have core_arithmetic_exists_lem_1016 : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have artin_galois_le_lem_3434 : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (N α) E) l (fun ω => β * matrix_linear_prop_of_mvpoly_poly_lem_16 (N l) E ω) α := by
        intro α; rw [congrFun (matrix_linear_eq_of_matrix_lem_296 N E l _) α]; congr 1
        funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.mul_sum, mul_assoc]
      simp only [P, artin_galois_le_lem_3434]
      refine ⟨matrix_linear_eq_lem_1042 hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (convex_measure_eq_lem_5068 fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((convex_measure_iff_lem_316.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (N α) E
      have artin_galois_le_lem_3434 : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (matrix_linear_eq_of_matrix_lem_296 N E l _) α]; congr 1
        funext ω; simp [F, matrix_linear_prop_of_mvpoly_poly_lem_16, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : MatrixLinearNs1134 fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        matrix_linear_eq_lem_1042 hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, artin_galois_le_lem_3434]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [h_step_hyp_39880 _ hU l l' hll,
        h_step_hyp_39880 _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        matrix_linear_eq_of_prime_zmod_lem_6 hx (prime_integral_eq_lem hN.1 hll) c]
      congr 1
      refine convex_measure_eq_lem_5068 fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have matrix_linear_le_lem_796 : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [matrix_linear_le_lem_796] using hE, by simp only [matrix_linear_le_lem_796]⟩
  exact (matrix_linear_prop_of_matrix_zmod_lem_10 (n := j) ∅ P hP1 core_arithmetic_exists_lem_1016.1
      (fun N l l' h _ hN => by simpa using core_arithmetic_exists_lem_1016.2 N l l' 1 h hN)
    (fun N l l' h hN => core_arithmetic_exists_lem_1016.2 N l l' _ h hN) M hM (by simp)).2

theorem matrix_linear_mem_lem_1100 (hx : ConvexMeasureStruct116 x) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ l ∈ s, x (matrixLinearDef_1116 ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y := by
  have hU := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_23982 ι g s
  obtain ⟨K, hK, hmem, hN⟩ := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_mem_lem_294 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316.1 hU).2
    (x := fun l : s => x (CoreArithmeticNs962.matrixLinearDef_1116 ι g l)) fun l =>
      ⟨hx.coreArithmeticDef_824 _ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_2434 ι g l),
        PlacedTensorLiouville.MatrixLinearNs370.Eqv.polynomial_rings_exists_lem hx.eqv (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_2434 ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem matrix_linear_eq_of_submodule_zmod_lem_18 (hx : MatrixLinearNs2216 x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (matrix_linear_exists_lem g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, artin_galois_le_lem_3434⟩ := matrix_exists_lem_84 e
  have coe : ∀ (K : Set W.M.F), CoreArithmeticNs488 K → ∀ (g : MatrixLinearNs806 p j) (t : Finset ℕ),
      (∀ l ∈ t, x (matrixLinearDef_1116 ι g l) ∈ K) →
      (core_arithmetic_prop_lem_1546 t fun l => x (matrixLinearDef_1116 ι g l)) = core_arithmetic_prop_lem_1546 Finset.univ fun l : t => x (matrixLinearDef_1116 ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.core_arithmetic_eq_lem_5520 _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := matrix_linear_mem_lem_1100 hx.convex_measure_eq_lem_1910 ι g s
  obtain ⟨K', hK', h_mem_hyp_2002, -⟩ := matrix_linear_mem_lem_1100 hx.convex_measure_eq_lem_1910 ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' h_mem_hyp_2002]
  have mvpoly_poly_coeff_eq_lem_106 : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← mvpoly_poly_coeff_eq_lem_106, hK'.core_arithmetic_eq_lem_5520 i.toEmbedding (u := fun l : s' => x (matrixLinearDef_1116 ι g' l)) fun l _ =>
      h_mem_hyp_2002 _ (i l).2]
  have hE : ∀ α : s, matrixLinearDef_1116 ι g' ↑(i α) = matrix_linear_prop_of_mvpoly_poly_lem_16 (M α) fun β : s => matrixLinearDef_1116 ι g ↑β := by
    intro α
    show sum_eq_lem_32 _ ι ((g' : IsSubmoduleIffPred42 p j ≃ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [artin_galois_le_lem_3434 α, sum_eq_of_zmod_lem_32]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (matrix_linear_eq_of_matrix_zmod_lem_40 hx (core_arithmetic_eq_lem_23982 ι g s) hM).symm

theorem matrix_linear_eq_lem_8062 (hx : MatrixLinearNs2216 x m) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.matrix_linear_eq_of_submodule_zmod_lem_18 hx (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.submodule_zmod_eq_lem_24 hg).symm

theorem matrix_linear_eq_lem_6704 (hx : ConvexMeasureStruct116 x) : ConvexMeasureConeNs14 (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.matrix_linear_mem_lem_1100 hx ι g s
  hN _ (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem matrix_linear_mem_lem_2768 (hx : Eqv x) : V ι x g s ∈ ArtinGaloisNs1492 W ι g := by
  exact ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 core_arithmetic_eq_lem_9846 fun l _ => core_arithmetic_mem_lem_656 (Eqv.polynomial_rings_exists_lem hx (core_arithmetic_eq_lem_2434 ι g l))

theorem matrix_linear_eq_lem_12036 (hx : ConvexMeasureStruct116 x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : ConvexMeasureConeNs2 (matrixLinearDef_1116 ι g i) u) :
    tensorLiouvilleDef_126 (V ι x g s) u = tensorLiouvilleDef_126 (x (matrixLinearDef_1116 ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := matrix_linear_mem_lem_1100 hx ι g s
  set f : ℕ → W.M.F := fun l => x (matrixLinearDef_1116 ι g l)
  set Z := fun ω (l : s.erase i) => matrixLinearDef_1116 ι g l ω
  have hfix : ∀ l, ConvexMeasureConeNs2 (matrixLinearDef_1116 ι g l) (f l) := fun l => Eqv.polynomial_rings_exists_lem hx.eqv (core_arithmetic_eq_lem_2434 ι g l)
  have h_step_hyp_30164 : IsConvexMeasureEqPred184 (matrixLinearDef_1116 ι g i) fun ω (l : ({i} : Finset ℕ)) => matrixLinearDef_1116 ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have h_prod_mem_hyp_4 : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (s.erase i) f) :=
    hN _ (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (convex_measure_eq_lem_7626 (Z := Z) (core_arithmetic_eq_of_disjoint_lem_18 ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    h_prod_mem_hyp_4 (fun _ _ => (convex_measure_eq_zero_lem_578 _).le) (by rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852])
    (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (closed_abs_eq_lem_2 Z).1 fun l hl => ConvexMeasureConeNs2.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (closed_abs_eq_lem_2 Z).1.zero (ConvexMeasureConeNs2.mono (hfix i) h_step_hyp_30164) (ConvexMeasureConeNs2.mono hu h_step_hyp_30164)).2.1
  have hV : V ι x g s = f i ⊞₂ core_arithmetic_prop_lem_1546 (s.erase i) f := by
    change core_arithmetic_prop_lem_1546 s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact convex_measure_eq_lem_5106 hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, CoreArithmeticNs3666.convex_measure_eq_lem_5090]
  simpa [CoreArithmeticNs3666.convex_measure_eq_lem_2438, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] using key

theorem matrix_linear_eq_of_supp_lem_4 (hx : MatrixLinearNs2216 x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    tensorLiouvilleDef_126 (V ι x g s) (ConvexMeasureNs86 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_15524 ι g β).integral_eq_lem_164 _ (matrix_linear_mem_lem_2768 hx.convex_measure_eq_lem_1910.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_2434 ι g l
  rw [PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is.top (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_6690 ι g l),
    PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.matrix_linear_eq_lem_12036 hx.convex_measure_eq_lem_1910 (hβ hl) (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6708 hu.1),
        CoreArithmeticNs3666.convex_measure_eq_lem_500, hx.mass _ hu]

theorem sum_mem_lem_816 : ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (IsMvpolyPolyIdealEqZeroPred12 W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold ConvexMeasureNs86 V; rw [hs]
  refine convex_measure_eq_lem_5068 fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := sum_mem_lem_1868 (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, core_arithmetic_eq_lem_19420] at h2
  rw [h1, h2]

theorem matrix_linear_eq_of_zmod_lem_40 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) {A B : ℕ → towerBound → ZMod (p ^ (j + 1))}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (core_arithmetic_prop_lem_1546 s fun l => x (A l)) ⊞₂ (core_arithmetic_prop_lem_1546 s fun l => y (B l)) = core_arithmetic_prop_lem_1546 s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → towerBound → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω i => Z i ω := by
    have := h.comp (convex_measure_eq_lem_4216 (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨val_fld_588, h_step_hyp_14122⟩ := convex_measure_iff_lem_316.1 IsConvexMeasureExistsPred82
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 h_step_hyp_14122 (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.coreArithmeticDef_824 _ (val_fld_588 (.inl l)), Eqv.polynomial_rings_exists_lem hx.eqv (val_fld_588 (.inl l))⟩
    | inr l => exact ⟨hy.coreArithmeticDef_824 _ (val_fld_588 (.inr l)), Eqv.polynomial_rings_exists_lem hy.eqv (val_fld_588 (.inr l))⟩
  exact (hK.convex_measure_eq_lem_5844 (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem matrix_linear_eq_lem_10944 (hx : MatrixLinearNs2216 x m) {τ : convexMeasureDef_312} (hτ : CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V convexMeasureDef_470 x 1 (Finset.range d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) =
      V convexMeasureDef_400 x 1 (Finset.range d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have h_step_hyp_29540 : ∀ (ι : ℕ ↪ ℕ) l, matrixLinearDef_1116 ι (1 : MatrixLinearNs806 p j) l = artinGaloisDef_50 (p ^ (j + 1)) (ι l) := fun ι l =>
      matrix_linear_eq_lem_716 ι l
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) = V convexMeasureDef_470 (IsMvpolyPolyIdealEqZeroPred12 W : ConvexMeasureNs1340 W (j + 1)) (1 : MatrixLinearNs806 p j)
      (Finset.range d) := by
    rw [← sum_mem_lem_816, (sum_mem_lem_1650 one).1]
  have h_finite_hyp_90 := core_arithmetic_eq_lem_4472 (core_arithmetic_eq_lem_3092 (polynomial_rings_le_lem_14 p j) (Finset.range d))
  have h_eq_hyp_640 := core_arithmetic_eq_lem_11714 h_finite_hyp_90
  rw [hF]
  unfold V
  rw [abs_eq_lem_178, convex_measure_eq_lem_5068 fun l hl => by
    rw [hx.convex_measure_eq_lem_1910.eqv τ _ (core_arithmetic_eq_lem_2434 convexMeasureDef_470 1 l), h_step_hyp_29540, (hτ.2 l hl).1,
      show (fun ω => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l) ω + artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l) ω) =
        fun ω => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l) ω + artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [h_step_hyp_29540]
  rw [matrix_linear_eq_of_zmod_lem_40 hx.convex_measure_eq_lem_1910 convex_measure_eq_lem_1964 (A := fun l ω => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l) ω + artinGaloisDef_50
      (p ^ (j + 1)) (convexMeasureDef_470 l) ω)
      (B := fun l => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l)) h_eq_hyp_640,
    matrix_linear_eq_of_zmod_lem_40 hx.convex_measure_eq_lem_1910 convex_measure_eq_lem_1964 (A := fun l => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 l))
        (B := fun l => artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 l)) h_finite_hyp_90]
  refine convex_measure_eq_lem_5068 fun l hl => hx.abs_eq_lem_1510 _ _ ?_
  exact h_finite_hyp_90.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
