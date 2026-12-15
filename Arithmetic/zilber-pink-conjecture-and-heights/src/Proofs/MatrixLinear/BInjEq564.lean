import Proofs.MatrixLinear.BLogSumProd
import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear486
import Proofs.MatrixLinear.MatrixLinearNs812NormExists136

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs812 MixedShimura MixedShimura.L MixedShimura.CoreArithmeticNs3622
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088)
open OptimalSubvarieties (absDef_574)
variable {g r j : ℕ} {B : CoreArithmeticNs3622 g} {B' : CoreArithmeticNs3622 (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b' : Fin B'.CoreArithmeticNs3580.n → AbelianHeightsNs14 (g * j) ℤ}

theorem inj_eq_lem_564 {R : Type} : Function.Injective (PureShimuraBounds.U.matrixLinearDef_486 (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [PureShimuraBounds.U.matrixLinearDef_486, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem matrix_linear_eq_lem_14126 {R : Type} (z : IsPolynomialRingsEqPred490 B'.D.n R) : PureShimuraBounds.U.matrixLinearDef_486 e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem matrix_linear_eq_lem_2918 {R : Type} {n : ℕ} {B : CoreArithmeticNs3622 n} {z w : IsPolynomialRingsEqPred490 B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → IsPolynomialRingsEqPred490 B.E.n R} {z z' : IsPolynomialRingsEqPred490 B'.E.n R}
variable (e b b') in
def PolynomialRingsNs756 {R : Type} [Field R] (x : Fin j → IsPolynomialRingsEqPred490 B.E.n R) (z : IsPolynomialRingsEqPred490 B'.E.n R) : Prop :=
  core_arithmetic_le_lem_14 R b' (z ∘ (B'.e ∘ .inl)) = polynomialRingsDef_2 R j (fun i => core_arithmetic_le_lem_14 R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = PureShimuraBounds.U.matrixLinearDef_486 e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem matrix_eq_lem_1056 {n g : ℕ} (b : Fin n → AbelianHeightsNs14 g ℤ) (f : R →+ S) (x : IsPolynomialRingsEqPred490 n R) : core_arithmetic_le_lem_14 S b (f ∘ x) = (core_arithmetic_le_lem_14 R b x).map f := by
  ext p q
  simp only [witt_subspace_eq_lem_3044, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem PolynomialRingsNs756.map (h : PolynomialRingsNs756 e b b' x z) (f : R →+ S) : PolynomialRingsNs756 e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(matrix_eq_lem_1056 b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((abs_eq_lem_1182 f.map_zero j _).trans
    (congrArg _ (funext fun _ => (matrix_eq_lem_1056 b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : MatrixLinearNs1644 B.CoreArithmeticNs3580 b B.π) (m' : MatrixLinearNs1644 B'.CoreArithmeticNs3580 b' B'.π)
include m' in
theorem PolynomialRingsNs756.cont_eq_zero_lem (h : PolynomialRingsNs756 e b b' x z) (h' : PolynomialRingsNs756 e b b' x z') : z = z' := matrix_linear_eq_lem_2918 (m'.lin_indep_inj_eq_lem_2 (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem PolynomialRingsNs756.inj (h : PolynomialRingsNs756 e b b' x z) (h' : PolynomialRingsNs756 e b b' x' z) : x = x' := funext fun i =>
  matrix_linear_eq_lem_2918 (m.lin_indep_inj_eq_lem_2 (congrFun (inj_abs_eq_lem_14 j (h.1.symm.trans h'.1)) i)) (congrFun (inj_eq_lem_564 (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem PolynomialRingsNs756.matrix_linear_le_of_matrix_lem_2 (p : PureShimuraBounds.U.PolynomialRingsNs922 e) (h : PolynomialRingsNs756 e b b' x z) (h' : PolynomialRingsNs756 e b b' x' z') :
    PolynomialRingsNs756 e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [matrix_linear_eq_lem_8366 B'.card_prod_le_lem_40, m'.matrix_linear_le_of_matrix_lem_2, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [matrix_linear_eq_lem_8366 B.card_prod_le_lem_40, m.matrix_linear_le_of_matrix_lem_2]; rfl), by
  rw [matrix_linear_eq_lem_1284 B'.card_prod_le_lem_40, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (matrix_linear_eq_lem_1284 B.card_prod_le_lem_40 _ _ _).symm)⟩
variable (e R) in
theorem matrix_linear_exists_lem_626 : ∃ t : (Fin j → IsPolynomialRingsEqPred490 B.E.n R) →ₗ[R] IsPolynomialRingsEqPred490 B'.E.n R, ∀ x, PolynomialRingsNs756 e b b' x (t x) := by
  choose s hs using fun x : Fin j → IsPolynomialRingsEqPred490 B.E.n R => m'.matrix_linear_exists_lem_398 (abs_eq_lem_1490 j (fun i => core_arithmetic_le_lem_14 R b (x i ∘ (B.e ∘ .inl))) fun _ => m.complexAnalyticDef_30 _)
  obtain ⟨t, h⟩ : ∃ t : _ → IsPolynomialRingsEqPred490 B'.E.n R, ∀ x, PolynomialRingsNs756 e b b' x (t x) :=
    ⟨fun x => card_abs_prod_le_lem B'.e (s x) _, fun x => ⟨(congrArg _ (tensorLiouvilleDef_136 _ _)).trans (hs x), tensorLiouvilleDef_94 _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).cont_eq_zero_lem m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).cont_eq_zero_lem m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (core_arithmetic_le_lem_14 R b) c (x i ∘ _)).symm)
end
theorem matrix_linear_eq_lem_12378 (a : CoreArithmeticStruct268) (p : PureShimuraBounds.U.PolynomialRingsNs922 e) : ∃ q t, MatrixLinearNs596 (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ absDef_574 g r) → B'.IsMatrixLinearLePred (MixedShimuraBounds.matrixLinearDef_486 e x) = t fun i => B.IsMatrixLinearLePred (x i) := by
  obtain ⟨b, -, m⟩ := matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨b', -, m'⟩ := matrix_linear_exists_lem_520 B'.sum_prod_eq_lem_184
  obtain ⟨q, hq⟩ := matrix_linear_exists_lem_626 e ℚ m m'
  obtain ⟨t, ht⟩ := matrix_linear_exists_lem_626 e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).matrix_linear_le_of_matrix_lem_2 m m' p (hq y)).cont_eq_zero_lem m' (hq _),
    fun x y => ((ht x).matrix_linear_le_of_matrix_lem_2 m m' p (ht y)).cont_eq_zero_lem m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).cont_eq_zero_lem m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).cont_eq_zero_lem m' (ht _)⟩, fun x h => PolynomialRingsNs756.cont_eq_zero_lem m' ⟨?_,
      (tensorLiouvilleDef_94 _ _).trans (congrArg (PureShimuraBounds.U.matrixLinearDef_486 e) (funext fun i => (tensorLiouvilleDef_94 (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := matrix_linear_mem_lem_1750 a h
  rw [m'.artinGaloisDef_132 (OptimalSubvarieties.tau_2 _) (OptimalSubvarieties.MatrixLinearNs192.matrix_linear_prop_of_matrix_abs_lem_6 j _ h).2, funext fun i => m.artinGaloisDef_132 (OptimalSubvarieties.tau_2 _) (h i).2] at c
  simp only [coreArithmeticDef_2308, tensorLiouvilleDef_136]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (polynomialRingsDef_2 ℝ j) (2 : ℝ) fun i => core_arithmetic_le_lem_14 ℝ b (B.π (OptimalSubvarieties.tau_2 (x i).1))))
theorem matrix_linear_eq_lem_12746 {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem core_arithmetic_eq_lem_17920 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) : MatrixLinearNs1632 := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, MixedShimuraBounds.matrixLinearDef_486 e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨abs_mem_lem_30 j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨OptimalSubvarieties.MatrixLinearNs192.matrix_linear_prop_of_matrix_abs_lem_6 j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := matrix_linear_eq_lem_12378 (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (inj_abs_eq_lem j (congrArg Prod.fst h)) i) 
      (congrFun (inj_eq_lem_564 (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := core_arithmetic_eq_lem_236 (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨matrix_linear_mem_lem_1662 m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (matrix_linear_eq_lem_14126 _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, matrix_linear_mem_lem_328 m, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩
  · have m := (X x).1 (matrix_linear_mem_lem_1662 o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := convex_measure_eq_lem_120 a o.1 i
    obtain ⟨k, n', h'⟩ := L.convex_measure_eq_lem_120 (f x (fun i => (m i).1) ▸ o.2) (matrix_linear_mem_lem_328 (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (OptimalSubvarieties.matrixLinearDef_1292 z.1 - OptimalSubvarieties.matrixLinearDef_1292 (x i).1 ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔨 ↔
        OptimalSubvarieties.matrixLinearDef_1292 (MixedShimuraBounds.matrixLinearDef_486 e (Function.update x i z)).1 - OptimalSubvarieties.matrixLinearDef_1292 (MixedShimuraBounds.matrixLinearDef_486 e x).1 ∈ OptimalSubvarieties.core_arithmetic_le_lem l.1) ∧ (B.IsMatrixLinearLePred z - B.IsMatrixLinearLePred (x i) ∈ matrixLinearDef_666 k ↔
        B'.IsMatrixLinearLePred (MixedShimuraBounds.matrixLinearDef_486 e (Function.update x i z)) - B'.IsMatrixLinearLePred (MixedShimuraBounds.matrixLinearDef_486 e x) ∈ matrixLinearDef_666 l.2) := fun u => ⟨by
      rw [h, ← matrix_linear_eq_lem_12746 (fun z : B.P r => OptimalSubvarieties.matrixLinearDef_1292 z.1), map_sub, ← matrix_abs_exists_lem_18 a j _ fun i => (u i).1, ← matrix_abs_exists_lem_18 a j _ fun i => (m i).1]; rfl, by
      rw [h', ← matrix_linear_eq_lem_12746, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨matrix_linear_mem_lem_1662 v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, matrix_linear_mem_lem_328 ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (matrix_linear_mem_lem_1662 v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, matrix_linear_mem_lem_328 s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((matrix_linear_eq_lem_12872 a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => matrix_linear_mem_lem_1662 (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((matrix_linear_exists_lem_1524 a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (matrix_linear_exists_lem_1524 a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ matrix_linear_mem_lem_328 ((X x).2 m))
    have matrix_linear_eq_lem_9940 : ∑ i, OptimalSubvarieties.finrankDef_12 (l.1 ⊓ OptimalSubvarieties.submoduleDef_14 (x i).1 ⊓ polynomial_rings_eq_lem_2 g r) (x i).1 + ∑ i, B.E.finrankDef_12 (mvpoly_poly_le_of_submodule_lem l ⊓ B.E.submoduleDef_14 (B.IsMatrixLinearLePred (x i))) (B.IsMatrixLinearLePred (x i)) ≤
        ∑ i, finrankDef_12 (l ⊓ tensorLiouvilleDef_70 ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [submodule_mem_lem_382 a (l := l ⊓ tensorLiouvilleDef_70 ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← submodule_eq_lem_260]
      exact add_le_add le_rfl (matrix_linear_le_lem_1338 a d y (s r) (n i))
    rw [matrix_linear_eq_lem_10394 a d (s _) ((X x).2 m), submodule_eq_lem_260, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end MixedShimuraBounds.B
