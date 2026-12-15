import Proofs.MatrixLinear.BCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs192MatrixLinearMatrix

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open Matrix Module Complex OptimalSubvarieties OptimalSubvarieties.ArtinGaloisNs2432 OptimalSubvarieties.LT.CoreArithmeticNs2556
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 PolynomialRingsNs660 Lie artinGaloisDef_132)
open OptimalSubvarieties.MatrixLinearNs192 (matrixLinearDef_486 matrix_linear_prop_of_matrix_abs_lem_6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def log_sum_prod_exists_lem (g₁ r₁ g r : ℕ) : (AbelianHeightsNs14 (g₁ + r₁) R × AbelianHeightsNs14 (g + r) R) →ₐ[R] AbelianHeightsNs14 ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => matrixLinearDef_806 p.1 p.2, fun _ _ => (matrix_abs_lt_lem_58 ..).symm⟩, fun _ _ => (matrix_abs_eq_zero_lem_8 ..).symm⟩ matrix_linear_eq_lem_7930 fun _ _ => (core_arithmetic_eq_lem_15854 ..).symm
theorem matrix_abs_lt_lem_2 (A B : AbelianHeightsNs14 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def absDef_12 (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] AbelianHeightsNs14 0 R := AlgHom.ofLinearMap 0 (matrix_abs_lt_lem_2 R _ _) fun _ _ => matrix_abs_lt_lem_2 R _ _
def matrix_linear_le_lem_32 {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def coreArithmeticDef_2492 : (j : ℕ) → (Fin j → AbelianHeightsNs14 (g + r) R) →ₐ[R] AbelianHeightsNs14 (g * j + r * j) R
  | 0 => absDef_12 R _
  | j + 1 => (log_sum_prod_exists_lem R (g * j) (r * j) g r).comp (matrix_linear_le_lem_32 R (coreArithmeticDef_2492 j))
def polynomialRingsDef_2 : (j : ℕ) → (Fin j → AbelianHeightsNs14 g R) →ₐ[R] AbelianHeightsNs14 (g * j) R
  | 0 => absDef_12 R _
  | j + 1 => (log_sum_prod_exists_lem R (g * j) 0 g 0).comp (matrix_linear_le_lem_32 R (polynomialRingsDef_2 j))
variable {R}
theorem inj_eq_lem_402 {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem inj_abs_eq_lem_32 : ∀ j, Function.Injective (coreArithmeticDef_2492 (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := matrix_linear_eq_lem_8598 (g₁ := g * j) (r₁ := r * j) h; inj_eq_lem_402 (inj_abs_eq_lem_32 j this.1) this.2
theorem inj_abs_eq_lem_14 : ∀ j, Function.Injective (polynomialRingsDef_2 (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := matrix_linear_eq_lem_8598 (g₁ := g * j) (r₁ := 0) (r := 0) h; inj_eq_lem_402 (inj_abs_eq_lem_14 j this.1) this.2
theorem abs_eq_lem_926 : ∀ j (A : Fin j → AbelianHeightsNs14 (g + r) R), PolynomialRingsNs660 (coreArithmeticDef_2492 R j A) → ∀ i, PolynomialRingsNs660 (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (matrix_linear_iff_lem_270 (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨abs_eq_lem_926 j (Fin.init A) this.1, this.2⟩
theorem abs_eq_lem_1490 : ∀ j (A : Fin j → AbelianHeightsNs14 g R), (∀ i, PolynomialRingsNs660 (A i)) → PolynomialRingsNs660 (polynomialRingsDef_2 R j A)
  | 0, _, _ => matrix_abs_lt_lem_2 R _ _
  | j + 1, A, h => (matrix_linear_iff_lem_270 (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨abs_eq_lem_1490 j (Fin.init A) fun _ => h _, h _⟩
theorem abs_eq_lem_1482 (c : R) : ∀ j (A : Fin j → AbelianHeightsNs14 (g + r) R), (∀ k, coreArithmeticDef_2492 R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (matrix_linear_iff_lem_36 (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨abs_eq_lem_1482 c j (Fin.init A) this.1, this.2⟩
theorem matrix_linear_eq_zero_lem_456 (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) : artin_galois_mem_lem_1100 (matrixLinearDef_806 A B) = matrixLinearDef_806 (r₁ := 0) (r := 0) (artin_galois_mem_lem_1100 A) (artin_galois_mem_lem_1100 B) :=
  matrix_eq_lem_776 (r₁ := 0) (r := 0) fun u v => by
    have primeDef_258 : ∀ u : artinGaloisDef_1040 g₁ ⊕ artinGaloisDef_1040 g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (coreArithmeticDef_2812 g₁ 0 g 0 u) =
        coreArithmeticDef_2812 g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((core_arithmetic_eq_lem_594 _).trans (congrArg Sum.inl (core_arithmetic_eq_lem_9416 (r₁ := 0) a)))).trans ((core_arithmetic_eq_lem_594 _).trans (congrArg Sum.inl (core_arithmetic_eq_lem_9416 a))).symm,
        (congrArg _ ((core_arithmetic_eq_lem_20332 _).trans (congrArg Sum.inr (core_arithmetic_eq_lem_9416 (r₁ := 0) a)))).trans ((core_arithmetic_eq_lem_20332 _).trans (congrArg Sum.inr (core_arithmetic_eq_lem_9416 a))).symm,
        (congrArg _ ((core_arithmetic_eq_lem_5570 _).trans (congrArg Sum.inl (core_arithmetic_eq_lem_25412 (r := 0) a)))).trans ((core_arithmetic_eq_lem_5570 _).trans (congrArg Sum.inl (core_arithmetic_eq_lem_25412 a))).symm,
        (congrArg _ ((core_arithmetic_eq_lem_4994 _).trans (congrArg Sum.inr (core_arithmetic_eq_lem_25412 (r := 0) a)))).trans ((core_arithmetic_eq_lem_4994 _).trans (congrArg Sum.inr (core_arithmetic_eq_lem_25412 a))).symm]
    refine ((congrArg₂ (matrixLinearDef_806 A B) (primeDef_258 u) (primeDef_258 v)).trans ((core_arithmetic_eq_lem_15326 ..).trans ?_)).trans (core_arithmetic_eq_lem_15326 ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem abs_eq_lem_492 : ∀ j (A : Fin j → AbelianHeightsNs14 (g + r) R), artin_galois_mem_lem_1100 (coreArithmeticDef_2492 R j A) = polynomialRingsDef_2 R j fun i => artin_galois_mem_lem_1100 (A i)
  | 0, _ => matrix_abs_lt_lem_2 R _ _
  | j + 1, A => (matrix_linear_eq_zero_lem_456 (coreArithmeticDef_2492 R j (Fin.init A)) _).trans (congrArg (matrixLinearDef_806 (r₁ := 0) (r := 0) · _) (abs_eq_lem_492 j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem abs_eq_lem_1120 : ∀ j (A : Fin j → AbelianHeightsNs14 (g + r) R), (coreArithmeticDef_2492 R j A).map f = coreArithmeticDef_2492 S j fun i => (A i).map f
  | 0, _ => matrix_abs_lt_lem_2 S _ _
  | j + 1, A => (core_arithmetic_eq_lem_9640 f h (coreArithmeticDef_2492 R j (Fin.init A)) _).trans (congrArg (matrixLinearDef_806 · _) (abs_eq_lem_1120 j _))
theorem abs_eq_lem_1182 : ∀ j (A : Fin j → AbelianHeightsNs14 g R), (polynomialRingsDef_2 R j A).map f = polynomialRingsDef_2 S j fun i => (A i).map f
  | 0, _ => matrix_abs_lt_lem_2 S _ _
  | j + 1, A => (core_arithmetic_eq_lem_9640 (r₁ := 0) (r := 0) f h (polynomialRingsDef_2 R j (Fin.init A)) _).trans (congrArg (matrixLinearDef_806 (r₁ := 0) (r := 0) · _) (abs_eq_lem_1182 j _))
end
theorem inj_eq_lem_556 (A : Fin j → AbelianHeightsNs14 (g + r) ℚ) : toC (coreArithmeticDef_2492 ℚ j A) = coreArithmeticDef_2492 ℂ j fun i => toC (A i) := abs_eq_lem_1120 Rat.cast_zero j A
theorem inj_abs_eq_lem : ∀ j, Function.Injective (matrixLinearDef_486 (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (convex_measure_eq_lem_4402 (g * j) (r * j) g r) _).injective h)
    inj_eq_lem_402 (inj_abs_eq_lem j this.1) this.2.2.2
theorem abs_mem_lem_30 : ∀ j (T : Fin j → ArtinGaloisNs1088 (g + r)), matrixLinearDef_486 j T ∈ absDef_574 (g * j) (r * j) → ∀ i, T i ∈ absDef_574 g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (matrix_linear_iff_lem_672 (matrixLinearDef_486 j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨abs_mem_lem_30 j _ this.1, this.2⟩
theorem matrix_linear_eq_lem_2200 {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem submodule_eq_lem_260 (T : ArtinGaloisNs1088 (g + r)) : tensorLiouvilleDef_70 ⊥ T = OptimalSubvarieties.submoduleDef_14 T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem submodule_abs_le_lem_34 {𝔩 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (o : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) : ∀ Z ∈ core_arithmetic_le_lem 𝔩, matrixLinearDef_1292 T * Z - Z * matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔩 :=
  show core_arithmetic_le_lem 𝔩 ≤ (core_arithmetic_le_lem 𝔩).comap (MatrixLinearNs826.ad (matrixLinearDef_1292 T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : MixedShimura.CoreArithmeticStruct268)
include a
theorem matrix_abs_exists_lem_18 : ∀ j (T : Fin j → ArtinGaloisNs1088 (g + r)), (∀ i, T i ∈ absDef_574 g r) → matrixLinearDef_1292 (matrixLinearDef_486 j T) = coreArithmeticDef_2492 ℂ j fun i => matrixLinearDef_1292 (T i)
  | 0, _, _ => matrix_abs_lt_lem_2 ℂ _ _
  | j + 1, T, h => (core_arithmetic_eq_lem_20520 a.l.val_fld_5166 (matrixLinearDef_486 j (Fin.init T)) _ (matrix_linear_prop_of_matrix_abs_lem_6 (j + 1) T h)).trans (congrArg (matrixLinearDef_806 · _) (matrix_abs_exists_lem_18 j _ fun _ => h _))
theorem matrix_abs_exists_lem_12 : ∀ j, ∀ Z ∈ absDef_574 (g * j) (r * j), ∀ A, matrixLinearDef_1292 Z = coreArithmeticDef_2492 ℂ j A → ∃ T, matrixLinearDef_486 j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := core_arithmetic_eq_lem_17920 (g₁ := g * j) (r₁ := r * j) a.l.val_fld_5166 m h
    obtain ⟨T', rfl⟩ := matrix_abs_exists_lem_12 j s ((matrix_linear_iff_lem_672 s T).1 m).1 _ (matrix_linear_eq_lem_8598 ((core_arithmetic_eq_lem_20520 a.l.val_fld_5166 s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ zmodDef_96 (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem core_arithmetic_eq_lem_236 : ∃ 𝔨, ∀ Z, OptimalSubvarieties.ConvexMeasureNs1540 𝔨 Z ↔ Z ∈ absDef_574 (g * j) (r * j) ∧ ∃ T, matrixLinearDef_486 j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.val_fld_3830 (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (coreArithmeticDef_2492 ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (coreArithmeticDef_2492 ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (inj_eq_lem_556 A).symm⟩) o.2.2
    exact ⟨o.1, matrix_abs_exists_lem_12 a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, convex_measure_iff_lem_52.2 fun f => ⟨convex_measure_iff_lem_52.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (matrix_abs_exists_lem_18 a j T (abs_mem_lem_30 j T m))).trans (abs_eq_lem_1120 f.map_zero j _)).symm⟩⟩
variable {T : Fin j → ArtinGaloisNs1088 (g + r)}
theorem convex_measure_eq_lem_120 {𝔩 : Lie (g * j + r * j)} (o : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 (matrixLinearDef_486 j T)) (i : Fin j) :
    ∃ 𝔨, OptimalSubvarieties.ArtinGaloisNs1668 𝔨 (T i) ∧ ∀ A, A ∈ core_arithmetic_le_lem 𝔨 ↔ coreArithmeticDef_2492 ℂ j (Pi.single i A) ∈ core_arithmetic_le_lem 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((coreArithmeticDef_2492 ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => AbelianHeightsNs14 (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := coreArithmeticDef_2492 ℚ j (Pi.single i A)) (y := coreArithmeticDef_2492 ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, matrix_linear_eq_lem_2200, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ core_arithmetic_le_lem 𝔨 ↔ coreArithmeticDef_2492 ℂ j (Pi.single i A) ∈ core_arithmetic_le_lem 𝔩 := fun A => by
    rw [convex_measure_iff_lem_52, convex_measure_iff_lem_52]
    refine forall_congr' fun f => ?_
    rw [abs_eq_lem_1120 f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : AbelianHeightsNs14 (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := abs_mem_lem_30 j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (coreArithmeticDef_2492 ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using abs_eq_lem_926 j _ s i, c, by simpa only [Pi.single_eq_same] using abs_eq_lem_1482 c j _ t i⟩
  · have := submodule_abs_le_lem_34 o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [matrix_abs_exists_lem_18 a j T m, ← map_mul, ← map_mul, ← map_sub, matrix_linear_eq_lem_2200] at this
theorem matrix_linear_mem_lem_1306 {𝔩 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (o : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T) {Z} (z : Z ∈ core_arithmetic_le_lem 𝔩) : (1 + I • matrixLinearDef_1292 T) * Z * (1 - I • matrixLinearDef_1292 T) ∈ core_arithmetic_le_lem 𝔩 := by
  obtain ⟨-, -, a3⟩ := MatrixLinearNs826.matrix_linear_eq_lem_7238 a.l.val_fld_5166 o.1
  have := sub_mem ((core_arithmetic_le_lem 𝔩).smul_mem I (submodule_abs_le_lem_34 o Z z)) ((core_arithmetic_le_lem 𝔩).smul_mem (2 : ℂ)⁻¹ (submodule_abs_le_lem_34 o _ (submodule_abs_le_lem_34 o Z z)))
  generalize matrixLinearDef_1292 T = K at a3 this
  have polynomial_rings_le_lem_1128 : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, polynomial_rings_le_lem_1128, mul_neg]
  module
open MixedShimura.L (polynomial_rings_eq_lem_2 submodule_iff_lem_34 matrix_linear_eq_lem_2588 matrix_linear_mem_lem_2554) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 (T i)) (d : ∀ i k, matrixLinearDef_1292 (T i) - matrixLinearDef_1292 (T k) ∈ core_arithmetic_le_lem 𝔩) :
    OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.submoduleDef_14 (matrixLinearDef_486 j T) ⊓ polynomial_rings_eq_lem_2 _ _) (matrixLinearDef_486 j T) ≤ (g + r) ^ 2 + ∑ i, OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ OptimalSubvarieties.submoduleDef_14 (T i) ⊓ polynomial_rings_eq_lem_2 g r) (T i) := by
  have m := matrix_linear_prop_of_matrix_abs_lem_6 j T fun i => (o i).1
  have G := matrix_abs_exists_lem_18 a j T fun i => (o i).1
  have b := fun i => (a.l.val_fld_3830 g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (core_arithmetic_eq_lem_19620 (fun i => (OptimalSubvarieties.submoduleDef_14 (T i)).toSubmodule) 𝔩.toSubmodule).map (coreArithmeticDef_2492 ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(OptimalSubvarieties.submoduleDef_14 (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have linear_recurrence_eq_lem_486 : OptimalSubvarieties.submoduleDef_14 (matrixLinearDef_486 j T) ≤ 𝔮 := sInf_le (convex_measure_iff_lem_52.2 fun f => ⟨fun i => (matrixLinearDef_1292 (T i)).map f, fun i => ⟨convex_measure_iff_lem_52.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ convex_measure_iff_lem_52.1 (d i k) f⟩, by rw [G, abs_eq_lem_1120 f.map_zero]; rfl⟩)
  have linear_recurrence_eq_lem_500 : core_arithmetic_le_lem (OptimalSubvarieties.submoduleDef_14 (matrixLinearDef_486 j T) ⊓ polynomial_rings_eq_lem_2 _ _) ≤ (core_arithmetic_eq_lem_19620 (fun i => core_arithmetic_le_lem (OptimalSubvarieties.submoduleDef_14 (T i) ⊓ polynomial_rings_eq_lem_2 g r)) (core_arithmetic_le_lem 𝔩)).map (coreArithmeticDef_2492 ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := linear_recurrence_eq_lem_486 u
      have z := inj_abs_eq_lem_14 j (((abs_eq_lem_492 j A).symm.trans ((submodule_iff_lem_34 a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (submodule_iff_lem_34 a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (inj_eq_lem_556 A).symm⟩)
  have N := matrix_linear_mem_lem_2554 a ((((a.l.val_fld_3830 _ _).2.2 _ m).1).matrix_linear_prop_lem_2132 a.l) (matrix_linear_eq_lem_2588 a m)
  have p := fun i => proj (MatrixLinearNs826.matrix_linear_eq_lem_7238 a.l.val_fld_5166 (o i).1).1 (MatrixLinearNs826.matrix_linear_eq_lem_7238 a.l.val_fld_5166 (o i).1).2.1
  have P : ∀ A, (1 + I • matrixLinearDef_1292 (matrixLinearDef_486 j T)) * coreArithmeticDef_2492 ℂ j A * (1 - I • matrixLinearDef_1292 (matrixLinearDef_486 j T)) =
      coreArithmeticDef_2492 ℂ j fun i => (1 + I • matrixLinearDef_1292 (T i)) * A i * (1 - I • matrixLinearDef_1292 (T i)) := fun A => by
    rw [G, ← map_one (coreArithmeticDef_2492 ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have linear_recurrence_eq_lem_836 : (4 : ℂ) ≠ 0 := by norm_num
  have := finrank_sum_le_of_submodule_lem_6 ((core_arithmetic_le_lem (OptimalSubvarieties.submoduleDef_14 (matrixLinearDef_486 j T) ⊓ polynomial_rings_eq_lem_2 _ _)).comap (coreArithmeticDef_2492 ℂ j).toLinearMap) (ev (matrixLinearDef_486 j T) ∘ₗ (coreArithmeticDef_2492 ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => submodule_abs_mem_lem_20 (𝔩 ⊓ OptimalSubvarieties.submoduleDef_14 (T i) ⊓ polynomial_rings_eq_lem_2 g r) (T i)) (fun A u => by
      have := (proj (MatrixLinearNs826.matrix_linear_eq_lem_7238 a.l.val_fld_5166 m).1 (MatrixLinearNs826.matrix_linear_eq_lem_7238 a.l.val_fld_5166 m).2.1 (coreArithmeticDef_2492 ℂ j A)).1
      rw [P, show (fun i => (1 + I • matrixLinearDef_1292 (T i)) * A i * (1 - I • matrixLinearDef_1292 (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left linear_recurrence_eq_lem_836) fun k A u z i => by
      obtain ⟨B, v, e⟩ := linear_recurrence_eq_lem_500 (matrix_linear_mem_lem_1306 a N u)
      obtain rfl := inj_abs_eq_lem_32 j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [submodule_eq_lem_174]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (convex_measure_iff_lem_52.2 fun f => ⟨⟨convex_measure_iff_lem_52.1 w f, (convex_measure_iff_lem_52.1 (v i).1 f).1⟩, (convex_measure_iff_lem_52.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ linear_recurrence_eq_lem_836]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (linear_recurrence_eq_lem_500.trans LinearMap.map_le_range), ← submodule_eq_lem_174, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem matrix_linear_mem_lem_1750 (m : ∀ i, T i ∈ absDef_574 g r) : artinGaloisDef_132 (tau_2 (matrixLinearDef_486 j T)) = polynomialRingsDef_2 ℝ j fun i => artinGaloisDef_132 (tau_2 (T i)) := by
  have e : ∀ g r, ∀ T ∈ absDef_574 g r, artin_galois_mem_lem_1100 (matrixLinearDef_1292 T) = (artinGaloisDef_132 (tau_2 T)).map ofReal := fun g r T h => by
    rw [(a.l.val_fld_5166 g r T h).2.2.1]
    exact ((a.l.val_fld_388 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (matrix_linear_prop_of_matrix_abs_lem_6 j T m), matrix_abs_exists_lem_18 a j T m, abs_eq_lem_492, abs_eq_lem_1182 ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end MixedShimuraBounds.B
