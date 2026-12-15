import Proofs.PolynomialRings.ArtinGaloisNs2890MatrixLinearNs2246
import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
import Proofs.PolynomialRings.PolynomialRingsNs1370ConvexMeasure686
import Proofs.MatrixLinear.ArtinGaloisNs2890MatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight CoreArithmeticNs3364)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 IsPolynomialRingsExistsPred112 MvpolyPolyStruct118 IsAnalyticExistsPred8)
noncomputable section

structure ArtinGaloisNs2300 (δ n : ℕ) : Type 1 where
  K : Type
  [polynomialRingsDef_528 : Field K]
  [sum_exists_of_lin_indep_lem : NumberField K]
  f : PolynomialRingsNs582 K δ
  σ : K →+* ArtinGaloisStruct462
  (D J : ℕ)
  C : MvpolyPolyStruct234 f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) ArtinGaloisStruct462
  (U τ : ℝ)
  matrix_linear_mem_of_mvpoly_poly_lem_134 : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, AbelianHeightsNs112 τ (C.X j)
  schemes_curves_prop_lem_1272 : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] ArtinGaloisNs2300.polynomialRingsDef_528 ArtinGaloisNs2300.sum_exists_of_lin_indep_lem
structure ArtinGaloisNs56 (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, ArtinGaloisNs2300 δ n
  j₀ : ℕ → ℕ
  coreArithmeticDef_804 : ∀ i, ∀ᶠ n in convexMeasureDef_686, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev matrix_linear_eq_of_mvpoly_poly_lem_4 : CoreArithmeticNs3364 := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := matrix_linear_eq_of_mvpoly_poly_lem_4.Q
instance : Algebra ArtinGaloisStruct462 Q := (fun σ : CoreArithmeticNs3364 => (inferInstance : Algebra ArtinGaloisStruct462 σ.Q)) matrix_linear_eq_of_mvpoly_poly_lem_4
def MatrixLinearNs796 (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in convexMeasureDef_686, affineHeight ![1, IsMvpolyPolyCoeffEventuallyPred a n] ≤ c * (D n : ℝ) ^ c * w n
def coreArithmeticDef_20 (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | MatrixLinearNs796 D w a}
abbrev PolynomialRingsNs244 : Type := Projectivization ArtinGaloisStruct462 (Fin 2 → ArtinGaloisStruct462)
abbrev CoreArithmeticNs226 : Type := Germ convexMeasureDef_686 PolynomialRingsNs244
def CoreArithmeticNs226.at (a : CoreArithmeticNs226) (n : ℕ) : PolynomialRingsNs244 := IsMvpolyPolyCoeffEventuallyPred a n
def IsDerivEqZeroPred10 (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) (t : Fin 2 → ArtinGaloisStruct462) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace ArtinGaloisNs56
variable {δ : ℕ} (S : ArtinGaloisNs56 δ)
def core_arithmetic_eq_of_matrix_lem_476 (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.core_arithmetic_eq_of_matrix_lem_476 n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : MatrixLinearNs2040 ArtinGaloisStruct462 1 := map (S.d n).σ (((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).ι i)
def linear_recurrence_eq_lem_476 : Subfield Q := Subfield.closure {a | ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred a n ∈ (S.d n).σ.range}
abbrev PolynomialRingsStruct14 : Type := algebraicClosure S.linear_recurrence_eq_lem_476 Q
instance : IsAlgClosed S.PolynomialRingsStruct14 := (algebraicClosure.isAlgClosure S.linear_recurrence_eq_lem_476 Q).isAlgClosed
def mvpolyPolyDef_32 : Subfield S.PolynomialRingsStruct14 :=
  (coreArithmeticDef_20 (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.PolynomialRingsStruct14 Q)
def sum_iff_lem {τ : Type} (n : ℕ) (A : MvPolynomial τ S.PolynomialRingsStruct14) : MvPolynomial τ ArtinGaloisStruct462 := val_mem_lem n (map (algebraMap S.PolynomialRingsStruct14 Q) A)
def PolynomialRingsNs202 (f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2) : Prop := f.d = δ ∧ ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (MatrixLinearNs848 → S.PolynomialRingsStruct14) := {z | ∀ᶠ n in convexMeasureDef_686, ∃ t ∈ (S.d n).C.X (S.core_arithmetic_eq_of_matrix_lem_476 n j),
  suppCoeffDef n (fun i => (z i : Q)) = Sum.elim (IsConvexMeasureExistsPred2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : CoreArithmeticNs226) (i : Fin 3) : Q := ((fun n => IsConvexMeasureExistsPred2 (S.ι n j) (a.at n).rep i : ℕ → ArtinGaloisStruct462) : Q)
def φ (j : ℤ) (a : CoreArithmeticNs226) : CoreArithmeticNs226 := ((fun n => Projectivization.mk ArtinGaloisStruct462 _
  ((((S.d n).C.φ (S.core_arithmetic_eq_of_matrix_lem_476 n j)).map (S.d n).σ).polynomial_rings_ne_zero_lem_482 (a.at n).rep_nonzero) : ℕ → PolynomialRingsNs244) : CoreArithmeticNs226)
def N (j : ℤ) (s : Set CoreArithmeticNs226) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset PolynomialRingsNs244, (∀ᶠ n in convexMeasureDef_686, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in convexMeasureDef_686, a.at n ∈ T n
def Z₂ (j : ℤ) (A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2) : Set CoreArithmeticNs226 := {a | ∀ᶠ n in convexMeasureDef_686, IsDerivEqZeroPred10 (bind₁ (S.ι n j) (S.sum_iff_lem n A)) (a.at n).rep}
def ArtinGaloisNs1860 : Prop := Tendsto (fun n => S.m n 0) convexMeasureDef_686 atTop
end ArtinGaloisNs56

def MatrixLinearNs1428 (P : ∀ {δ : ℕ} (S : ArtinGaloisNs56 δ), PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2 → Prop) : Prop := ∀ δ (S : ArtinGaloisNs56 δ) f, S.PolynomialRingsNs202 f → P S f

def IsPolynomialRingsExistsPred154 : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (ArtinGaloisNs2300 δ n)) → ∃ (S : ArtinGaloisNs56 δ) (f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2), S.PolynomialRingsNs202 f
def IsPolynomialRingsEqPred1350 : Prop := MatrixLinearNs1428 fun S f => ArtinGaloisNs1262 S.mvpolyPolyDef_32 ∧ ¬ IsPolynomialRingsExistsPred112 S.mvpolyPolyDef_32 f.d f.F
def IsPolynomialRingsEqPred1480 : Prop := MatrixLinearNs1428 fun S f => ∀ j, FinrankStruct108 f (S.Y j)
def IsSuppCoeffTotDegExistsPred : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : ArtinGaloisNs2300 δ n), c ≤ n → ∀ (q : MatrixLinearNs2040 ArtinGaloisStruct462 2) (H : ℝ) (j r : ℕ) (t : ArtinGaloisStruct14 ArtinGaloisStruct462 1),
  PolynomialRingsNs232 q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  affineHeight (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).IsConvexMeasureExistsPred2 t)) q = 0 → affineHeight t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def IsPolynomialRingsEqPred1096 : Prop := MatrixLinearNs1428 fun S f => MatrixLinearNs1090 f S.mvpolyPolyDef_32 (S.Y 0)
def IsPolynomialRingsExistsPred298 : Prop := MatrixLinearNs1428 fun S f => (S.ArtinGaloisNs1860 → LinearRecurrenceNs12 (S.Y 0)) ∧ (¬ S.ArtinGaloisNs1860 → ∃ b m ι q φ, ConvexMeasureCalculusNs f S.mvpolyPolyDef_32 b m ι q φ fun j => S.Y j)
def IsTendstoPrimeCardEventuallyPred : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → MatrixLinearNs2040 ArtinGaloisStruct462 1) (q : ℕ → MatrixLinearNs2040 ArtinGaloisStruct462 2),
  (∀ n, CoreArithmeticInjNs2 (m n) (ι n) (q n)) → Tendsto m convexMeasureDef_686 atTop → ∀ A : MatrixLinearNs2040 Q 2, PolynomialRingsNs232 A → ArtinGaloisNs846 (Subfield.closure s) A →
  (∀ B, PolynomialRingsNs232 B → ArtinGaloisNs846 (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in convexMeasureDef_686, ∃ T : Finset PolynomialRingsNs244, T.card ≤ C * m n ∧
    ∀ a : PolynomialRingsNs244, eval (IsConvexMeasureExistsPred2 (ι n) a.rep) (val_mem_lem n A) = 0 → eval (IsConvexMeasureExistsPred2 (ι n) a.rep) (val_mem_lem n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in convexMeasureDef_686, ∃ T : Finset PolynomialRingsNs244, T.card ≤ C * m n ∧ ∀ a : PolynomialRingsNs244, IsDerivEqZeroPred10 (bind₁ (ι n) (val_mem_lem n A)) a.rep → a ∈ T)
def IsPolynomialRingsExistsPred22 : Prop := MatrixLinearNs1428 fun S f => S.ArtinGaloisNs1860 → ∃ e, CoreArithmeticNs418 f S.p S.φ e S.N S.Z₂
def IsAbsExistsPred302 : Prop := MatrixLinearNs1428 fun S f => S.ArtinGaloisNs1860 → ∃ O, CoreArithmeticNs930 f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def IsPolynomialRingsEqPred1594 : Prop := AbelianHeightsNs372.IsFinrankCardLePred2 → IsPolynomialRingsEqPred1480
def IsPolynomialRingsEqPred1282 : Prop := IsPolynomialRingsNeZeroPred12 → IsSuppCoeffTotDegExistsPred
def IsPolynomialRingsEqPred142 : Prop := PrimeBijStruct → MvpolyPolyStruct118 → IsAnalyticExistsPred8 → IsSuppCoeffTotDegExistsPred → IsPolynomialRingsEqPred1096
def IsPolynomialRingsEqPred36 : Prop := IsPolynomialRingsNeZeroPred12 → IsPolynomialRingsEqPred1480 → IsPolynomialRingsExistsPred298
def IsPolynomialRingsEqPred882 : Prop := ArtinGaloisStruct196 → IsPolynomialRingsNeZeroPred12 → IsTendstoPrimeCardEventuallyPred
def IsPolynomialRingsEqPred1674 : Prop := PrimeBijStruct → IsPolynomialRingsNeZeroPred12 → IsTendstoPrimeCardEventuallyPred → IsPolynomialRingsExistsPred22
def IsPolynomialRingsEqPred1036 : Prop := IsPolynomialRingsNeZeroPred12 → IsAbsExistsPred302

theorem polynomial_rings_prop_lem_554 (w : IsPolynomialRingsExistsPred154) (e : IsPolynomialRingsEqPred1350) (fx : IsPolynomialRingsEqPred1480) (t : IsPolynomialRingsEqPred1096) (b : IsPolynomialRingsExistsPred298) (n : IsPolynomialRingsExistsPred22) (s : IsAbsExistsPred302) (h7 : IsMatrixLinearEqPred1306) (g : PolynomialRingsNs1888) (p : ArtinGaloisStruct596)
    (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred502) : IsFinrankExistsPred148 := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, fun ⟨g', h⟩ => polynomial_rings_exists_lem_148 g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.ArtinGaloisNs1860
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (core_arithmetic_eq_lem_23628 _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
