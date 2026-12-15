import Proofs.CoreArithmetic.CoreArithmeticNs3984PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs2060
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
section
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l}
theorem core_arithmetic_eq_lem_7884 (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (σ : MatrixLinearNs1452.Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => IsPolynomialRingsEqPred380 H c := by
  obtain ⟨c, -, h⟩ := σ.core_arithmetic_le_lem_1712
  obtain ⟨c', -, h'⟩ := artinGaloisDef_260 n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have matrixLinearDef_580 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → MatrixLinearNs1452.ConvexMeasureSitesNs2 c' (⊤ : Subring R) := fun u =>
    (matrixLinearDef_580 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : CoreArithmeticNs1920 n R}, IsUnit ((c + c').factorial : R) → g ∈ MatrixLinearNs1452.G H Λ ⊤ →
      IsArtinGaloisNeZeroPred6 H Λ g ∧ g⁻¹ ∈ MatrixLinearNs1452.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.matrix_linear_prop_lem_1686 m, fun i j z => by_contra fun k => z (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1222 m i j k)⟩,
    ((h _ u).1.matrix_linear_exists_lem_162 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((linear_recurrence_eq_lem_872 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (polynomial_rings_prop_lem_392 a τ).1
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 (h _ u').1.two] at q'
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 t] at q
  obtain ⟨δ, ⟨d1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩, -⟩ := (q 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  have mp : ∀ {δ : CoreArithmeticNs1920 n ℤ} {g k : CoreArithmeticNs1920 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, MatrixLinearNs1452.matrix_surj_le_lem τ t linear_recurrence_eq_lem_486, mp linear_recurrence_eq_lem_500⟩ ⟨d2, _, mul_mem (MatrixLinearNs1452.matrix_surj_le_lem τ t linear_recurrence_eq_lem_320) m, by
    rw [← mul_assoc, ← mp linear_recurrence_eq_lem_844, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from matrix_eq_lem_2352 (matrixLinearDef_580 u).isRegular (by
    rw [linear_recurrence_eq_lem_500, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, linear_recurrence_eq_lem_844, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (a1 u linear_recurrence_eq_lem_320).1)])]
  exact mul_mem (a1 u linear_recurrence_eq_lem_320).2 linear_recurrence_eq_lem_486
end
variable {p m m' : ℕ} {e : Loc p} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : CoreArithmeticNs812 e.s.N m R} {b : CoreArithmeticNs812 e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : CoreArithmeticNs1920 e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : CoreArithmeticNs1920 e.s.N R}
variable (v : MatrixLinearNs1720 p e.w.V)
include v
variable (K : WittSubspaceNs754 p e.H e.μ Λ)
include K
variable (o : a.ConvexMeasureSitesNs2 p e.H e.μ Λ)
include o
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
