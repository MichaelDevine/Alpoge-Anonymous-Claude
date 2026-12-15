module

public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial

namespace CombinatoricsGraphNs30

theorem polynomial_rings_eq_lem_66 {S : Type*} [Semiring S] {g h : BinaryPolynomial →+* S} (h₁ : g (C X) = h (C X))
    (h₂ : g X = h X) : g = h := by
  refine Polynomial.ringHom_ext (fun c => ?_) h₂
  have : g.comp C = h.comp C :=
    Polynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
      ((g.comp C).comp C) ((h.comp C).comp C)) q) h₁
  exact RingHom.congr_fun this c

section Dual

variable (g : E[X])

abbrev polynomialRingsDef_1034 : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) →+* AdjoinRoot g :=
  (TrivSqZeroExt.fstHom (AdjoinRoot g) (AdjoinRoot g) (AdjoinRoot g)).toRingHom

def polynomialRingsDef_1064 (α β : AdjoinRoot g) : BinaryPolynomial →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  eval₂RingHom (eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp
      ((AdjoinRoot.of g).comp ((algebraMap BinaryPolynomial E).comp (algebraMap ℚ BinaryPolynomial))))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι (C X))) + TrivSqZeroExt.inr α))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι X)) + TrivSqZeroExt.inr β)

theorem polynomial_rings_eq_lem_2558 (α β : AdjoinRoot g) (m : BinaryPolynomial) :
    (polynomialRingsDef_1064 g α β m).fst = AdjoinRoot.of g (ι m) := by
  have : (polynomialRingsDef_1034 g).comp (polynomialRingsDef_1064 g α β) = (AdjoinRoot.of g).comp (algebraMap BinaryPolynomial E) :=
    polynomial_rings_eq_lem_66 (by simp [polynomialRingsDef_1064, ι]) (by simp [polynomialRingsDef_1064, ι])
  exact RingHom.congr_fun this m

variable [Fact (Irreducible g)]

theorem polynomial_rings_prop_lem_1354 (α β : AdjoinRoot g) (m : nonZeroDivisors BinaryPolynomial) :
    IsUnit (polynomialRingsDef_1064 g α β m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polynomial_rings_eq_lem_2558, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (AdjoinRoot.of g).injective).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2)

def polynomialRingsDef_526 (α β : AdjoinRoot g) : E →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  IsLocalization.lift (M := nonZeroDivisors BinaryPolynomial) (polynomial_rings_prop_lem_1354 g α β)

theorem polynomial_rings_eq_lem_4072 (α β : AdjoinRoot g) (e : E) : (polynomialRingsDef_526 g α β e).fst = AdjoinRoot.of g e := by
  have : (polynomialRingsDef_1034 g).comp (polynomialRingsDef_526 g α β) = AdjoinRoot.of g :=
    IsLocalization.ringHom_ext (nonZeroDivisors BinaryPolynomial) (RingHom.ext fun m => by
      simp [polynomialRingsDef_526, IsLocalization.lift_eq, polynomial_rings_eq_lem_2558, ι])
  exact RingHom.congr_fun this e

instance witt_eq_lem_2 : CharZero (AdjoinRoot g) :=
  charZero_of_injective_ringHom (AdjoinRoot.of g).injective

def polynomialRingsDef_1014 (u : E) (α β : AdjoinRoot g) : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  TrivSqZeroExt.inl (AdjoinRoot.root g) +
    TrivSqZeroExt.inr ((polynomialRingsDef_526 g α β u).snd / (3 * AdjoinRoot.root g ^ 2))

theorem polynomial_rings_eq_zero_lem_52 (u : E) (hu : u ≠ 0) (hg : g = X ^ 3 - C u) (α β : AdjoinRoot g) :
    g.eval₂ (polynomialRingsDef_526 g α β) (polynomialRingsDef_1014 g u α β) = 0 := by
  have key : (X ^ 3 - C u : E[X]).eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0 := by
    rw [← hg]; exact AdjoinRoot.eval₂_root g
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at key
  have hs : AdjoinRoot.root g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at key
    exact hu key
  rw [congrArg (fun q : E[X] => q.eval₂ (polynomialRingsDef_526 g α β) (polynomialRingsDef_1014 g u α β)) hg]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  ext
  · simp [polynomialRingsDef_1014, polynomial_rings_eq_lem_4072, key]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow, polynomialRingsDef_1014, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_zero, smul_eq_mul, nsmul_eq_mul]
    rw [show Nat.pred 3 = 2 from rfl]
    field_simp
    ring

end Dual

theorem polynomial_rings_ne_zero_of_nat_deg_lem (f : BinaryPolynomial) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ι (f - C (C a)) / ι (f - C (C b)) ≠ 0 := by
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hd
  have coeff_ne_zero_of_val_lem : ∀ c : ℚ, ι (f - C (C c)) ≠ 0 := fun c => by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).2 ?_
    exact (hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)).ne_zero
  exact div_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b)

theorem artin_galois_exists_of_coeff_nat_deg_lem (f : BinaryPolynomial) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree)
    (g : E[X]) [Fact (Irreducible g)] (hg : g = X ^ 3 - C (ι (f - C (C a)) / ι (f - C (C b)))) :
    ∃ Ψ : AdjoinRoot g → AdjoinRoot g →
        AdjoinRoot g →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g),
      (∀ α β z, (Ψ α β z).fst = z) ∧ (∀ α β, (Ψ α β (AdjoinRoot.of g (ι (C X)))).snd = α) ∧
        ∀ α β, (Ψ α β (AdjoinRoot.of g (ι X))).snd = β := by
  set u := ι (f - C (C a)) / ι (f - C (C b))
  have hu : u ≠ 0 := polynomial_rings_ne_zero_of_nat_deg_lem f a b hm hd
  refine ⟨fun α β =>
    AdjoinRoot.lift (polynomialRingsDef_526 g α β) (polynomialRingsDef_1014 g u α β) (polynomial_rings_eq_zero_lem_52 g u hu hg α β),
    fun α β z => ?_, fun α β => ?_, fun α β => ?_⟩
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk]
      change polynomialRingsDef_1034 g _ = _
      rw [hom_eval₂, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
      congr 1
      · exact RingHom.ext fun e => polynomial_rings_eq_lem_4072 g α β e
      · simp [polynomialRingsDef_1014]
  · simp [AdjoinRoot.lift_of, polynomialRingsDef_526, IsLocalization.lift_eq, polynomialRingsDef_1064, ι]
  · simp [AdjoinRoot.lift_of, polynomialRingsDef_526, IsLocalization.lift_eq, polynomialRingsDef_1064, ι]

end CombinatoricsGraphNs30

end Arithmetic2.Deduction.RationalValues
