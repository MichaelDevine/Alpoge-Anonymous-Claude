import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.PolynomialRings.PolynomialRingsNs52DegStruct8
import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsSubstitutSubstitutionPolynomialRingsE
import Proofs.WittSubspace.WittSubspaceNs10FinrankLe226

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060
open MvPolynomial NumberField Module Arithmetic2.V
open Arithmetic2.V.WittSubspaceNs60 (specialize)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1166 (mvpoly_poly_inj_le_lem_8 polynomial_rings_prop_of_mvpoly_poly_lem_916 polynomial_rings_prop_lem_1102)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.LinearRecurrenceNs88 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 polynomial_rings_prop_of_mvpoly_poly_lem_300 witt_subspace_prop_of_mvpoly_poly_lem_190)
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs218 (polynomial_rings_prop_of_mvpoly_poly_lem_1020)
open Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs (polynomial_rings_eq_of_mvpoly_poly_lem_540 polynomial_rings_eq_of_mvpoly_poly_lem_98)

variable {γ α β σ μ : Type}

def mvpolyPolyAbsDef_70 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1220 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvpolyPolyAbsDef_70 den num e E mon q) =
      mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : MvpolyPolyAbsStruct α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have matrix_linear_le_lem_250 : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (P : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have matrix_linear_le_lem_796 : specialize c (1 : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, hmul, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, matrix_linear_le_lem_250, hmul, deriv_coeff_nat_deg_le_lem_6, matrix_linear_le_lem_796, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, matrix_linear_le_lem_250, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ MvpolyPolyAbsStruct α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      polynomial_rings_eq_of_mvpoly_poly_lem_98]
    simp

theorem mvpoly_poly_eq_lem_34 {τ : Type} : Bounded2 0 (1 : MvPolynomial τ ℤ) := by
  have h := polynomial_rings_prop_lem_1102 (τ := τ) 0
  simpa using h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) (m : ℕ) :
    Bounded2 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (mvpoly_poly_eq_lem_34 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_688 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded2 g den) (hnum : ∀ l, Bounded2 g (num l))
    (hE : E ≤ g) (h_step_hyp_18768 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded2 (g * g + g + 4) (mvpolyPolyAbsDef_70 den num e E mon q) := by
  have h_le_hyp_1616 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden) (mvpoly_poly_inj_le_lem_8 _))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hnum l))))
  · simp only [mvpolyPolyAbsDef_70]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le (1 + g * E)) mvpoly_poly_eq_lem_34) h1
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 1 + g * E + 1) (mvpoly_poly_inj_le_lem_8 _)) h2)
  · simp only [mvpolyPolyAbsDef_70]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (polynomial_rings_prop_lem_1102 (mon i)))
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ MvpolyPolyAbsStruct α β μ))
    have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by have := h_step_hyp_18768 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 + 1 ≤ g + 1) h2)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ g + 1 + 1) (mvpoly_poly_inj_le_lem_8 _)) h3)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_600 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem log_eq_lem_20 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    logNorm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold logNorm Arithmetic2.artinGaloisDef
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {x : WittSubspaceNs46 p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060
