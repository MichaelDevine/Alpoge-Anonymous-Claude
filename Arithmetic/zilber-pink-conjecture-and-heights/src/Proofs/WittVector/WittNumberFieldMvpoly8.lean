import Proofs.NumberField.NumberFieldPlaceMvpoly22
import Proofs.MvPolynomial.MvpolyFinsetCard6
import Proofs.NumberField.NumberFieldMvpolyMatrix51
import Proofs.MvPolynomial.MvpolyRingHomAevalEq2
import Proofs.NumberField.NumberFieldPlaceFinrankLe3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987
open MvPolynomial NumberField Module aux_sym_5167.V
open aux_sym_5167.V.aux_sym_309 (specialize)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3465 (mvpoly_lem_226 aux_lem_27481 aux_lem_17869)
open aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs3550 (aux_lem_33424 aux_lem_8754 aux_sym_6714)
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs1390 (aux_sym_10023)
open aux_sym_5167.V.aux_sym_309.AuxNs5257 (eq_of_mvpoly_lem_119 eq_of_mvpoly_lem_22)

variable {γ α β σ μ : Type}

def mvpolyDef_288 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem of_mvpoly_lem_392 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvpolyDef_288 den num e E mon q) =
      mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : auxDef_117 α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have aux_sym_1264 : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have aux_sym_5406 : ∀ (P : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have aux_sym_3753 : specialize c (1 : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, hmul, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, aux_sym_1264, hmul, aux_sym_5406, aux_sym_3753, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, aux_sym_1264, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ auxDef_117 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      eq_of_mvpoly_lem_22]
    simp

theorem aux_sym_413 {τ : Type} : aux_sym_388 0 (1 : MvPolynomial τ ℤ) := by
  have h := aux_lem_17869 (τ := τ) 0
  simpa using h

theorem aux_lem_9332 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) (m : ℕ) :
    aux_sym_388 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (aux_sym_413 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact aux_lem_8754 ih hP

theorem of_mvpoly_lem_261 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : aux_sym_388 g den) (hnum : ∀ l, aux_sym_388 g (num l))
    (hE : E ≤ g) (h_step_16576 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    aux_sym_388 (g * g + g + 4) (mvpolyDef_288 den num e E mon q) := by
  have h_step_6029 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvpolyDef_288]
    exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_lem_8754 (aux_sym_10023 _ hden) (mvpoly_lem_226 _))
      (aux_sym_6714 (by omega) (aux_sym_10023 _ (hnum l))))
  · simp only [mvpolyDef_288]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ auxDef_117 α β μ))
      (aux_lem_9332 (aux_sym_10023 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := aux_lem_33424 (aux_sym_6714 (Nat.zero_le (1 + g * E)) aux_sym_413) h1
    exact aux_sym_6714 (by omega) (aux_lem_27481 (aux_sym_6714 (by omega : 1 ≤ 1 + g * E + 1) (mvpoly_lem_226 _)) h2)
  · simp only [mvpolyDef_288]
    have h1 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ auxDef_117 α β μ))
      (aux_sym_10023 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (aux_lem_17869 (mon i)))
    have h2 := aux_lem_8754 (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ auxDef_117 α β μ))
      (mvpoly_lem_226 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ auxDef_117 α β μ))
    have h3 := aux_lem_33424 (aux_sym_6714 (by have := h_step_16576 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (aux_sym_6714 (by omega : 1 + 1 ≤ g + 1) h2)
    exact aux_sym_6714 (by nlinarith) (aux_lem_27481 (aux_sym_6714 (by omega : 1 ≤ g + 1 + 1) (mvpoly_lem_226 _)) h3)

theorem eq_of_mvpoly_ring_hom_lem_28 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem log_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    aux_sym_4393 (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold aux_sym_4393 aux_sym_5167.aux_sym_17
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_ne_zero_lem_13 {p : ℕ} [Fact p.Prime] {x : AuxNs265 p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987
