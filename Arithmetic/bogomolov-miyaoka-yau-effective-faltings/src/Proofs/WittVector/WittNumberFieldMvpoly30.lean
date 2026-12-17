module
public import Proofs.NumberField.NumberFieldPlaceMvpoly80
public import Proofs.MvPolynomial.MvpolyPolyIdeal29
public import Proofs.NumberField.NumberFieldPlaceMvpoly65
import all Proofs.NumberField.NumberFieldPlaceMvpoly65

@[expose] public section

noncomputable section

open aux_sym_4249 NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_349 (aux_sym_7133)

namespace aux_sym_5167.aux_sym_3096

section AuxNs5246
variable {A φ : Type} [CommRing A]

def AuxNs1206 (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : AuxNs2342 p A, ∃ Φ : primeDef_94 p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ submoduleDef_114 p (Z f) (k * p), Φ = aux_decl_236 p (β f) ^ p * r

theorem AuxNs1206.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : AuxNs1206 k Z β) (hk : k ≤ k') :
    AuxNs1206 k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, h_step_6692, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, h_step_6692, fun f => ?_⟩
  obtain ⟨r, hr, h_step_51000⟩ := hΦ f
  exact ⟨r, aux_lem_8859 le_rfl (Nat.mul_le_mul_right p hk) hr, h_step_51000⟩

private def wittMvpolyIdealDef_14 {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (aux_sym_1256.aux_sym_7932 p)) (hx : mvpolyIdealAevalDef_10 I x) : AuxNs2342 p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem mvpoly_ideal_eq_of_witt_lem {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (aux_sym_1256.aux_sym_7932 p)) (hx : mvpolyIdealAevalDef_10 I x) (l : ι) :
    wittMvpolyIdealDef_14 x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [wittMvpolyIdealDef_14]

theorem AuxNs1206.of_mvpoly_ideal_lem_43 {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : AuxNs1206 k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (aux_sym_5944 : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    mvpolyIdealPrimeDef_2 I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, h_step_6692, hΦ⟩ := h p hp (wittMvpolyIdealDef_14 x₀ hx₀)
  choose r hr h_step_51000 using hΦ
  have hrep : ∀ f, AuxNs4421 p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := aux_lem_1092 (aux_sym_5944 f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR h_step_33797 using hrep
  have key : ∀ x (hx : mvpolyIdealAevalDef_10 I x) f, aux_sym_530 p z β R x f = Φ (wittMvpolyIdealDef_14 x hx) := by
    intro x hx f
    rw [h_step_51000 f]
    simp only [aux_sym_530, Pi.mul_apply, Pi.pow_apply, coeff_eq_lem_84, h_step_33797 f, mvpoly_ideal_eq_of_witt_lem]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact h_step_6692

end AuxNs5246

end aux_sym_5167.aux_sym_3096
