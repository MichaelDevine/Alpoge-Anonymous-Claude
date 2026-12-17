module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem of_mvpoly_lem_141 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (mvpolyDef_159 p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [mvpolyDef_159, coeff_map, h0]

private theorem mvpoly_lem_146 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem aux_lem_29457 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {δ : ℕ} (c : aux_sym_7328 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem exists_of_mvpoly_zmod_lem {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (AuxNs4987 p l m Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w := by
  have h0 := mvpoly_lem_146 (of_mvpoly_lem_141 (p := p) hΦ) 0
  have h1 := mvpoly_lem_146 (of_mvpoly_lem_141 (p := p) hΦ) 1
  have e0 : aux_sym_5167.AuxNs191.wt a b 0 = a := rfl
  have e1 : aux_sym_5167.AuxNs191.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (aux_lem_29457 _ h0).add (aux_lem_29457 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : AuxNs4987 p 0 m Φ = C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Φ) := by simp [AuxNs4987]
      rw [this]
      exact aux_lem_29457 _ h1
    · refine ⟨δ - a, ?_⟩
      have : AuxNs4987 p l 0 Φ = C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Φ) := by simp [AuxNs4987]
      rw [this]
      exact aux_lem_29457 _ h0

private theorem aux_lem_33386 (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    AuxNs4987 p l m Φ ^ p = C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Φ) ^ p +
      C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Φ) ^ p := by
  haveI : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  haveI : CharP (aux_sym_7579 p) p := charP_of_injective_algebraMap (algebraMap (aux_sym_7328 p) (aux_sym_7579 p)).injective p
  rw [AuxNs4987, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (aux_sym_7328 p)),
    ← map_pow (algebraMap (ZMod p) (aux_sym_7328 p)), ZMod.pow_card, ZMod.pow_card]

theorem aux_lem_32855 (h_step_6227 : mvpolyPolyZmodDef_3) : mvpolyZmodPrimeDef_5 := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (aux_sym_7579 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (aux_sym_7579 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (aux_sym_7579 p); exact inferInstance)
  obtain ⟨w, hw⟩ := exists_of_mvpoly_zmod_lem (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (h_step_6227 p a b δ Φ).2 hΦ l m
  refine ⟨AuxNs4987 p l m Φ ^ p,
    C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ) -
      C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [aux_lem_33386, mvpolyPolyAlgHomDef_35, mvpolyPolyDef_21, mvpolyPolyDef_38]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end aux_sym_5167.AuxNs191.aux_sym_9507
