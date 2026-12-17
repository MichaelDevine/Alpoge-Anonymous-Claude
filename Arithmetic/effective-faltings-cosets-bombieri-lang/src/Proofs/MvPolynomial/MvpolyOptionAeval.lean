module
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq17
public import Proofs.Derivation.DerivationMvpolyFinsetEq6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3328

def aux_sym_271 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (cardDef_61 r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem eq_of_option_lem_96 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (aux_sym_271 r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem aux_sym_10295 {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : aux_sym_271 r t b l ε = aux_sym_271 r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [eq_of_option_lem_96, Prod.mk.injEq] at h'
  exact h'

variable {T : AuxNs3260 ρ} {t : ℕ} {E : AuxNs3328 T t}

namespace AuxNs260
variable (D : E.AuxNs260)

@[simp] theorem aeval_eq_of_option_lem_4 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.aux_sym_313 b x u (aux_sym_271 r t b'' l ε) = x l * aeval x (D.H b b'' ε) * aux_sym_10923 u ε := by
  simp [aux_sym_313]

theorem aeval_ne_zero_of_option_lem (hT : ∀ j, T.AuxStruct170 j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.aux_sym_4273 (hT b₀) h1 h0
  have hQ' : T.aux_sym_6738 Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.aux_sym_4737 hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.aux_sym_4737 hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.fld_2431 b₀ L _) hQ, T.ext (D.fld_2431 b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.fld_179 b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.fld_98 b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (of_option_lem_54 _ ε).ne_zero

theorem iff_of_option_aeval_lem (hT : ∀ j, T.AuxStruct170 j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.aux_sym_313 b₀ ξ u (aux_sym_271 r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [aeval_eq_of_option_lem_4]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.aux_sym_4273 (hT b₀) h1 h0
    rw [D.fld_1875 b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.aeval_ne_zero_of_option_lem hT h1 h0 hb ε)) (of_option_lem_54 _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_61 r t + 1)) k}

theorem aux_lem_4483 (h_step_39170 : AuxNs70 ρ') (hC : D.AuxNs200 ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (cardDef_61 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (aux_sym_271 r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (aux_sym_271 r t b₀ b₀ none))⁻¹ • x = D.aux_sym_313 b₀ ξ u := by
  refine hC L b₀ _ (show (x (aux_sym_271 r t b₀ b₀ none))⁻¹ * x (aux_sym_271 r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := h_step_39170 i
  rw [AuxNs2311.aeval_eq_of_mvpoly_lem_114 hd, hx i, mul_zero]

end AuxNs260
end AuxNs3328
end AuxNs3019.AuxNs3294
