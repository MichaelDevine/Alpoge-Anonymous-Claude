module
public import Proofs.MatrixLinear.LogCotangentPolynomialRingsEqPart3
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart5

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118

def artinGaloisDef_50 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (cardDef_44 r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem polynomial_rings_eq_lem_7086 (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (artinGaloisDef_50 r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem inj_prop_lem_228 {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : artinGaloisDef_50 r t b l ε = artinGaloisDef_50 r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [polynomial_rings_eq_lem_7086, Prod.mk.injEq] at h'
  exact h'

variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

namespace PolynomialRingsNs66
variable (D : E.PolynomialRingsNs66)

@[simp] theorem polynomial_rings_eq_lem_4374 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.combinatorics_graph_eq_of_finrank_lem b x u (artinGaloisDef_50 r t b'' l ε) = x l * aeval x (D.H b b'' ε) * absDef_584 u ε := by
  simp [combinatorics_graph_eq_of_finrank_lem]

theorem polynomial_rings_ne_zero_lem_148 (hT : ∀ j, T.IsChart j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.schemes_curves_exists_lem_120 (hT b₀) h1 h0
  have hQ' : T.ArtinGaloisNs1958 Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.matrix_linear_iff_lem_538 hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.matrix_linear_iff_lem_538 hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.prop_fld_1938 b₀ L _) hQ, T.ext (D.prop_fld_1938 b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.prop_fld_158 b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.prop_fld_78 b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (polynomial_rings_prop_lem_2024 _ ε).ne_zero

theorem polynomial_rings_iff_lem_214 (hT : ∀ j, T.IsChart j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.combinatorics_graph_eq_of_finrank_lem b₀ ξ u (artinGaloisDef_50 r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [polynomial_rings_eq_lem_4374]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.schemes_curves_exists_lem_120 (hT b₀) h1 h0
    rw [D.prop_fld_1482 b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.polynomial_rings_ne_zero_lem_148 hT h1 h0 hb ε)) (polynomial_rings_prop_lem_2024 _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k}

theorem convex_measure_eq_of_zmod_lem_86 (h_le_hyp_10960 : Homogeneous2 ρ') (hC : D.CutOutInWeight ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (cardDef_44 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (artinGaloisDef_50 r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (artinGaloisDef_50 r t b₀ b₀ none))⁻¹ • x = D.combinatorics_graph_eq_of_finrank_lem b₀ ξ u := by
  refine hC L b₀ _ (show (x (artinGaloisDef_50 r t b₀ b₀ none))⁻¹ * x (artinGaloisDef_50 r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := h_le_hyp_10960 i
  rw [PolynomialRingsNs738.polynomial_rings_eq_of_mvpoly_poly_lem_662 hd, hx i, mul_zero]

end PolynomialRingsNs66
end PolynomialRingsNs1118
end Corollaries.LogCotangent
