module
public import Proofs.NumberField.NumberFieldPolyRingHom5
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldPolyLinearMapEq2

@[expose] public section

noncomputable section

open NumberField Polynomial
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G)
  {b : ℕ}
include hG

omit hG in
private theorem finset_coeff_eq_lem_5 {η : Frame F K} {u : K} (hu : η.AuxNs19 u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.aux_sym_327) :
    (η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - k) * η.polyTraceDef (u ^ (r - k)) := by
  rw [hu.poly_finset_mem_lem_10 hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.AuxNs19.aux_le_lem_9891 {η : Frame F K} {u : K} (hu : η.AuxNs19 u) (hη : η.aux_sym_327 ≤ b)
    (h : ∀ j < η.aux_sym_327, (auxDef_6454 F J).aux_decl_80.size (η.polyTraceDef (u ^ (j + 1))) ≤ b) :
    (auxDef_6454 F J).aux_sym_3472.size (η.polyFinsetCoeffDef u) ≤ aux_sym_1727 G b := by
  set ν := auxDef_6454 F J
  set n := η.aux_sym_327
  have key : ∀ r, r ≤ n → ν.aux_decl_80.size ((η.polyFinsetCoeffDef u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.polyFinsetCoeffDef u).coeff (n - 0) = 1 := by
        have hm := (η.poly_lem_139 u).leadingCoeff
        rw [leadingCoeff, η.poly_eq_lem_191] at hm
        exact hm
      rw [h1]
      exact ν.aux_decl_80.aux_sym_95 hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.aux_decl_80.size ((η.polyFinsetCoeffDef u).coeff (n - k) * η.polyTraceDef (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.aux_decl_80.size ((η.polyFinsetCoeffDef u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.aux_decl_80.size (η.polyTraceDef (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.aux_sym_224 i this
      exact ν.aux_decl_80.aux_sym_351 hG h₁ h₂
    have hs := ν.aux_decl_80.aux_lem_504 hG (hG.aux_sym_224 (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.aux_decl_80.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.aux_le_lem_7162 _).trans ?_
      rw [ν.aux_sym_8390]
      show (auxDef_6454 F J).size ((r : F))⁻¹ ≤ _
      rw [aux_eq_lem_3499]
      exact hG.aux_sym_224 _ (((auxDef_6454 F J).aux_le_lem_1983 r).trans (hrn.trans hη))
    rw [finset_coeff_eq_lem_5 hu hr0 hrn, hi]
    exact ν.aux_decl_80.aux_sym_351 hG hc hs
  have hcoeff : ∀ j, ν.aux_decl_80.size ((η.polyFinsetCoeffDef u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.poly_eq_lem_191]; omega)]
      exact ν.aux_decl_80.aux_le_lem_111 hG
  have aux_sym_8921 : (η.polyFinsetCoeffDef u).natDegree ≤ G^[3 * b] b := by
    rw [η.poly_eq_lem_191]
    exact hG.aux_sym_224 _ hη
  have hP : ν.aux_sym_3472.size (η.polyFinsetCoeffDef u) ≤ G^[3 * b + 1] b := ν.aux_decl_80.le_of_poly_coeff_lem_19 hG aux_sym_8921 hcoeff
  refine hP.trans (hG.aux_le_lem_5661 ?_)
  have h3 : 3 ≤ G^[2] b := hG.aux_le_lem_107 (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.aux_sym_224 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.aux_le_lem_105 (hG.aux_sym_351 h3 hb)
  exact hG.up h4 (by norm_num)

end aux_sym_5167.aux_sym_3096
