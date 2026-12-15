module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsIffPart2
public import Proofs.PolynomialRings.LogCotangentSumEq1816

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

namespace PolynomialRingsNs66
variable (D : E.PolynomialRingsNs66) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k}

def IsMvpolyPolyPropPred166 (c' : Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) →
      MvPolynomial (Fin (cardDef_44 r t + 1)) k) (a : Fin (cardDef_44 r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ val_fld_48 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → val_fld_48 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (val_fld_48 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.combinatorics_graph_eq_of_finrank_lem l (fun m => inl (ξ m) + inr (val_fld_48 m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.combinatorics_graph_eq_of_finrank_lem l (fun m => inl (ξ m) + inr (val_fld_48 m)) U m).snd =
      ∑ m, aeval ξ (P m) * val_fld_48 m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem polynomial_rings_ne_zero_lem_102 (hT : ∀ j, T.IsChart j) (h_le_hyp_10960 : Homogeneous2 ρ') (hC : D.CutOutInWeight ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (cardDef_44 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (artinGaloisDef_50 r t b₀ b₀ none) ≠ 0) {c : Fin (cardDef_44 r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (artinGaloisDef_50 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, h_lt_hyp_894, hxs⟩ := D.convex_measure_eq_of_zmod_lem_86 h_le_hyp_10960 hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.combinatorics_graph_eq_of_finrank_lem b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (artinGaloisDef_50 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show artinGaloisDef_50 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.polynomial_rings_iff_lem_214 hT u h1 h_lt_hyp_894] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_654 (hT : ∀ j, T.IsChart j) (h_le_hyp_10960 : Homogeneous2 ρ') (hC : D.CutOutInWeight ρ') {M : ℕ}
    {c' : Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) →
      MvPolynomial (Fin (cardDef_44 r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (h_integral_hyp_2 : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (cardDef_44 r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (h_step_hyp_34086 : D.IsMvpolyPolyPropPred166 c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (cardDef_44 r t + 1) → L} (hxy : Arithmetic2.AmpleCotangent.Tangent2 ρ' x y)
    (hl : x (artinGaloisDef_50 r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (artinGaloisDef_50 r t b l ε) ≠ 0) :
    logValue M (c' a (artinGaloisDef_50 r t l l none)) ∅ (artinGaloisDef_50 r t l l none) x y =
      ∑ m, aeval (fun m => x (artinGaloisDef_50 r t b m ε) / x (artinGaloisDef_50 r t b l ε)) (P m) *
          ((x (artinGaloisDef_50 r t b l ε) * y (artinGaloisDef_50 r t b m ε) - x (artinGaloisDef_50 r t b m ε) * y (artinGaloisDef_50 r t b l ε)) /
            x (artinGaloisDef_50 r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (artinGaloisDef_50 r t l l (some (j, true))) / x (artinGaloisDef_50 r t l l (some (j, true))) -
          y (artinGaloisDef_50 r t l l none) / x (artinGaloisDef_50 r t l l none)) := by
  classical
  obtain ⟨-, h_step_hyp_30016⟩ := hxy
  let Z : Fin (cardDef_44 r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have IsConvexMeasureExistsPred82 : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [PolynomialRingsNs738.deriv_sum_eq_of_mvpoly_poly_lem_74, (h_step_hyp_30016 i).1, (h_step_hyp_30016 i).2]
    simp
  let s : DualNumber L := inl (x (artinGaloisDef_50 r t l l none))⁻¹ + inr (-y (artinGaloisDef_50 r t l l none) / x (artinGaloisDef_50 r t l l none) ^ 2)
  let W : Fin (cardDef_44 r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (artinGaloisDef_50 r t l l none))⁻¹ * x m) +
      inr ((y m * x (artinGaloisDef_50 r t l l none) - x m * y (artinGaloisDef_50 r t l l none)) / x (artinGaloisDef_50 r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have val_fld_3716 : W (artinGaloisDef_50 r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have h_lt_hyp_2096 : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := h_le_hyp_10960 i
    rw [PolynomialRingsNs738.polynomial_rings_eq_of_mvpoly_poly_lem_662 hd, IsConvexMeasureExistsPred82, mul_zero]
  obtain ⟨Ξ, U, h_step_hyp_35942, h_step_hyp_47128, h_cont_hyp_88⟩ := hC (DualNumber L) l W val_fld_3716 h_lt_hyp_2096
  have h_step_hyp_60028 : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.schemes_curves_exists_lem_120 (hT l) h_step_hyp_35942 h_step_hyp_47128
  have h_step_hyp_59764 : ∀ m, W (artinGaloisDef_50 r t b m ε) = Ξ m * W (artinGaloisDef_50 r t b l ε) := fun m => by
    rw [h_cont_hyp_88, polynomial_rings_eq_lem_4374, polynomial_rings_eq_lem_4374, h_step_hyp_35942, one_mul]
    ring
  have h_eq_hyp_2492 : ∀ j, W (artinGaloisDef_50 r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [h_cont_hyp_88, polynomial_rings_eq_lem_4374, h_step_hyp_35942, D.prop_fld_78 l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := h_step_hyp_34086 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [h_step_hyp_35942]) (by simp [h_step_hyp_35942])
    (by rw [← h_step_hyp_60028]; exact h_step_hyp_47128)
  beta_reduce at key
  rw [← h_step_hyp_60028, ← h_cont_hyp_88] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← PolynomialRingsNs738.sum_eq_of_mvpoly_poly_lem_22 (hhom a _) (h_integral_hyp_2 a _) hl]
  refine key.trans ?_
  have artin_galois_eq_lem_9628 : IsUnit s := (Units.mkOfMulEqOne s (Z (artinGaloisDef_50 r t l l none)) (by simpa [W] using val_fld_3716)).isUnit
  have h_exists_hyp_214 : ∀ m, Z (artinGaloisDef_50 r t b m ε) = Ξ m * Z (artinGaloisDef_50 r t b l ε) := fun m => artin_galois_eq_lem_9628.mul_left_cancel (by
    have h := h_step_hyp_59764 m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (artinGaloisDef_50 r t b m ε) = (Ξ m).fst * x (artinGaloisDef_50 r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (h_exists_hyp_214 m)
  have hs : ∀ m, y (artinGaloisDef_50 r t b m ε) = (Ξ m).fst * y (artinGaloisDef_50 r t b l ε) + (Ξ m).snd * x (artinGaloisDef_50 r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_exists_hyp_214 m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (artinGaloisDef_50 r t b m ε) / x (artinGaloisDef_50 r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (artinGaloisDef_50 r t b l ε) * y (artinGaloisDef_50 r t b m ε) - x (artinGaloisDef_50 r t b m ε) * y (artinGaloisDef_50 r t b l ε)) / x (artinGaloisDef_50 r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (artinGaloisDef_50 r t b l ε)) * hs m + y (artinGaloisDef_50 r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (artinGaloisDef_50 r t l l (some (j, true))) / x (artinGaloisDef_50 r t l l (some (j, true))) - y (artinGaloisDef_50 r t l l none) / x (artinGaloisDef_50 r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← h_eq_hyp_2492 j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (artinGaloisDef_50 r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (artinGaloisDef_50 r t l l none) / x (artinGaloisDef_50 r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← h_eq_hyp_2492 j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (artinGaloisDef_50 r t b m ε) / x (artinGaloisDef_50 r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end PolynomialRingsNs66
end PolynomialRingsNs1118
end Corollaries.LogCotangent
