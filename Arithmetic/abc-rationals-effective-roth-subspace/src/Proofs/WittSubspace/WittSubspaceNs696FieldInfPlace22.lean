import Proofs.PolynomialRings.WittSubspaceNs696FieldPolynomialRingsLe
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open _root_.NumberField MvPolynomial PolynomialRingsFieldNs

section Field
variable {F : Type} [Field F] [NumberField F]

def infPlaceDef_22 {d q : ℕ} (num : InfinitePlace F → Fin d) (h_eq_hyp_2504 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  h_eq_hyp_2504 (Function.invFun num ρ)

open Classical in
def infPlaceDef_26 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem witt_subspace_eq_of_inf_place_inj_lem_2 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (h_eq_hyp_2504 : InfinitePlace F → Fin q) (w : InfinitePlace F) : infPlaceDef_22 num h_eq_hyp_2504 (num w) = h_eq_hyp_2504 w := by
  unfold infPlaceDef_22
  rw [Function.leftInverse_invFun hnum w]

theorem witt_subspace_eq_of_inf_place_inj_lem_6 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : infPlaceDef_26 num c (num
        w) i = c w i := by
  unfold infPlaceDef_26
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem witt_subspace_eq_zero_of_inf_place_lem_6 {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : infPlaceDef_26 num c ρ i = 0 := by
  unfold infPlaceDef_26
  rw [if_neg hρ]

theorem witt_subspace_le_of_inf_place_lem_36 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (norm_le_lem_26 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ infPlaceDef_26 num c ρ i ∧ infPlaceDef_26 num c ρ i ≤ 1 := by
  unfold infPlaceDef_26
  split_ifs
  · exact ⟨norm_le_lem_26 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def absSumMatrixDef_2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (sumDef_606 : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F)
    (y' : MatrixLinearStruct60 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : MatrixLinearNs1618 N q d (kappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (val_fld_3768 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => sumDef_606 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem witt_subspace_eq_lem_1804 {N q d r₁ : ℕ} (z : MatrixLinearNs1618 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvpolyPolyMatrixDef_48 (𝓞 F) j) = mvpolyPolyDef_418 (fun b i => z (MatrixLinearNs1618.y b i)) j := by
  unfold mvpolyPolyMatrixDef_48 mvpolyPolyDef_418
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end ExplicitBounds.WittSubspaceNs696
