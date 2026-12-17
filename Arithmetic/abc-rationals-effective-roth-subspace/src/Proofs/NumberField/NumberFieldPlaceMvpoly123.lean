import Proofs.NumberField.NumberFieldMvpolyMatrixLe44
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open _root_.NumberField MvPolynomial AuxNs3117

section Field
variable {F : Type} [Field F] [NumberField F]

def placeDef_19 {d q : ℕ} (num : InfinitePlace F → Fin d) (h_step_14247 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  h_step_14247 (Function.invFun num ρ)

open Classical in
def placeDef_22 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem eq_of_place_lem_37 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (h_step_14247 : InfinitePlace F → Fin q) (w : InfinitePlace F) : placeDef_19 num h_step_14247 (num w) = h_step_14247 w := by
  unfold placeDef_19
  rw [Function.leftInverse_invFun hnum w]

theorem eq_of_place_lem_72 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : placeDef_22 num c (num
        w) i = c w i := by
  unfold placeDef_22
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem eq_zero_of_place_lem_5 {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : placeDef_22 num c ρ i = 0 := by
  unfold placeDef_22
  rw [if_neg hρ]

theorem le_of_place_lem_97 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (aux_sym_514 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ placeDef_22 num c ρ i ∧ placeDef_22 num c ρ i ≤ 1 := by
  unfold placeDef_22
  split_ifs
  · exact ⟨aux_sym_514 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def matrixSumProdDef_2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_step_30785 : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (aux_sym_10153 : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F)
    (y' : auxDef_1885 N q (aux_decl_916 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : auxDef_1885 N q (aux_decl_916 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : AuxNs4022 N q d (aux_decl_916 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_step_30785 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => aux_sym_10153 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ, (∑ ρ, ε ρ) ^ aux_sym_9509 N q d t * θ * ∏ g, aux_sym_10153 g ^ sumDef_151 N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem eval_eq_lem_74 {N q d r₁ : ℕ} (z : AuxNs4022 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvpolyMatrixDetDef_10 (𝓞 F) j) = aux_sym_3289 (fun b i => z (AuxNs4022.y b i)) j := by
  unfold mvpolyMatrixDetDef_10 aux_sym_3289
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end aux_sym_4781.AuxNs4098
