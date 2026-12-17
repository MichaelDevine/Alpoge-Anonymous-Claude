import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

noncomputable section
namespace aux_sym_2859
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma aux_eq_lem_4171 (s t : ℝ) : aux_sym_2758 (s + t) = aux_sym_2758 s * aux_sym_2758 t := by
  unfold aux_sym_2758; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma aux_eq_lem_5187 (t : ℝ) (k : ℤ) : aux_sym_2758 (t + k) = aux_sym_2758 t := by
  rw [aux_eq_lem_4171]
  have : aux_sym_2758 k = 1 := by
    unfold aux_sym_2758
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma aux_eq_lem_4923 (t : ℝ) : aux_sym_2758 (-t) * aux_sym_2758 t = 1 := by
  rw [← aux_eq_lem_4171, neg_add_cancel]; unfold aux_sym_2758; simp

private lemma eq_of_matrix_lem_564 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    aux_sym_165 E (x + y) z = aux_sym_165 E x z + aux_sym_165 E y z := by
  simp [aux_sym_165, add_dotProduct]

private lemma eq_of_matrix_lem_855 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    aux_sym_165 E x (y + z) = aux_sym_165 E x y + aux_sym_165 E x z := by
  simp [aux_sym_165, mulVec_add, dotProduct_add]

private lemma eq_of_matrix_lem_831 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    aux_sym_165 E (c • x) y = c * aux_sym_165 E x y := by
  simp [aux_sym_165, smul_dotProduct]

private lemma eq_of_matrix_lem_312 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    aux_sym_165 E x (c • y) = c * aux_sym_165 E x y := by
  simp [aux_sym_165, mulVec_smul, dotProduct_smul]

private lemma aux_eq_lem_11662 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : aux_sym_165 E x y = -aux_sym_165 E y x := by
  unfold aux_sym_165
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma eq_of_matrix_lem_221 (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    aux_sym_165 E (aux_sym_529 a) (aux_sym_529 b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [aux_sym_165, aux_sym_529, dotProduct, mulVec]

private lemma eq_of_matrix_complex_lem_246 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : aux_sym_1065 E (aux_sym_529 a) θ = s • θ) (q : ι → ℝ) :
    θ (q + aux_sym_529 a) = s * aux_sym_2758 (-aux_sym_165 E (aux_sym_529 a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [aux_sym_1065, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination aux_sym_2758 (-(aux_sym_165 E (aux_sym_529 a) q / 2)) * h - θ (q + aux_sym_529 a) * aux_eq_lem_4923 (aux_sym_165 E (aux_sym_529 a) q / 2)

private lemma eq_of_matrix_complex_lem_178 (hA : AuxNs76) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : aux_sym_4578 E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • aux_sym_529 μ) = aux_sym_2758 (-aux_sym_165 E (aux_sym_529 μ) p) * θ p := by
  have hT : aux_sym_1065 E (aux_sym_529 μ) (aux_sym_1065 E (aux_sym_529 μ) θ) = θ := by
    rcases hθ.aux_sym_5201 μ with h | h <;> rw [h]
    · exact h
    · have : aux_sym_1065 E (aux_sym_529 μ) (-θ) = -aux_sym_1065 E (aux_sym_529 μ) θ := by funext x; simp [aux_sym_1065]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (aux_sym_529 μ) (aux_sym_529 μ) θ
  have h0 : aux_sym_165 E (aux_sym_529 μ) (aux_sym_529 μ) = 0 := by
    have := aux_eq_lem_11662 hθ.aux_sym_5331.aux_sym_3752 (aux_sym_529 μ) (aux_sym_529 μ); linarith
  rw [hT, h0, zero_div, show aux_sym_2758 0 = 1 by unfold aux_sym_2758; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [aux_sym_1065] at h3
  rw [eq_of_matrix_lem_564, show (aux_sym_165 E (aux_sym_529 μ) p + aux_sym_165 E (aux_sym_529 μ) p) / 2 = aux_sym_165 E (aux_sym_529 μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, aux_eq_lem_4923, one_mul]

omit [Fintype ι] in
private lemma aux_eq_lem_4768 (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((aux_sym_27 N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [aux_sym_27]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma of_matrix_complex_lem_51 (hA : AuxNs76) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : aux_sym_4578 E J θ) (N : ℕ) (hN : 0 < N) (a b aux_sym_741 aux_sym_3044 : ι → ℤ) :
    aux_sym_1065 E (aux_sym_53 N (a + (2 * (N : ℤ) ^ 2) • aux_sym_741)) θ (aux_sym_53 N (b + (2 * (N : ℤ) ^ 2) • aux_sym_3044)) =
      aux_sym_1065 E (aux_sym_53 N a) θ (aux_sym_53 N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      aux_sym_53 N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • aux_sym_529 u + (2 * N : ℝ) • aux_sym_529 c := by
    intro u c; funext i; simp [aux_sym_53, aux_sym_529]; field_simp
  have hf : ∀ u : ι → ℤ, aux_sym_53 N u = (N : ℝ)⁻¹ • aux_sym_529 u := by
    intro u; funext i; simp [aux_sym_53, aux_sym_529, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (aux_sym_741 i + aux_sym_3044 i)
  have hμ : aux_sym_529 μ = (N : ℝ) • (aux_sym_529 aux_sym_741 + aux_sym_529 aux_sym_3044) := by funext i; simp [μ, aux_sym_529]
  have h_step_21392 : (N : ℝ)⁻¹ • aux_sym_529 b + (2 * N : ℝ) • aux_sym_529 aux_sym_3044 + ((N : ℝ)⁻¹ • aux_sym_529 a + (2 * N : ℝ) • aux_sym_529 aux_sym_741)
      = ((N : ℝ)⁻¹ • aux_sym_529 b + (N : ℝ)⁻¹ • aux_sym_529 a) + (2 : ℝ) • aux_sym_529 μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [aux_sym_1065]
  rw [h_step_21392, eq_of_matrix_complex_lem_178 hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← aux_eq_lem_5187 _ (a ⬝ᵥ (E *ᵥ aux_sym_3044) + 2 * (N : ℤ) ^ 2 * (aux_sym_741 ⬝ᵥ (E *ᵥ aux_sym_3044))
    - aux_sym_741 ⬝ᵥ (E *ᵥ a) - aux_sym_3044 ⬝ᵥ (E *ᵥ b) - aux_sym_3044 ⬝ᵥ (E *ᵥ a))]
  rw [← aux_eq_lem_4171, hμ]
  congr 1
  simp only [eq_of_matrix_lem_564, eq_of_matrix_lem_855, eq_of_matrix_lem_831, eq_of_matrix_lem_312, eq_of_matrix_lem_221]
  push_cast
  field_simp
  ring

private lemma eq_of_matrix_complex_lem_268 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : aux_sym_1065 E (aux_sym_529 a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : aux_sym_165 E y (aux_sym_529 a) = k) :
    aux_sym_1065 E y θ (p + aux_sym_529 a) = s * aux_sym_2758 (-aux_sym_165 E (aux_sym_529 a) p / 2) * aux_sym_1065 E y θ p := by
  simp only [aux_sym_1065]
  rw [add_right_comm, eq_of_matrix_complex_lem_246 hs]
  have key : aux_sym_2758 (aux_sym_165 E y (p + aux_sym_529 a) / 2) * aux_sym_2758 (-aux_sym_165 E (aux_sym_529 a) (p + y) / 2)
      = aux_sym_2758 (-aux_sym_165 E (aux_sym_529 a) p / 2) * aux_sym_2758 (aux_sym_165 E y p / 2) := by
    conv_rhs => rw [← aux_eq_lem_4171, ← aux_eq_lem_5187 _ k]
    rw [← aux_eq_lem_4171]; congr 1
    rw [eq_of_matrix_lem_855, eq_of_matrix_lem_855, aux_eq_lem_11662 hE (aux_sym_529 a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem aux_decl_742 : AuxNs76 → auxDef_11752 := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨aux_sym_741, hca⟩ := aux_eq_lem_4768 N hN a
    obtain ⟨aux_sym_3044, hcb⟩ := aux_eq_lem_4768 N hN b
    have aux_sym_10896 : (fun i => (((aux_sym_27 N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • aux_sym_741 := by
      funext i; simp [hca i]
    have aux_sym_8738 : (fun i => (((aux_sym_27 N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • aux_sym_3044 := by
      funext i; simp [hcb i]
    simp only [AuxNs3026]
    rw [aux_sym_10896, aux_sym_8738]
    exact of_matrix_complex_lem_51 hA hθ N hN a b aux_sym_741 aux_sym_3044
  · rcases hθ.aux_sym_5201 a with h | h
    · refine ⟨1 * aux_sym_2758 (-aux_sym_165 E (aux_sym_529 a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact eq_of_matrix_complex_lem_268 hθ.aux_sym_5331.aux_sym_3752 (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * aux_sym_2758 (-aux_sym_165 E (aux_sym_529 a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact eq_of_matrix_complex_lem_268 hθ.aux_sym_5331.aux_sym_3752 (by rw [h, neg_one_smul]) p y k hk
  · have h_step_266 : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.aux_sym_5331.aux_sym_3790
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix h_step_266
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, aux_sym_165 E y (aux_sym_529 (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have aux_sym_6589 : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = aux_sym_529 z := by
      funext j
      have hs : aux_sym_529 (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [aux_sym_529, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [aux_sym_529] at hz ⊢
      rw [← hz j]
      change _ = aux_sym_165 E y (aux_sym_529 (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, eq_of_matrix_lem_312]
      unfold aux_sym_165
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = aux_sym_529 (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = aux_sym_529 (vecMul z E⁻¹) := by
            rw [aux_sym_6589]; funext k; simp [aux_sym_529, vecMul, dotProduct]
    have h_step_48616 : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [aux_sym_53]
    rw [← show (aux_sym_529 (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end aux_sym_2859
