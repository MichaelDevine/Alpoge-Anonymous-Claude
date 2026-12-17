module
public import Proofs.NumberField.NumberFieldMvpolyMatrix37
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix

namespace AuxNs4835

variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g)

theorem aeval_sum_lem_9 (hL : 𝓗.AuxNs263) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.aevalDef x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (aux_sym_6589 : aux_sym_3661.AuxNs410 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.aux_sym_71 x a v e e' =
      ∑ i, ∑ j, 𝓗.aux_sym_167 x E₀ e i * 𝓗.aux_sym_167 x E₀ e' j * 𝓗.aux_sym_71 x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v aux_sym_6589 a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v aux_sym_6589 a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.aux_sym_71 x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.aux_sym_71 x a v e e') := by ring
    _ = ∑ i, 𝓗.aux_sym_167 x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.aux_sym_71 x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.aux_sym_167 x E₀ e i * 𝓗.aux_sym_167 x E₀ e' j * 𝓗.aux_sym_71 x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem sum_eq_lem_419 {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.aux_sym_71 x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.aux_sym_71 x a (v t) e e' := by
  simp only [aux_sym_3661.aux_sym_71, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem sum_lem_167 {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (aux_sym_6589 : ∀ t, aux_sym_3661.AuxNs410 𝒞 x (v t)) :
    aux_sym_3661.AuxNs410 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, aux_sym_6589 t G hG, mul_zero]

theorem aux_le_lem_2545 {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.aux_sym_582 1 s
  have aux_sym_4939 : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.aux_sym_351 h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.aux_sym_266 (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.aux_le_lem_6 h3
  have h_step_54209 : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.aux_sym_351 h_step_54209 h4
  have aux_sym_4785 : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have h_step_5302 : k * t ≤ G^[5] s := hg.aux_sym_351 h_step_54209 aux_sym_4785
  have aux_sym_10106 : k * t * s ≤ G^[6] s := hg.aux_sym_351 h_step_5302 (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.aux_sym_266 aux_sym_4939 h1
  have h_step_25839 : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.aux_sym_266 (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.aux_sym_266 h_step_25839 aux_sym_10106) (by norm_num)

end AuxNs4835

open AuxNs4835 in
public theorem aux_lem_26733 : AuxNs4835 := by
  intro G G' hG h_step_37990 h_step_34840 s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL h_step_52168 aux_sym_6589 A hrank
  obtain ⟨-, hL2, aux_sym_7299, aux_sym_2854⟩ := hL L' x h_step_52168.isOpen
  have h_step_19176 : aeval x (𝓗.D E₀) ≠ 0 := h_step_52168.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [h_step_52168.base, h_step_52168.one, map_one]
  set H := 𝓗.aux_sym_167 x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.aux_sym_71 x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have h_step_35558 (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.aux_sym_71 x a₀ (v t) e e' := by
    have h2 := aeval_sum_lem_9 𝓗 hL h_step_52168.isOpen (aux_sym_6589 t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 h_step_19176), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have aux_sym_8433 : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 h_step_19176
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => h_step_35558 e q.1 q.2
  have h_step_41759 : auxDef_13659 (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have h_step_5822 : k ≤ g := by
    obtain ⟨row, aux_sym_10077⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have aux_sym_6395 : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := aux_sym_10077
    rw [hfac] at aux_sym_6395
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 aux_sym_6395))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (aux_sym_2854 (v t) (aux_sym_6589 t).1 a₀ (E₀ i) (E₀ j)).1]
  have h_step_53270 {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : aux_sym_3661.AuxNs410 𝒞 x v')
      (h0 : ∀ i j, 𝓗.aux_sym_71 x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.aux_sym_71 x a₀ v' e e' = 0 := by
    have h2 := aeval_sum_lem_9 𝓗 hL h_step_52168.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 h_step_19176)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := sum_lem_167 c fun t => (aux_sym_6589 t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (aux_sym_6589 _).2.1]
    have h0 (i j : Fin g) : 𝓗.aux_sym_71 x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [sum_eq_lem_419]
      calc ∑ t, c t * 𝓗.aux_sym_71 x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.aux_sym_71 x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have aux_sym_3246 := h_step_52168.injective _ htan ha₀ (h_step_53270 htan h0) (T t₀)
    simpa [Finset.sum_apply, (aux_sym_6589 _).2.2] using aux_sym_3246
  have h_step_26873 : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [aux_sym_3661.aux_sym_167, h_step_19176]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_step_55153 : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.aux_sym_9480
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have aux_sym_1427 : k ≤ s := h_step_5822.trans hgs
  have h_step_52148 : card τ ≤ s * s := h_step_55153.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have h_step_19628 : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) h_step_5822
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, h_step_54434⟩ := h_step_34840 s g k 𝓗.E τ L' H B col _ (by omega) hsym hind h_step_26873 h_step_41759
    (h_step_52168.positive _ h_step_19628)
  rw [heq] at h_step_54434
  have h_step_6521 := h_step_52168.aux_sym_7777
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have h_step_31158 := h_step_37990 (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => aux_sym_7299 a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.aux_sym_71 x a (v t) e e'
      rw [h_step_35558, (aux_sym_2854 (v t) (aux_sym_6589 t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := aux_le_lem_2545 hG aux_sym_1427 h_step_52148
  have h_step_2826 : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at h_step_2826
  have h_step_53811 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h_step_53811] at h_step_54434
  have h1 := mul_le_mul_of_nonneg_left h_step_31158 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left h_step_6521 (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨h_step_5822, ?_⟩
  linarith
