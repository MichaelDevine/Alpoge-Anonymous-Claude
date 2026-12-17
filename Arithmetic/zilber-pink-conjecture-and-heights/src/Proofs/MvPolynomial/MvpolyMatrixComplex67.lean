import Proofs.MvPolynomial.MvpolyMatrixLinearMap18
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix hiding inv_zpow
open aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K Filter
open MvPolynomial hiding funext
open aux_sym_7836 (AuxNs5604 Eqv aux_sym_3395 AuxNs781 aux_sym_225 aux_sym_83)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_10665.P (aux_sym_10006)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d M k κ j : ℕ} {α β : aux_sym_5046 D.n ℚ} {f : aux_sym_3583 D.n ℝ → ℂ} {x : aux_sym_3583 D.n ℝ}
theorem aux_lem_22145 (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) : auxDef_12433 := fun aux_sym_10648 cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := aux_sym_10430 D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (aux_sym_273 k β (C.θ 3 · i) y) ≤ p ^ a * aux_sym_225 C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (aux_lem_9989 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((aux_sym_10648 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (aux_sym_273 k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact aux_lem_14267 (s k _ (aux_lem_5866 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (aux_lem_9971 v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (aux_sym_225 C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, aux_sym_10430 D D (p ^ j) α → ∀ y ∈ D.X, aux_sym_225 C v (aux_sym_79 α y) ≤ p ^ a * aux_sym_225 C v y * v.ν (D.aux_sym_9256 (aux_decl_38 α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : aux_sym_10430 D D (p ^ j) β := by
      have := aux_lem_5129 (aux_lem_11085 (inv_mem g)) b
      rwa [e, ← mul_assoc, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (L.aux_eq_lem_10532 γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := aux_lem_9971 (C := C) v (x := aux_sym_79 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← aux_eq_lem_13237 cn (aux_lem_5866 w i) g b' z, ← e, aux_sym_273, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (aux_ne_zero_lem_419 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, aux_lem_5866 w, fun α b y z y' z' => ?_⟩
  have aux_sym_8753 := u _ (aux_lem_33225 b) (aux_sym_79 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((aux_ne_zero_lem_419 cn b z').2 α⁻¹)
  simp only [aux_eq_lem_14076 b, aux_eq_lem_8533, aux_sym_10665.P.aux_eq_lem_13875 cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← aux_lem_12298, aux_eq_lem_14076 b, aux_lem_7875] at aux_sym_8753
  have n1 := (aux_lem_9971 (C := C) v z).1
  have aux_sym_6544 := (aux_lem_9971 (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left aux_sym_8753 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (aux_sym_225 C v (aux_sym_79 α y') * (v.ν (D.aux_sym_9256 (aux_decl_38 α) y) ^ k * aux_sym_225 C v y))) * c⟩
end aux_sym_6671.aux_sym_5162.Q
