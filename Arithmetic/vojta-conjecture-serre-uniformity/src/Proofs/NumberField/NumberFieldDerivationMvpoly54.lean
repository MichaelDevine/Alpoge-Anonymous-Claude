import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.MvPolynomial.MvpolyDetDerivLe
import Proofs.General.AuxLeLemmas58
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation30
import Proofs.NumberField.NumberFieldAlgHomNeZero

noncomputable section
namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416
open aux_sym_5167.AuxNs416.AuxNs5360 aux_sym_5167.AuxNs5494

namespace AuxNs5098

theorem mvpoly_lem_249 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    aux_sym_388 g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem aux_le_lem_7658 {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem aux_lem_31601 (hF : matrix_det_aux a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : aux_sym_9536 g z κ) (hφ : aux_sym_9536 g z φ) (hh : aux_sym_9536 g z h) (hj : aux_sym_9536 g z j) (h_step_1004 : φ ≠ 0)
    (hj0 : j ≠ 0) : aux_sym_9536 (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (aux_le_lem_7658 a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [AuxNs890.aux_sym_7242.aux_sym_10705 h2 hκ, AuxNs890.aux_sym_7242.aux_sym_10705 h2 hφ,
      AuxNs890.aux_sym_7242.aux_sym_10705 h2 hh, AuxNs890.aux_sym_7242.aux_sym_10705 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      mvpoly_lem_249 _ _ (by omega),
      mvpoly_lem_249 _ _ (by omega), ?_, ?_⟩
    · simp [h_step_1004, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem aux_lem_26148 (hF : matrix_det_aux a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : aux_sym_9536 g z x)
    (hy : aux_sym_9536 g z y) : aux_sym_9536 (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (aux_le_lem_7658 a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, mvpoly_lem_249 _ _ hd, aux_sym_413 g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem aux_le_lem_7477 (g : ℕ) :
    (aux_sym_1741 (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (aux_sym_217 g) := by
  have h := AuxNs2200.aux_sym_3857 (f := aux_sym_1741 (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => AuxNs2200.aux_le_lem_6072 hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (AuxNs2200.aux_le_lem_3563 (2 * g + 1))
  refine le_trans (by omega) (h.trans (aux_sym_7553 ?_))
  unfold aux_sym_217
  nlinarith [Nat.zero_le g]

theorem eq_of_derivation_lem_439 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s)
    (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    aux_sym_7846 aux_sym_1508 u = (aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u := by
  unfold aux_sym_7846
  rw [← Matrix.det_transpose]
  rfl

end AuxNs5098

open AuxNs5098 in
theorem aux_lem_31766 : AuxNs5098 := by
  intro h_step_29835 h_step_40194 h_step_13020 h_step_51169 g k _ _ V q s 𝒜 aux_sym_1508 K φ κ i Y W c h j h𝒜 hU aux_sym_2511 hK hφ hκ hYW hc hY hW h_step_10693
  classical
  have hbound := aux_le_lem_7477 g
  have t1 : AuxNs5212 (g + 1) (aux_sym_1741 (g + 1)) := by
    have := h_step_13020 (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have h_step_50406 := h_step_51169 g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound h_step_50406
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have aux_sym_8993 : IsTranscendenceBasis ℚ 𝒜.τ :=
    (h_step_40194 V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.aux_sym_9916⟩
  have h_step_34634 : auxDef_11380 (g + 1) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) :=
    ⟨aux_sym_8993, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have aux_sym_2568 : matrix_det_aux (g + 1) (aux_sym_1741 (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ aux_sym_8993 (by omega)
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_step_18868 : κ ≠ 0 := aux_ne_zero_lem_90 hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_step_29835 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ aux_sym_1508 K φ κ Y W c h j hU
    (𝒜.aux_sym_9165 i) aux_sym_2511 hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O h_step_44625 => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have aux_sym_4939 := t1.aux_sym_266 x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', aux_sym_9536 (aux_sym_1741 (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    aux_lem_31601 aux_sym_2568 (by omega) hκ.2 hφ (h_step_10693 i').1 (h_step_10693 l).2 h_step_1004 hjl
  have aux_sym_989 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_step_18868 (mul_ne_zero h_step_1004 hjl))) (pow_ne_zero _ hi₀)
  have hLog : auxDef_13069 (aux_sym_1741 (g + 1) x₀) (aux_sym_3627 𝒜 aux_sym_1508) (aux_sym_3062 𝒜) c.den (𝒜.t i) b :=
    ⟨of_derivation_lem_131 h𝒜 (by omega) aux_sym_1508, of_derivation_lem_126 𝒜 aux_sym_1508 aux_sym_2511, by omega,
      fun l' => AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, aux_sym_989⟩,
      fun O' h_step_27837 h_step_48943 => hO l hjl O' h_step_27837 h_step_48943⟩
  obtain ⟨u, i', ⟨hu, -⟩, aux_sym_6589⟩ := h_step_50406 _ _ _ _ _ _ _ _ h_step_34634 hLog O h_step_44625
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, aux_sym_9536 ((aux_sym_1741 (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have aux_sym_5952 : aux_sym_9536 ((aux_sym_1741 (g + 1))^[N + 5] x₀) 𝒜.τ ((aux_sym_3627 𝒜 aux_sym_1508).aux_sym_10671 u) := by
    have := t1.aux_lem_26014 h_step_34634 (of_derivation_lem_126 𝒜 aux_sym_1508 aux_sym_2511) hu'
    rw [← Function.iterate_add_apply] at this
    exact AuxNs890.aux_sym_7242.aux_sym_10705 (t1.aux_le_lem_5421 (by omega) le_rfl) this
  have hstart := t1.aux_le_lem_9459 (N + 5) x₀
  have aux_sym_6026 : aux_sym_9536 ((aux_sym_1741 (g + 1))^[N + 5] x₀) 𝒜.τ (b i') :=
    AuxNs890.aux_sym_7242.aux_sym_10705
      (by simpa using t1.aux_le_lem_5421 (i := 1) (j := N + 5) (by omega) (le_refl x₀)) (hbs i')
  have aux_sym_8200 := aux_lem_26148 aux_sym_2568 (d := c.den) (by omega) aux_sym_6026 aux_sym_5952
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → aux_sym_9536 ((aux_sym_1741 (g + 1))^[m] x₀) 𝒜.τ f →
      aux_sym_9536 (size (aux_sym_217 g)) 𝒜.τ f := fun hm hf =>
    AuxNs890.aux_sym_7242.aux_sym_10705 ((t1.aux_le_lem_5421 hm le_rfl).trans hbound) hf
  rw [← eq_of_derivation_lem_439 𝒜 aux_sym_1508 u] at aux_sym_5952 aux_sym_8200 aux_sym_6589
  have aux_sym_10106 : aux_sym_9536 ((aux_sym_1741 (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * aux_sym_7846 aux_sym_1508 u ^ c.den) :=
    AuxNs890.aux_sym_7242.aux_sym_10705 (t1.aux_le_lem_6 le_rfl) aux_sym_8200
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) aux_sym_5952,
    hΦ (m := N + 6) (by omega) aux_sym_10106, aux_sym_6589⟩

end aux_sym_5167.AuxNs2703
