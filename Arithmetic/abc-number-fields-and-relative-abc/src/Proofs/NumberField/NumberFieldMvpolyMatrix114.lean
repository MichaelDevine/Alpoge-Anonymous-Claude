import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.NumberField.NumberFieldPlaceMvpoly138
import Proofs.NumberField.NumberFieldPlaceMatrixLe59
import Proofs.NumberField.NumberFieldPlaceMvpoly144

namespace aux_sym_5167.AuxNs1036.AuxNs2894
open Fintype (card)

abbrev AuxNs4230 (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def AuxNs4230.aux_sym_203 {s r W : ℕ} (c : AuxNs4230 s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def AuxNs4230.kind {s r W : ℕ} (c : AuxNs4230 s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.aux_sym_203 c.2.2.2.1 = 0 then 2 else c.1

def AuxNs4230.aux_sym_16 {s r W : ℕ} (c : AuxNs4230 s r W) : AuxNs38 (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.aux_sym_203, c.2.2.2.1⟩

theorem AuxNs4230.aux_lem_32870 {s r W : ℕ} (c : AuxNs4230 s r W) : c.aux_sym_16.auxDef_3529 W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [aux_sym_16, aux_sym_203]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [aux_sym_16, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [aux_sym_203, h]
  · simp only [aux_sym_16, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem card_eq_lem_152 (s r W : ℕ) :
    card (AuxNs4230 s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [AuxNs4230, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem aux_le_lem_663 (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem card_le_lem_187 {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (AuxNs4230 s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [card_eq_lem_152]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have h_step_3546 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have aux_sym_10106 : 6 * K ≤ A ^ (2 * K - 2) :=
      (aux_le_lem_663 K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase h_step_3546)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ aux_sym_10106
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end aux_sym_5167.AuxNs1036.AuxNs2894

namespace aux_sym_5167.AuxNs1036
open Fintype (card)

namespace AuxNs5585

private def aux_sym_3699 {s r W : ℕ} (c : AuxNs2894.AuxNs4230 s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem aux_lem_28258 {s r W : ℕ} (κ : AuxNs38 (Fin s ⊕ Fin r)) (hκ : κ.auxDef_3529 W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : AuxNs2894.AuxNs4230 s r W, c.aux_sym_16 = κ ∧ aux_sym_3699 c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have aux_sym_4200 : AuxNs2894.AuxNs4230.aux_sym_203
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : AuxNs2894.AuxNs4230 s r W) = κ.e := by
      funext l
      simp only [AuxNs2894.AuxNs4230.aux_sym_203]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [AuxNs2894.AuxNs4230.aux_sym_16, AuxNs2894.AuxNs4230.kind, aux_sym_4200]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [aux_sym_3699]

end AuxNs5585

theorem aux_lem_14770 : AuxNs5585 := by
  intro s r K W hs hK hW
  refine ⟨AuxNs2894.AuxNs4230 s r W, inferInstance, AuxNs2894.AuxNs4230.aux_sym_16,
    AuxNs5585.aux_sym_3699, AuxNs2894.card_le_lem_187 hs hK hW,
    AuxNs2894.AuxNs4230.aux_lem_32870, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := AuxNs5585.aux_lem_28258 κ hκ τ
  exact ⟨c, hc, hτ⟩

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108 NumberField Module
open aux_sym_4157 (ht)

private theorem le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold aux_sym_7889
  positivity

private theorem aux_sym_5700 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ aux_decl_136 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold aux_decl_136
  linarith

private theorem aux_le_lem_6403 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ aux_sym_6031 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = aux_sym_6031 0 b := by simp only [aux_sym_6031]; ring

private theorem aux_le_lem_5761 (hF : auxDef_8382) (b : ℕ) : aux_sym_6031 0 b ≤ aux_sym_217 0 2 b := by
  have h := ((hF 0).2.2 (aux_sym_6031 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem aux_le_lem_9555 (hF : auxDef_8382) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ aux_sym_217 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ aux_sym_6031 0 g := aux_le_lem_6403 g
    _ ≤ aux_sym_217 0 2 g := aux_le_lem_5761 hF g

theorem aux_lem_13095 : auxDef_7511 := by
  intro hF F _ _ K W g γ _ c J hK hW aux_sym_5952
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (aux_sym_217 0 2 g : ℝ) := by
    exact_mod_cast aux_le_lem_9555 hF hK hW
  have he := le_of_number_field_lem_18 F
  have hh := aux_sym_5700 c
  have hL : (0 : ℝ) ≤ (aux_sym_217 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * aux_sym_7889 F
      ≤ (aux_sym_217 0 2 g : ℝ) * aux_sym_7889 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := aux_sym_5952

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_1945 : numberFieldMatrixDef_2 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => AuxNs6737.AuxNs2209.of_matrix_lem_98 hs hx hV hX

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs2585

theorem eval_lem_30 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = aux_sym_636 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, aux_sym_636]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [aux_sym_636]

theorem mvpoly_lem_10 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end AuxNs2585

open AuxNs2585 in
theorem aux_lem_16983 : AuxNs2585 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [aux_decl_31, Option.elim]
    rw [eval_lem_30]
    exact h_step_31185.zero i
  · simp only [aux_decl_31, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixDef_226]
      field_simp [h_step_31185.ne_zero l]
    simp_rw [hcol, mvpoly_lem_10, eval_lem_30, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_step_31185.tangent b i
    calc ∑ l, aux_sym_636 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, aux_sym_636 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

private theorem aux_le_lem_5964 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem aux_le_lem_8808 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    auxDef_11820 d n L ≤ auxDef_11820 d n L' := by
  unfold auxDef_11820 auxDef_4299
  exact Nat.mul_le_mul_left _ (by omega)

private theorem aux_lt_lem_1284 (d n L : ℕ) : L < auxDef_11820 d n L := by
  unfold auxDef_11820 auxDef_4299
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem aux_le_lem_3945 (h_step_49494 : auxDef_4713) (d L : ℕ) :
    (auxDef_12947 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + auxDef_10055 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (h_step_49494 d L)

private theorem aux_le_lem_1460 (h_step_48224 : auxDef_470) (h_step_49494 : auxDef_4713) (n d L : ℕ) :
    auxDef_1145 d n 0 L ≤ 2 ^ 2 ^ (L + auxDef_10055 d) := by
  have h : auxDef_1145 d n 0 L ≤ auxDef_12947 d L := by
    rw [auxDef_1145]
    exact h_step_48224 d _ _ (aux_le_lem_5964 (Nat.le_add_right L (8 * (d + 3))))
  calc auxDef_1145 d n 0 L ≤ auxDef_12947 d L + 2 := by omega
    _ ≤ (auxDef_12947 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := h_step_49494 d L

private theorem aux_le_lem_560 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_step_5812 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_lem_2266 : auxDef_5349 := by
  intro h_step_48224 h_step_49494 d n s
  induction s with
  | zero =>
    intro L
    have h := aux_lt_lem_1284 d n (L + (0 + 1) * auxDef_10055 d)
    exact (aux_le_lem_1460 h_step_48224 h_step_49494 n d L).trans (aux_le_lem_5964 (by omega))
  | succ s ih =>
    intro L
    have h_step_5485 : L + auxDef_10055 d + (s + 1) * auxDef_10055 d = L + (s + 1 + 1) * auxDef_10055 d := by
      ring
    have h_step_17163 := ih (L + auxDef_10055 d)
    rw [h_step_5485] at h_step_17163
    have h_step_3341 : L + auxDef_10055 d ≤ L + (s + 1 + 1) * auxDef_10055 d := by nlinarith
    have h_step_33213 := aux_lt_lem_1284 d n (L + (s + 1 + 1) * auxDef_10055 d)
    rw [auxDef_1145]
    exact aux_le_lem_560 (aux_le_lem_5964 (aux_le_lem_8808 d n (by omega)))
      ((aux_le_lem_3945 h_step_49494 d L).trans (aux_le_lem_5964 (by omega))) h_step_17163

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036

private theorem aux_le_lem_4361 (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem aux_le_lem_9552 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem aux_le_lem_3028 (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem aux_le_lem_6838 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem aux_lem_33353 : auxDef_9236 := by
  intro d n hd
  unfold auxDef_11820 auxDef_4299 aux_sym_5167.One.aux_sym_471 auxDef_10055
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have h_step_56180 : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((aux_le_lem_4361 d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (aux_le_lem_3028 d n).trans (by gcongr)
  exact aux_le_lem_6838 d n _ _ _ _ hf h_step_56180 (aux_le_lem_9552 _ (by omega)) hB hC

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037

namespace AuxNs5004

theorem aux_sym_6714 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end AuxNs5004

theorem aux_lem_2363 : AuxNs5004 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => AuxNs5004.aux_sym_6714 hg (h.2.1 i),
    fun i => AuxNs5004.aux_sym_6714 hg (h.2.2 i)⟩

end aux_sym_5167.AuxNs1036
