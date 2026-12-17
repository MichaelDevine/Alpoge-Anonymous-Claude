import Proofs.WittVector.WittNumberFieldPlace5
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyPolyLt
import Proofs.NumberField.NumberFieldPlaceFinrankLe34

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309 Height
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

namespace AuxNs3555

def auxDef_3738 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem aux_le_lem_5683 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.aux_sym_266 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.aux_sym_351 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_11972 {γ ι ζ φ : Type} {𝒜 : aux_sym_280 γ ι ζ φ} {g g' : ℕ} (h : AuxNs3237 g 𝒜) (hg : g ≤ g') :
    AuxNs3237 g' 𝒜 :=
  ⟨aux_sym_6714 h.1 hg, ⟨h.2.1.1.trans hg, fun k => aux_sym_6714 (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => aux_sym_6714 ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => aux_sym_6714 ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_674 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, AuxNs5739.aux_sym_7452, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := AuxNs5739.aux_sym_8418 (x ^ i) x
    push_cast
    linarith

theorem log_finset_le_lem_50 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, AuxNs5739.aux_sym_2091, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := AuxNs5739.aux_le_lem_992 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem le_of_mvpoly_lem_12 {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : aux_sym_388 g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (aux_sym_636 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : AuxNs6360 g (Sum.elim c t) (aux_sym_636 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (aux_sym_636 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_step_41509

theorem le_of_mvpoly_poly_lem_12 {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : AuxNs4315 g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (aux_sym_4395 : ht ϑ ≤ L) :
    ht (mvpolyPolyEvalDef_14 c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.eval₂_eq_sum_range]
  have h_step_12338 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (aux_sym_636 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := AuxNs5739.aux_sym_8418 (aux_sym_636 c t (P.coeff i)) (ϑ ^ i)
    have h2 := aux_le_lem_674 ϑ i
    have h3 := le_of_mvpoly_lem_12 hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold aux_sym_4157.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have aux_sym_8921 : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), aux_sym_636 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (aux_sym_636 c t (P.coeff i) * ϑ ^ i)) :=
        log_finset_le_lem_50 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum h_step_12338
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right aux_sym_8921 hB0

theorem le_of_mvpoly_poly_lem_5 {G : ℕ → ℕ} (hQ : numberFieldSumDef_3 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : AuxNs4315 g P) (hD : aux_sym_388 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (aux_sym_5952 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (aux_sym_4395 : ht ϑ ≤ (g + 1) * J) :
    ht (mvpolyPolyEvalDef_14 c t ϑ P / aux_sym_636 c t D) ≤ auxDef_3738 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := le_of_mvpoly_poly_lem_12 hQ hP c t ϑ hL hc ht' aux_sym_4395
  have h2 := le_of_mvpoly_lem_12 hQ hD c t hc ht'
  have h3 := AuxNs5739.aux_le_lem_9477 (mvpolyPolyEvalDef_14 c t ϑ P) (aux_sym_636 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 h_step_41509
    linarith
  have aux_sym_10106 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left aux_sym_10106 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold auxDef_3738
  push_cast
  nlinarith

end Height

end AuxNs3555

open AuxNs3555 AuxNs5739 in
theorem aux_lem_13874 : AuxNs3555 := by
  intro denominator G G' hGG' aux_sym_8214 merge aux_sym_2690 input h_step_30627 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn h_step_39163 h_step_39156 hsize hcover hδ aux_sym_9176 hr
  classical
  have hG := hGG'.1
  have aux_sym_8186 := aux_lem_23513
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have aux_sym_6035 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_step_5863, h_step_28798, h_step_37129, hpres⟩ := aux_sym_2690 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (aux_lem_11972 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (aux_lem_11972 hcover (by omega)) (aux_sym_6714 h_step_5863 (by omega)) (aux_sym_6714 h_step_28798 (by omega))
    (fun l => aux_sym_6714 (h_step_37129 l) (by omega))
  obtain ⟨aux_sym_3535, h_step_30659⟩ : ∃ aux_sym_3535 : ℕ, aux_sym_3535 = auxDef_3738 G g := ⟨_, rfl⟩
  obtain ⟨AuxStruct196, h_step_3486, h_step_10881⟩ := merge ζ φ d (n * k) (aux_sym_3535 + g * g + g) (aux_sym_3535 : ℝ) (by omega)
    (by exact_mod_cast (show aux_sym_3535 ≤ aux_sym_3535 + g * g + g by omega))
  obtain ⟨km, aux_sym_9143⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + AuxStruct196 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have aux_sym_4448 : d ≤ g := by omega
  have h_step_17945 : card (σ ⊕ ν) ≤ g := by omega
  have h_step_24319 : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl aux_sym_4448) h_step_17945) le_rfl
  have h_step_20077 : d * card γ ≤ g * g := Nat.mul_le_mul aux_sym_4448 (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have h_step_3248 : k + 1 ≤ km := by omega
  have h_step_18379 : 0 < km := by omega
  have h_step_47642 : (AuxStruct196 : ℝ) ≤ km := by exact_mod_cast (show AuxStruct196 ≤ km by omega)
  have aux_sym_7198 : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have h_step_54714 : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have h_step_14534 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_step_47240 : (0 : ℝ) < km := by exact_mod_cast h_step_18379
  have h_step_48850 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_step_47240 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_step_14534 aux_sym_6035.le, hδ]
  obtain ⟨aux_sym_3479, h_step_56129⟩ : ∃ aux_sym_3479 : ℕ, aux_sym_3479 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_step_18826 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_step_34359 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_step_31073, h_step_33031, h_step_2738⟩ := aux_sym_8214 (Option γ) (aux_sym_311 (σ ⊕ ν) φ) (auxDef_230 ζ φ) (Option σ) den num
    aux_sym_311.aux_sym_167 (.inr (.inr 0)) n km d e aux_sym_3479 r hn h_step_18379
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (aux_sym_6714 h_step_5863 (by omega)) (fun l => aux_sym_6714 (h_step_37129 l) (by omega))
    (by
      have : (g : ℝ) ≤ aux_sym_3479 := by exact_mod_cast (show g ≤ aux_sym_3479 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_step_19897 : 0 < h_step_31073 := by
    by_contra h
    have : (G aux_sym_3479 : ℝ) * h_step_31073 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [h_step_33031, this]
  obtain ⟨aux_sym_9724, h_step_22640⟩ : ∃ aux_sym_9724 : ℝ,
      aux_sym_9724 = min 1 (min (h_step_31073 / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * AuxStruct196 + 1))) := ⟨_, rfl⟩
  have h_step_23957 : 0 < aux_sym_9724 := by rw [h_step_22640]; positivity
  have h_step_50593 : aux_sym_9724 ≤ 1 := by rw [h_step_22640]; exact min_le_left _ _
  have h_step_1137 : aux_sym_9724 ≤ h_step_31073 / (2 * d * card γ + 1) := by
    rw [h_step_22640]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h_step_21548 : aux_sym_9724 ≤ δ / (2 * (d + 1) * AuxStruct196 + 1) := by
    rw [h_step_22640]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_step_51935 : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have h_step_35682 : (0 : ℝ) < 2 * (d + 1) * AuxStruct196 + 1 := by positivity
  have h_step_2666 : 2 * d * card γ * aux_sym_9724 ≤ h_step_31073 := by
    have := (le_div_iff₀ h_step_51935).mp h_step_1137
    linear_combination this + h_step_23957.le
  have h_step_733 : ((d : ℝ) + 1) * AuxStruct196 * aux_sym_9724 ≤ δ / 2 := by
    have := (le_div_iff₀ h_step_35682).mp h_step_21548
    linear_combination this / 2 + h_step_23957.le / 2
  have h_step_22850 : 1 ≤ (G' g : ℝ) * aux_sym_9724 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G aux_sym_3479 + (2 * (d + 1) * AuxStruct196 + 1) * g + 1 := ⟨_, rfl⟩
    have aux_sym_7933 : g ≤ G^[0] g := le_rfl
    have aux_sym_6553 : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; show g + 1 ≤ G g; omega
    have h_step_8500 : 1 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; show 1 ≤ G g; omega
    have h_step_34192 : 2 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; show 2 ≤ G g; omega
    have h_step_45240 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_step_39172 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
    have ld : d ≤ G^[0] g := aux_sym_4448
    have h_step_21943 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have aux_sym_5739 : d + 1 ≤ G^[1] g := by omega
    have sq := hG.aux_sym_32 l1 h_step_34192
    have aux_sym_9620 := hG.aux_sym_32 l1 h_step_45240
    have a1 := (aux_le_lem_5683 hG aux_sym_6553 sq).2
    have a2 := (aux_le_lem_5683 hG aux_sym_7933 l1).2
    have a3 := (aux_le_lem_5683 hG h_step_8500 a1).1
    have aux_sym_6438 := (aux_le_lem_5683 hG a3 a2).1
    have aux_sym_6135 := (aux_le_lem_5683 hG l1 aux_sym_6438).2
    have aux_sym_1912 := (le_of_eq h_step_30659).trans (aux_le_lem_5683 hG aux_sym_6135 a1).1
    have aux_sym_8407 := (aux_le_lem_5683 hG aux_sym_7933 aux_sym_7933).2
    have aux_sym_5404 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG aux_sym_1912 aux_sym_8407).1 aux_sym_7933).1
    have nm := h_step_3486.trans (hG.aux_le_lem_6 aux_sym_5404)
    have c2 := hG.aux_le_lem_6 (aux_le_lem_5683 hG aux_sym_7933 aux_sym_8407).1
    have aux_sym_10046 := hG.aux_le_lem_6 (aux_le_lem_5683 hG c2 aux_sym_7933).1
    have h_step_21085 := (le_of_eq aux_sym_9143).trans (aux_le_lem_5683 hG (aux_le_lem_5683 hG aux_sym_10046 nm).1 aux_sym_9620).1
    have h_step_23974 := (le_of_eq h_step_56129).trans (aux_le_lem_5683 hG (aux_le_lem_5683 hG h_step_21085 c2).1 (aux_le_lem_5683 hG h_step_39172 sq).2).1
    have f1 := hG.aux_le_lem_6 h_step_23974
    have aux_sym_9222 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG (aux_le_lem_5683 hG h_step_34192 ld).2 h_step_21943).2 h_step_8500).1
    have aux_sym_8421 := (aux_le_lem_5683 hG aux_sym_9222 f1).2
    have aux_sym_1493 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG (aux_le_lem_5683 hG h_step_34192 aux_sym_5739).2 nm).2 h_step_8500).1
    have t10 := (aux_le_lem_5683 hG (aux_le_lem_5683 hG aux_sym_8421 (aux_le_lem_5683 hG aux_sym_1493 aux_sym_7933).2).1 h_step_8500).1
    have h_step_41943 : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G aux_sym_3479 + (2 * (d + 1) * AuxStruct196 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have h_step_30666 : (0 : ℝ) ≤ G aux_sym_3479 := Nat.cast_nonneg _
    have aux_sym_6804 : (0 : ℝ) ≤ AuxStruct196 := Nat.cast_nonneg _
    have aux_sym_9572 : 1 ≤ (T : ℝ) * aux_sym_9724 := by
      rw [h_step_22640, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G aux_sym_3479 + (2 * (d + 1) * AuxStruct196 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_step_51935, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left h_step_33031 h_step_51935.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * AuxStruct196 + 1) * g + 1) * h_step_31073 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ h_step_35682, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ h_step_35682.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G aux_sym_3479 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact aux_sym_9572.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_41943) h_step_23957.le)
  refine ⟨aux_sym_9724, h_step_22850, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_step_36891 aux_sym_4395 hD aux_sym_5102 hβ hfin hinf horder
  have h_step_18584 : aux_sym_7133 F ≤ aux_sym_9724 * J := hdisc
  have h_step_8284 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_35628 : 0 < J := by
    by_contra h
    have : aux_sym_9724 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_23957.le (not_lt.mp h)
    linarith only [this, h_step_18584, h_step_8284]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_step_35628.le h_step_50593
    linarith only [this, h_step_18584, h_step_8284]
  have h_step_2009 : aux_sym_7133 F ≤ J := h_step_18584.trans (mul_le_of_le_one_left h_step_35628.le h_step_50593)
  have h_step_40677 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => ((aux_sym_8186 F).2 x 0).2.2.2.1
  have h_step_28746 : ∀ m : ℤ, aux_sym_2211 (m : 𝓞 F) = aux_sym_17 m := fun m => ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_step_31856 : (0 : ℝ) ≤ g * J := by positivity
  have h_step_23322 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right aux_sym_9176 h_step_35628.le
  have h_step_25441 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [h_step_35628]
  have aux_sym_10160 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right h_step_50593 h_step_35628.le
    linarith only [hc i, this, h_step_31856]
  have h_step_14728 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_step_36891 l).trans (h_step_23322.trans h_step_25441)
  have h_step_43734 : ht ϑ ≤ (g + 1) * J := aux_sym_4395.trans (h_step_23322.trans h_step_25441)
  have hz : ∀ f i, ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) ≤ (aux_sym_3535 : ℝ) * J := fun f i => by
    rw [h_step_30659]; exact le_of_mvpoly_poly_lem_5 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ aux_sym_10160 h_step_14728 h_step_43734
  have h_step_17477 : ∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D ≠ 0 ∧
      ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) ≤ (aux_sym_3535 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_step_30659]; exact le_of_mvpoly_poly_lem_5 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ aux_sym_10160 h_step_14728 h_step_43734⟩
  obtain ⟨AuxStruct65, aux_sym_3429, h_step_49703, h_step_21718, hyc⟩ := denominator F γ c
  obtain ⟨aux_sym_4937, aux_sym_6810, h_step_42068, h_step_13953, aux_sym_5826⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (aux_sym_9724 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, aux_sym_9724 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (h_step_36891 l).trans h_step_23322
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_20616 : Real.log AuxStruct65 ≤ d * (Fintype.card γ * (aux_sym_9724 * J)) := by
    rw [← hdR]; exact h_step_21718.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_step_24299 : ∀ g, aux_sym_2211 (aux_sym_3429 g) ≤ 2 * d * (Fintype.card γ * (aux_sym_9724 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_step_43343 : Real.log aux_sym_4937 ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact h_step_13953.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_step_36007 : ∀ l, aux_sym_2211 (aux_sym_6810 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (aux_sym_5826 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_step_14652 : aux_sym_2211 (AuxStruct65 : 𝓞 F) = Real.log AuxStruct65 := by
    rw [← log_eq_lem_24 AuxStruct65 h_step_49703, ← h_step_28746]; norm_cast
  have h_step_48505 : aux_sym_2211 (aux_sym_4937 : 𝓞 F) = Real.log aux_sym_4937 := by
    rw [← log_eq_lem_24 aux_sym_4937 h_step_42068, ← h_step_28746]; norm_cast
  have h_step_40346 : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right aux_sym_7198 h_step_35628.le
    linarith only [this]
  obtain ⟨nn, ww, aux_sym_6666, gg, U, M, μ, h_step_43627, h_step_39372, h_step_36821, hyg, h_step_20257, h_step_55386, h_step_23455, h_step_19085, aux_sym_7333, h_step_29749, h_step_27654, hS0, aux_sym_8526, hnorm⟩ :=
    h_step_10881 F hd J (fun f i => mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D)
      (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b h_step_2009 hz h_step_17477 hfin hinf
  obtain ⟨aux_sym_1305, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_step_12390 : 0 ≤ h_step_43627 := (h_step_40677 _).trans (h_step_36821 aux_sym_1305 true).2.1
  have h_step_48164 : 0 ≤ h_step_39372 := (h_step_40677 _).trans (hyg aux_sym_1305).1
  let x : aux_sym_311 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (aux_sym_4937 : 𝓞 F) aux_sym_6810)
    (Sum.elim (fun q => if q.2 = 2 then aux_sym_6666 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : auxDef_230 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let aux_sym_5578 : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (AuxStruct65 : 𝓞 F) aux_sym_3429
  let τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_step_39372 / J else if q.2 = 3 then (km : ℝ) else h_step_43627 / J)
        (fun j => if j = 0 then (km : ℝ) else aux_sym_2211 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_step_43627 / J)
  have hxd : ∀ f s, x (aux_sym_311.aux_decl_360 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = aux_sym_6666 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (aux_sym_3429 g) = algebraMap (𝓞 F) F (AuxStruct65 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (aux_sym_6810 l) = algebraMap (𝓞 F) F (aux_sym_4937 : 𝓞 F) * t l
      rw [map_natCast]; exact (aux_sym_5826 l).1) aux_sym_5102
  dsimp only at hP
  obtain ⟨h_step_13888, -, h_step_16068⟩ := hP
  have h_step_18403 := fun j s => sum_prod_lem_33 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (aux_sym_636 c t 𝒜.D)
    (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f true)) ^ (n * k)
      / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (aux_sym_6666 f : F) * nn f true ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have aux_sym_6639 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (aux_sym_311.aux_decl_360 f false)) ^ (n * k)
      / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have aux_sym_8200 : ∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have aux_sym_8036 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_step_13888.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (Nat.cast_ne_zero.mpr h_step_49703.ne'))
    · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (Nat.cast_ne_zero.mpr h_step_42068.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (h_step_36821 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_23455)
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 aux_sym_7333)
    · rw [h_step_18403, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero aux_sym_8200 hS0)
  have hden : algebraMap (𝓞 F) F (aux_sym_636 c' x den) =
      aux_sym_636 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := alg_hom_of_number_field_mvpoly_lem _ _ _
  have hrel := (h_step_16068 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show aux_sym_636 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) := ((h_step_36821 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_step_18403, h_step_18403, hS, aux_sym_6639]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f)) * aux_sym_8526⟩
  have h_step_1326 : (AuxStruct196 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_step_47642 h_step_35628.le
  have h_step_15598 : 2 * ((d : ℝ) * (Fintype.card γ * (aux_sym_9724 * J))) ≤ h_step_31073 * J := by
    have := mul_le_mul_of_nonneg_right h_step_2666 h_step_35628.le
    linear_combination this
  have h_step_32429 : 0 ≤ (d : ℝ) * (Fintype.card γ * (aux_sym_9724 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have aux_sym_2202 : AuxNs6790 den num km h_step_31073 J c' aux_sym_5578 τ (AuxStruct65 : ℤ) := by
    refine ⟨h_step_18584.trans (mul_le_mul_of_nonneg_right ?_ h_step_35628.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : aux_sym_9724 ≤ h_step_31073 := h_step_1137.trans (div_le_self h_step_19897.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show aux_sym_2211 (AuxStruct65 : 𝓞 F) ≤ h_step_31073 * J
        rw [h_step_14652]
        linear_combination h_step_20616 + h_step_32429 + h_step_15598
      | some g =>
        show aux_sym_2211 (aux_sym_3429 g) ≤ h_step_31073 * J
        linear_combination h_step_24299 g + h_step_15598
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show aux_sym_2211 (aux_sym_4937 : 𝓞 F) ≤ km * J
          rw [h_step_48505]
          linear_combination h_step_43343 + hpost + h_step_40346
        | some l =>
          exact ⟨(h_step_36007 l).trans h_step_40346, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (nn f false) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f false).2.1
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (nn f true) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f true).2.1
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 (aux_sym_6666 f) ≤ h_step_39372 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (hyg f).1
          · show h_step_39372 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_55386.trans h_step_1326
        · refine ⟨?_, le_rfl⟩
          show aux_sym_2211 (gg f) ≤ km * J
          exact (hyg f).2.trans h_step_1326
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show aux_sym_2211 U ≤ km * J
          exact h_step_19085.trans h_step_1326
        · refine ⟨?_, ?_⟩
          · show aux_sym_2211 M ≤ aux_sym_2211 M / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']
          · show aux_sym_2211 M / J ≤ km
            rw [div_le_iff₀ h_step_35628]
            exact (h_step_29749.trans (mul_le_mul_of_nonneg_left h_step_2009 (Nat.cast_nonneg AuxStruct196))).trans h_step_1326
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show aux_sym_2211 μ ≤ km * J
          exact h_step_27654.trans h_step_1326
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show aux_sym_2211 (ww f s i) ≤ h_step_43627 / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact ((h_step_36821 f s).2.2 i).2
          · show h_step_43627 / J ≤ km
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_1326
    · intro h0
      have h_step_51736 : aux_sym_636 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_step_51736, map_zero])
    · intro l
      show aux_sym_636 c' x den * w' l = aux_sym_636 c' x (num l)
      apply inj
      rw [map_mul, hden, alg_hom_of_number_field_mvpoly_lem]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_step_49703.ne', ?_⟩
      rw [log_eq_lem_24 AuxStruct65 h_step_49703]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_step_35628.le h_step_50593)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_step_54714 h_step_35628.le
      linear_combination h_step_20616 + h1 + h2
  have h_step_53492 : 0 ≤ aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J) := by
    have := h_step_40677 M
    positivity
  have h_step_32336 : ((d : ℝ) * (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) + 1 / km) * J ≤
      aux_sym_17 (Algebra.norm ℤ (aux_sym_5578 (.inl (.inr (.inr 0))))) := by
    show _ ≤ aux_sym_17 (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) + 1 / km) * J =
        d * aux_sym_2211 M + d * (h_step_39372 + ((n * k : ℕ) : ℝ) * h_step_43627) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * aux_sym_2211 M ≤ d * (AuxStruct196 * aux_sym_7133 F) := mul_le_mul_of_nonneg_left h_step_29749 (Nat.cast_nonneg d)
    have h_step_54995 : ((d : ℝ) + 1) * AuxStruct196 * aux_sym_7133 F ≤ ((d : ℝ) + 1) * AuxStruct196 * (aux_sym_9724 * J) :=
      mul_le_mul_of_nonneg_left h_step_18584 (by positivity)
    have h_c : ((d : ℝ) + 1) * AuxStruct196 * aux_sym_9724 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_733 h_step_35628.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_step_48850 h_step_35628.le
    linear_combination hnorm + horder + h_a + h_step_54995 + h_c + h_e
  have aux_sym_9871 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (AuxStruct65 : ℤ) → ∀ s : 𝓞 F →+* WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
      AuxNs409 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ
        (aux_sym_2211 M / J + h_step_39372 / J + ((n * k : ℕ) : ℝ) * (h_step_43627 / J)) e km := by
    intro p _ hp h_step_13302 s
    have h_step_24050 : ¬ p ∣ AuxStruct65 := fun h => h_step_13302 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (AuxStruct65 : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (AuxStruct65 : WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).coeff 0 =
          WittVector.constantCoeff (AuxStruct65 : WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_step_24050 ((CharP.cast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p AuxStruct65).mp h0)
    have hu : s (AuxStruct65 : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_step_32556 := of_number_field_mvpoly_lem_3 hI AuxStruct65 aux_sym_3429 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, aux_sym_8602, h_step_43335, h_step_47082, hQ⟩ := h_step_39156 p (by omega) _ h_step_32556
    have h_step_37944 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (aux_sym_3429 g)) := fun g => by
      show s (aux_sym_3429 g) = s (AuxStruct65 : 𝓞 F) * (↑hsN.unit⁻¹ * s (aux_sym_3429 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ h_step_43627 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ h_step_39372 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_step_43627 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ h_step_37944 m Q A R h aux_sym_8602 h_step_43335 h_step_47082 hQ τ (h_step_43627 / J) (h_step_39372 / J) (div_nonneg h_step_12390 h_step_35628.le) hτ km hkk'
  have aux_sym_4336 := h_step_2738 F hd J _ c' aux_sym_5578 τ (AuxStruct65 : ℤ) aux_sym_2202 h_step_53492 h_step_32336 aux_sym_9871
  exact of_number_field_alg_hom_lem_3 aux_sym_8186 _ (aux_sym_4937 : 𝓞 F) (Nat.cast_ne_zero.mpr h_step_42068.ne') (fun l => aux_sym_6810 (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (aux_sym_5826 (.inl l)).1) aux_sym_4336

end aux_sym_5167.V.aux_sym_7037.AuxNs207
