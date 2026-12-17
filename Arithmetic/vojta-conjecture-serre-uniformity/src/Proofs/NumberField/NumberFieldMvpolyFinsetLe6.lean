import Proofs.WittVector.WittNumberFieldMvpoly45
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldPlaceFinrankLe34

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_309.AuxNs5257
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

namespace AuxNs1046

variable {G : ℕ → ℕ} {b : ℕ}

theorem aux_le_lem_2481 (h : aux_sym_8606 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.aux_sym_266 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem aux_le_lem_10490 (h : aux_sym_8606 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.aux_sym_351 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem aux_le_lem_4537 (h : aux_sym_8606 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.aux_sym_32 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem aux_le_lem_123 (h : aux_sym_8606 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.aux_le_lem_6 hx) hl

theorem aux_le_lem_5211 (h : aux_sym_8606 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.aux_le_lem_55 hx) hl

theorem aux_le_lem_4196 (h : aux_sym_8606 G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.aux_le_lem_9459 c b)

theorem aux_le_lem_4522 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (AuxNs156.lift (i := 0) aux_sym_5952).le hx hi

theorem aux_lem_19097 {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : numberFieldMatrixDetDef_16 d μ C) : numberFieldMatrixDetDef_16 d μ C' := by
  intro F _ _ hd y w L Y hL hy aux_sym_5417 hind
  have h_step_54600 : 1 ≤ aux_sym_7133 F := (aux_lem_23513 F).1
  have h_step_8071 : C * aux_sym_7133 F ≤ C' * aux_sym_7133 F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, aux_sym_6395, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, aux_sym_6395, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem aux_le_lem_5775 {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end AuxNs1046


set_option maxHeartbeats 800000 in
open AuxNs1046 in
theorem aux_lem_17561 : AuxNs1046 := by
  intro h_step_39389 h_step_51950 h_step_41452 h_step_40647 hP G G' aux_sym_5952 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have h_step_52784 : 0 < r₀ := by rw [hr₀]; positivity
  have h_step_25774 : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have h_step_8946 : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : numberFieldMvpolyCoeffDef_2 γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.aux_sym_117 g).le, h2⟩
  have h_step_48168 : ∀ q, numberFieldMvpolyCoeffDef_2 γ (auxDef_117 α β (auxDef_11557 σ κ))
      (mvpolyDef_288 den num e u a E (Subtype.val : auxDef_11557 σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (h_step_51950 γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.aux_sym_117 _).le, h2⟩
  obtain ⟨C, h_step_32698, hC⟩ := short d (auxDef_11557 σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have h_step_15698 : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have h_step_37452 : |C₀| = C₀ := abs_of_nonneg h_step_15698
  have h_step_16193 : numberFieldMatrixDetDef_16 d (auxDef_11557 σ κ) C₀ := aux_lem_19097 (hC₀ ▸ le_max_left C 0) hC
  have h_step_46323 : C₀ ≤ (G (d + card (auxDef_11557 σ κ)) : ℝ) := hC₀ ▸ max_le h_step_32698 (Nat.cast_nonneg _)
  obtain ⟨c₀, h_step_31822, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, h_step_44149⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_4373, h_step_43576⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * aux_sym_4373 + W₀ + card (auxDef_11557 σ κ) * W₀ +
      (card (auxDef_11557 σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (auxDef_11557 σ κ)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_2030, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * aux_sym_2030 + 2 * w := ⟨_, rfl⟩
  obtain ⟨aux_sym_5446, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨aux_sym_1749, h_step_51704⟩ : ∃ x : ℕ, x = aux_sym_5446 + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * aux_sym_2030 + w + card (auxDef_11557 σ κ) * w +
      (card (auxDef_11557 σ κ)).factorial) := ⟨_, rfl⟩
  have h_step_50489 : (0 : ℝ) ≤ κ * k := by positivity
  have h_step_54670 : 0 ≤ W₀ := by rw [h_step_44149]; linarith [abs_nonneg C₀]
  have h_step_54717 : W₀ ≤ w := by rw [h_step_44149, h_step_37452, hw]; push_cast; linarith
  have h_step_34772 : aux_sym_4373 = aux_sym_2030 := by rw [h_step_43576, hpn]; push_cast; ring
  have h_step_23726 : T ≤ t := by rw [hT, ht, h_step_34772]; push_cast; linarith
  have aux_sym_4786 : 0 ≤ T := by
    rw [hT, h_step_34772]
    have : (0 : ℝ) ≤ (d + 1 + E) * aux_sym_2030 := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_step_30037 : K₁ ≤ K := by
    rw [hK₁, hK, h_step_34772]
    have := mul_le_mul_of_nonneg_left h_step_54717 (by positivity : (0 : ℝ) ≤ d * (1 + card (auxDef_11557 σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ aux_sym_5446 := by
    have := mul_le_mul_of_nonneg_left h_step_23726 (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left h_step_54717 (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have h_step_37854 : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) aux_sym_4786
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') h_step_54670
    linarith
  have h_step_42524 : g ≤ aux_sym_1749 := by rw [h_step_51704]; omega
  have h_step_15637 : w ≤ aux_sym_1749 := by rw [h_step_51704]; omega
  have h_step_23155 : aux_sym_5446 ≤ aux_sym_1749 := by rw [h_step_51704]; omega
  have h_step_51502 : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ aux_sym_1749 := hAa.trans (by exact_mod_cast h_step_23155)
  have h_step_39649 : W₀ ≤ aux_sym_1749 := h_step_54717.trans (by exact_mod_cast h_step_15637)
  have hdb : d ≤ aux_sym_1749 := by omega
  have h_step_42392 : 1 ≤ (aux_sym_1749 : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ aux_sym_1749 by exact_mod_cast h_step_42524) h_step_52784.le
    linarith
  obtain ⟨Γ, hΓ, h_step_53244⟩ := h_step_40647 _ W₀ r₀ d aux_sym_1749 h_step_37854 h_step_54670 h_step_52784 h_step_51502 h_step_39649 hdb h_step_42392
  have h_step_1760 : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * aux_sym_1749 ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * aux_sym_1749 ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (h_step_53244 j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * aux_sym_1749 ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have h_step_8127 : wittMvpolyMatrixDef_11 d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', h_step_37195, h_step_39170⟩ := wide d (auxDef_117 α β (auxDef_11557 σ κ))
    (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) n (d + 1) k' hn (by omega)
  have h_step_33345 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have aux_sym_6360 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have aux_sym_3262 : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_step_4448 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_step_54977 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have h_step_45741 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have aux_sym_1247 : 2 ≤ G^[2] g := aux_le_lem_4196 hG 2
  have aux_sym_2187 : 3 ≤ G^[3] g := aux_le_lem_4196 hG 3
  have aux_sym_3490 : 4 ≤ G^[4] g := aux_le_lem_4196 hG 4
  have aux_sym_6523 : 6 ≤ G^[6] g := aux_le_lem_4196 hG 6
  have h_step_23250 : 8 ≤ G^[8] g := aux_le_lem_4196 hG 8
  have h_step_40178 : κ + 1 ≤ G^[1] g := aux_le_lem_2481 hG h_step_4448 l1
  have lm : card (auxDef_11557 σ κ) ≤ G^[2] g := (h_step_41452 σ κ).trans (aux_le_lem_4537 hG h_step_40178 h_step_45741)
  have h_step_8940 : G g ≤ G^[1] g := aux_le_lem_123 hG aux_sym_6360
  have h_step_35810 : G (d + card (auxDef_11557 σ κ)) ≤ G^[4] g := aux_le_lem_123 hG (aux_le_lem_2481 (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 3) hG aux_sym_1247 (aux_le_lem_10490 (l := 1) hG h_step_4448 aux_sym_3262)) h_step_35810
  have h_step_5099 : aux_sym_2030 ≤ G^[4] g := by
    rw [hpn]; exact aux_le_lem_2481 hG (aux_le_lem_10490 (l := 2) hG h_step_8940 (aux_le_lem_2481 (l := 1) hG aux_sym_3262 l1)) (aux_le_lem_10490 (l := 3) hG aux_sym_1247 ld)
  have aux_sym_5739 : d + 1 ≤ G^[1] g := aux_le_lem_2481 hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 6) hG (aux_le_lem_2481 (l := 2) hG aux_sym_3262 (aux_le_lem_10490 (l := 1) hG la aux_sym_3262))
      (aux_le_lem_10490 (l := 5) hG (aux_le_lem_2481 (l := 2) hG aux_sym_5739 lE) h_step_5099)) (aux_le_lem_10490 (l := 6) hG aux_sym_1247 lw)
  have h_step_36556 : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    aux_le_lem_2481 hG (aux_le_lem_2481 (l := 7) hG (aux_le_lem_2481 (l := 6) hG (aux_le_lem_2481 (l := 5) hG (aux_le_lem_2481 (l := 4) hG
      (aux_le_lem_2481 (l := 3) hG (aux_le_lem_2481 (l := 2) hG ld h_step_8940) ln) aux_sym_3262) la) la') h_step_4448) lE
  have h_step_34285 : c₀ ≤ G^[9] g := h_step_31822.trans (aux_le_lem_123 hG h_step_36556)
  have h_step_22684 : aux_sym_5446 ≤ G^[13] g := by
    rw [haN]
    exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 12) hG (aux_le_lem_2481 (l := 11) hG (aux_le_lem_10490 (l := 10) hG h_step_34285 lt) l1)
      (aux_le_lem_10490 (l := 6) hG la' lw)) (aux_le_lem_10490 (l := 6) hG (aux_le_lem_10490 (l := 1) hG ld la') lw)
  have h_step_27578 : aux_sym_1749 ≤ G^[15] g := by rw [h_step_51704]; exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 14) hG h_step_22684 lw) aux_sym_6360
  have h_step_15400 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := h_step_1760.trans (aux_le_lem_10490 hG ld (aux_le_lem_4537 (l := 19) hG
    (aux_le_lem_2481 (l := 18) hG (aux_le_lem_10490 (l := 17) hG aux_sym_6523 (aux_le_lem_4537 (l := 16) hG h_step_27578 aux_sym_2187)) aux_sym_1247) aux_sym_5739))
  have h_step_35423 : k₀ ≤ G^[22] g := by rw [hk₀]; exact aux_le_lem_123 hG (aux_le_lem_2481 (l := 21) hG h_step_36556 h_step_15400)
  have h_step_48776 : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 h_step_23726).trans lt
  have h_step_17297 : card (auxDef_11557 σ κ) * card (auxDef_11557 σ κ) ≤ G^[3] g := aux_le_lem_10490 hG lm lm
  have h_step_15435 : card (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) =
      card β + (2 + card (auxDef_11557 σ κ) * card (auxDef_11557 σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have h_step_25635 : card (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) ≤ G^[5] g := by
    rw [h_step_15435]; exact aux_le_lem_2481 hG h_step_54977 (aux_le_lem_2481 (l := 4) hG aux_sym_1247 h_step_17297)
  have h_step_7115 : ∑ _q : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have h_step_33886 : ∑ _q : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ, G (g + 2) ≤ G^[6] g := by
    rw [h_step_7115]; exact aux_le_lem_10490 hG h_step_25635 (aux_le_lem_123 (l := 4) hG (aux_le_lem_2481 (l := 3) hG aux_sym_6360 aux_sym_1247))
  have h_step_55577 : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 h_step_30037).trans ?_
    rw [hK]
    exact aux_le_lem_2481 hG aux_sym_3262 (aux_le_lem_10490 (l := 9) hG ld (aux_le_lem_2481 (l := 8) hG (aux_le_lem_2481 (l := 7) hG
      (aux_le_lem_2481 (l := 6) hG (aux_le_lem_10490 (l := 5) hG aux_sym_1247 h_step_5099) lw) (aux_le_lem_10490 (l := 6) hG lm lw)) (aux_le_lem_5211 (l := 3) hG lm)))
  have h_step_24051 : k' ≤ G^[28] g := by
    rw [hk']
    exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 27) hG (aux_le_lem_2481 (l := 26) hG (aux_le_lem_2481 (l := 25) hG (aux_le_lem_2481 (l := 24) hG
      (aux_le_lem_2481 (l := 23) hG h_step_35423 aux_sym_3262) aux_sym_1247) h_step_48776) h_step_15400) h_step_33886) h_step_55577
  have h_step_44439 : card (auxDef_117 α β (auxDef_11557 σ κ)) = card α + card β +
      (4 + (card (auxDef_11557 σ κ) + card (auxDef_11557 σ κ) * (card (auxDef_11557 σ κ) * 2))) := by
    simp only [auxDef_117, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h_step_52466 : card (auxDef_117 α β (auxDef_11557 σ κ)) ≤ G^[7] g := by
    rw [h_step_44439]
    exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 1) hG lα h_step_54977) (aux_le_lem_2481 (l := 6) hG aux_sym_3490 (aux_le_lem_2481 (l := 5) hG lm
      (aux_le_lem_10490 (l := 4) hG lm (aux_le_lem_10490 (l := 3) hG lm aux_sym_1247))))
  have h_step_8956 : G (d + card (auxDef_117 α β (auxDef_11557 σ κ)) +
      card (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    aux_le_lem_123 hG (aux_le_lem_2481 (l := 29) hG (aux_le_lem_2481 (l := 11) hG (aux_le_lem_2481 (l := 10) hG (aux_le_lem_2481 (l := 9) hG
      (aux_le_lem_2481 (l := 8) hG ld h_step_52466) h_step_25635) ln) aux_sym_5739) h_step_24051)
  have h_step_41258 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (aux_le_lem_4522 aux_sym_5952 aux_sym_6360)
  have h_step_28945 : ((4 * g * (G (d + card (auxDef_11557 σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast aux_le_lem_4522 aux_sym_5952 (aux_le_lem_10490 (l := 6) hG (aux_le_lem_10490 (l := 5) hG aux_sym_3490 aux_sym_6360) (aux_le_lem_2481 (l := 5) hG h_step_35810 l1))
  have h_step_47797 : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast aux_le_lem_4522 aux_sym_5952 (aux_le_lem_2481 (l := 11) hG (aux_le_lem_10490 (l := 10) hG (aux_le_lem_10490 (l := 9) hG h_step_23250 lE)
      (aux_le_lem_4537 (l := 3) hG ld aux_sym_1247)) l1)
  have h_step_9479 := aux_le_lem_4522 aux_sym_5952 (aux_le_lem_10490 (l := 31) hG
    (aux_le_lem_2481 (l := 7) hG h_step_33886 l1) h_step_8956)
  have h_step_30625 : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [h_step_37452, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at h_step_28945
    have := mul_le_mul_of_nonneg_left h_step_46323 (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h_step_47797
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ, G (g + 2) = S at h_step_9479 ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (auxDef_117 α β (auxDef_11557 σ κ)) +
        card (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast h_step_9479
    have := mul_le_mul_of_nonneg_right h4 h_step_33345.le
    have := mul_le_mul_of_nonneg_left h_step_37195 (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have h_step_4685 : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos h_step_52784 (by positivity))) (lt_min (by positivity) (div_pos h_step_33345
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact aux_le_lem_5775 h_step_30625 (aux_le_lem_5775 h_step_30625 h₁ h₂) (aux_le_lem_5775 h_step_30625 h₃ h₄)
  have h_step_48339 := h_step_39389 aux_lem_23513 hP γ α β σ den num e u n k d a a' κ E r₀ hn h_step_52784 (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ h_step_48168 h_step_16193 h_step_8127 (by subst h_step_44149 h_step_43576 hT hK₁; exact ⟨hΓ, hk'.ge⟩) h_step_33345 h_step_39170 h_step_4685
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' h_step_34892 h_step_12634
  obtain ⟨H, hH, hhom, aux_sym_8282, aux_sym_398⟩ := h_step_48339 F hd J γ' c z τ M hIP hγ' h_step_34892 h_step_12634
  have h_step_35628 : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (aux_lem_23513 F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) h_step_4685.le).le
  exact ⟨H, hH, hhom, fun i => (aux_sym_8282 i).trans (mul_le_mul_of_nonneg_right hr₀r h_step_35628), aux_sym_398⟩

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs207
