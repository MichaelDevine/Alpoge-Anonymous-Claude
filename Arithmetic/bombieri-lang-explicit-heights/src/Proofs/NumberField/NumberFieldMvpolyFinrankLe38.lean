module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.NumberField.NumberFieldMvpolyFinrank70

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.V.AuxNs6103
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_6409
open Fintype (card)

namespace AuxNs6863

theorem aux_le_lem_8524 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_step_49295 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C := by
  have aux_sym_6653 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have aux_sym_5417 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_step_12408 : (0 : ℝ) ≤ R := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC aux_sym_6653.le
    nlinarith
  rw [div_le_iff₀ aux_sym_6653]
  have e1 : (m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C) * d =
      m * S + m * L + k * H + (1 / (g + 1) : ℝ) * H + C * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem aux_le_lem_1032 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g) + (m + 2) * R ≤ G' g) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  obtain ⟨hb1, hb2, -, h_step_34045⟩ := aux_sym_6409.aux_le_lem_1032 hL g
  have hG := hL.1
  refine ⟨hb1, hb2, fun m R hm hR => ?_, h_step_34045⟩
  have hg : g ≤ G^[0] g := le_rfl
  have h_step_2695 : G g ≤ G^[1] g := aux_le_lem_6 hG hg
  have h2 : G (G g) ≤ G^[2] g := aux_le_lem_6 hG h_step_2695
  have aux_sym_3668 : m ≤ G^[2] g := hm.trans (aux_le_lem_5421 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (aux_le_lem_5683 hG aux_sym_3668 h2).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (aux_le_lem_2123 hG g)
  have h4 : (m + 2) * R ≤ G^[3] g :=
    (aux_le_lem_5683 hG hm1 (hR.trans h_step_2695)).2.trans (aux_le_lem_5421 hG (by norm_num) g)
  exact (aux_le_lem_5683 hG h3 h4).1.trans ((aux_le_lem_5421 hG (by norm_num : 4 ≤ 99) g).trans (hL.2 g))

theorem finrank_log_le_of_number_field_lem_42 {G' : ℕ → ℕ} (h_step_22293 : numberFieldFinrankAevalDef_3) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : AuxNs3351 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * (P.logSumDef_13 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G' g := by
  have aux_sym_6647 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [aux_sym_6647, logHeight_zero, zero_div]
  have := (h_step_22293 P F y).2.1
  have := logHeight_nonneg y
  have := log_le_lem_384 F
  positivity

end AuxNs6863

open AuxNs6863 in
theorem aux_lem_26001 : auxDef_2536 := by
  classical
  intro h_step_5812 h_step_22293 G G' hL h_step_4500 h_step_39162 h_step_37631 h_step_21768 g P T m k N f 𝒞 p q h_step_13557 h_step_55255 hCB _ hpq F _ _ aux_sym_8921 y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, h_step_52102, h_step_34045⟩ := AuxNs6863.aux_le_lem_1032 hL g
  by_cases hf : f = 0
  · exact Or.inr (AuxNs6863.finrank_log_le_of_number_field_lem_42 h_step_22293 hf hpq F y hy)
  obtain ⟨n, R, u, h_step_4515, hnR, h_step_36198, h_step_43650, hR, hu, aux_sym_5952, h_step_18849⟩ := h_step_37631 g P T m k N f 𝒞 hf h_step_55255 h_step_13557 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (aux_le_lem_2123 hG g)
  obtain ⟨h_step_4231, h_step_49999, h_step_42216⟩ := h_step_21768 (G g) P T (Fin n) u (aux_sym_9639 hg₁ h_step_55255) h_step_13557
    (by rw [Fintype.card_fin]; omega) (fun β i => aux_sym_3880 hg₁ (hu β i)) aux_sym_5952
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have h_step_35702 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (aux_le_lem_2123 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_step_55255.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_step_55255.1; have := aux_le_lem_2123 hG g; omega
  have aux_sym_10797 : E.AuxStruct302 (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => aux_sym_10705 (by omega) (h_step_55255.2.2.1 l)⟩
  have h_step_34634 : AuxNs1384 (G g + G (G g)) E.y (h_step_4515 ∪ h_step_4231) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_step_36198.1 h_step_49999.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact aux_sym_10705 (by omega) (h_step_36198.2 a ha)
    · exact aux_sym_10705 (by omega) (h_step_49999.2 a ha)
  obtain ⟨h, h_step_37174, aux_sym_8602, h_step_47119⟩ := h_step_39162 E _ (Fin (P.M + 1)) P.x (h_step_4515 ∪ h_step_4231) aux_sym_10797 P.intermediate_field_fld_3 h_step_34634
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_step_8519, h_step_14151, h_step_21811⟩ := h_step_4500.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => aux_sym_10705 ((hg₁.trans h_step_35702).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (aux_le_lem_2123 hG _)))) (h_step_55255.2.2.1 l)) h_step_37174 aux_sym_8602
    exact Or.inl ⟨H, h_step_8519, aux_sym_6714 hb2 h_step_14151, h_step_21811 F y hy hyh⟩
  obtain ⟨z, h_step_50332, hzx⟩ := h_step_47119 F y hy hyh
  have aux_sym_1515 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_step_42216 F z (aux_sym_8921.trans hg₁) (fun a ha => h_step_50332 a (Finset.mem_union_right _ ha)) with hE | h_step_49295
  · refine Or.inl (aux_lem_7501 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_step_15536, h_step_43379, h_step_5611, aux_sym_7233, h_step_19602, h_step_27821⟩ := h_step_18849 F z (fun a ha => h_step_50332 a (Finset.mem_union_left _ ha))
  rw [aux_sym_1515] at h_step_27821 h_step_5611
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := h_step_5812 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ aux_sym_7233 h_step_19602 hR hfz hy0 h_step_15536 h_step_43379
    ((h_step_22293 P F y).2.2 h_step_5611) h_step_27821
  have hmem : ∀ i, f i ∈ z.A := fun i => h_step_50332 _ (Finset.mem_union_left _ (h_step_43650 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine aux_le_lem_6255 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := aeval_eq_lem_158 z P.x hxA (p i)
    have hj := aeval_eq_lem_158 z P.x hxA (p j)
    rw [aux_sym_1515] at hi hj
    rw [← hi.2, ← hj.2, ← aux_lem_585 z hi.1 (hmem j), ← aux_lem_585 z hj.1 (hmem i), hK]
  have h_step_15036 : ∑ l : Fin m, aux_sym_5267 (fun a => z.val (P.aux_sym_10671 (u a))) (fun a i => z.val (u a i)) (aux_sym_7233 l)
      (h_step_19602 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| + (G (G g) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => h_step_49295 (aux_sym_7233 l) (h_step_19602 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_1515] at this
    exact_mod_cast this
  rw [(h_step_22293 P F y).1]
  exact AuxNs6863.aux_le_lem_8524 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR (by positivity)
        hpf hS h_step_15036
    (by exact_mod_cast h_step_34045 m (by have := hCB.1; omega))
    (by exact_mod_cast h_step_52102 m R (by have := hCB.1; omega) (by omega))

end aux_sym_5167.V.AuxNs1934.aux_sym_340
