module
public import Proofs.General.LogLe13
public import Proofs.NumberField.NumberFieldPlaceFinrankLe7
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.aux_sym_7242
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs6103

private theorem finrank_log_le_of_number_field_lem_22 {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : AuxNs3351 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
      (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  have aux_sym_6647 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [aux_sym_6647, logHeight_zero, zero_div]
  have := (aux_lem_6597 P F y).2.1
  have := logHeight_nonneg y
  have := log_le_lem_384 F
  positivity

theorem finrank_log_le_of_number_field_lem_3 {G G' : ℕ → ℕ}
    (hL : Lift G G') (h_step_4500 : AuxNs32.AuxNs263 G) (h_step_39162 : Field.aevalDef_24 G) (h_step_39220 : numberFieldPlaceFinsetDef_10 G)
    (h_step_21768 : AuxNs1934.aux_sym_340.numberFieldFinrankLogDef_39 G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : aux_sym_8946.auxDef_5423 P T)
    (hB : auxDef_12992 g P T m k f)
    (hF : AuxNs3507 g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : AuxNs3351 P.x y) :
    aux_sym_6190 (G' (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  classical
  have hG := hL.1
  set d := finrank ℚ F
  obtain ⟨hb1, hb2, h_step_52102, h_step_34045⟩ := aux_le_lem_5117 hL g d
  by_cases hf : f = 0
  · exact Or.inr (finrank_log_le_of_number_field_lem_22 hf hq F y hy)
  have h_step_55255 := hB.1
  have aux_sym_6613 : m ≤ g := by have := hB.2.1; omega
  obtain ⟨n, R, u, h_step_4515, hnR, h_step_36198, h_step_43650, hR, hu, aux_sym_5952, h_step_18849⟩ := h_step_39220 g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (aux_le_lem_2123 hG g)
  have hg₂ : g ≤ G g + d := hg₁.trans (Nat.le_add_right _ _)
  obtain ⟨h_step_4231, h_step_49999, h_step_42216⟩ := h_step_21768 (G g + d) P T (Fin n) u (aux_sym_9639 hg₂ h_step_55255) hD
    (by rw [Fintype.card_fin]; omega) (fun β i => aux_sym_3880 hg₂ (hu β i)) aux_sym_5952
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have h_step_35702 : G g + d ≤ G (G g + d) := (Nat.le_add_right _ 2).trans (aux_le_lem_2123 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_step_55255.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_step_55255.1; have := aux_le_lem_2123 hG g; omega
  have aux_sym_10797 : E.AuxStruct302 (G g + G (G g + d)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => aux_sym_10705 (by omega) (h_step_55255.2.2.1 l)⟩
  have h_step_34634 : AuxNs1384 (G g + G (G g + d)) E.y (h_step_4515 ∪ h_step_4231) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_step_36198.1 h_step_49999.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact aux_sym_10705 (by omega) (h_step_36198.2 a ha)
    · exact aux_sym_10705 (by omega) (h_step_49999.2 a ha)
  obtain ⟨h, h_step_37174, aux_sym_8602, h_step_47119⟩ := h_step_39162 E _ (Fin (P.M + 1)) P.x (h_step_4515 ∪ h_step_4231) aux_sym_10797 P.intermediate_field_fld_3 h_step_34634
  by_cases hyh : aeval y h = 0
  · have h_step_5022 : g ≤ G (G g + G (G g + d)) :=
      (hg₁.trans (Nat.le_add_right _ _)).trans ((Nat.le_add_right _ 2).trans (aux_le_lem_2123 hG _))
    obtain ⟨H, h_step_8519, h_step_14151, h_step_21811⟩ := h_step_4500.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g + d)))
      (Fin (P.M + 1)) P.x T h rfl (fun l => aux_sym_10705 h_step_5022 (h_step_55255.2.2.1 l)) h_step_37174 aux_sym_8602
    exact Or.inl ⟨H, h_step_8519, aux_sym_6714 hb2 h_step_14151, h_step_21811 F y hy hyh⟩
  obtain ⟨z, h_step_50332, hzx⟩ := h_step_47119 F y hy hyh
  have aux_sym_1515 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_step_42216 F z (Nat.le_add_left _ _) (fun a ha => h_step_50332 a (Finset.mem_union_right _ ha))
    with hE | h_step_49295
  · refine Or.inl (aux_lem_7501 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_step_15536, h_step_43379, h_step_5611, aux_sym_7233, h_step_19602, h_step_27821⟩ :=
    h_step_18849 F z (fun a ha => h_step_50332 a (Finset.mem_union_left _ ha))
  rw [aux_sym_1515] at h_step_27821 h_step_5611
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := aux_lem_24285 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ aux_sym_7233 h_step_19602
    hR hfz hy0 h_step_15536 h_step_43379 ((aux_lem_6597 P F y).2.2 h_step_5611) h_step_27821
  have hmem : ∀ i, f i ∈ z.A := fun i => h_step_50332 _ (Finset.mem_union_left _ (h_step_43650 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine aux_le_lem_6255 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := aeval_eq_lem_158 z P.x hxA (p i)
    have hj := aeval_eq_lem_158 z P.x hxA (p j)
    rw [aux_sym_1515] at hi hj
    rw [← hi.2, ← hj.2, ← aux_lem_585 z hi.1 (hmem j), ← aux_lem_585 z hj.1 (hmem i), hK]
  have h_step_15036 : ∑ l : Fin m, aux_sym_5267 (fun a => z.val (P.aux_sym_10671 (u a)))
      (fun a i => z.val (u a i)) (aux_sym_7233 l) (h_step_19602 l) ≤
        m * ((1 / ((G g + d : ℕ) + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| +
          (G (G g + d) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => h_step_49295 (aux_sym_7233 l) (h_step_19602 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_1515] at this
    exact_mod_cast this
  rw [(aux_lem_6597 P F y).1]
  exact le_of_log_lem_59 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR
    (by positivity) hpf hS h_step_15036 (h_step_34045 m aux_sym_6613) (by exact_mod_cast h_step_52102 m R aux_sym_6613 (by omega))

end aux_sym_5167.AuxNs890.aux_sym_7242
