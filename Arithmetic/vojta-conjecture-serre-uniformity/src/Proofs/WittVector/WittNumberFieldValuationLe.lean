import Proofs.WittVector.WittNumberFieldPoly3
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero5
import Proofs.NumberField.NumberFieldPolyAlgHomLe5
import Proofs.NumberField.NumberFieldMvpolyPoly99
import Proofs.General.AuxLemmas1230
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe22
import Proofs.WittVector.WittNumberFieldMvpolyLe9

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial aux_sym_4249 IsDedekindDomain
open D (aux_sym_7609)
open aux_sym_349 (aux_sym_2211)
open aux_sym_10058 (aux_sym_7889 aux_sym_4393 auxDef_7476 aux_le_lem_6563 aux_le_lem_10065 mem_of_witt_mvpoly_lem_7 aux_le_lem_9731)

theorem aux_le_lem_7537 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ aux_sym_1615 a N := by
  unfold aux_sym_1615
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem le_of_number_field_finrank_lem_2 {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    aux_sym_4157.ht t ≤ aux_sym_4157.ht (t + j) + aux_sym_7889 F := by
  have h₁ := AuxNs2851.aux_le_lem_992 (t + j) (-(j : F))
  have h₂ : aux_sym_4157.ht (-(j : F)) = aux_sym_4157.ht (j : F) := by unfold aux_sym_4157.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold aux_sym_7889
  linarith [AuxNs2851.aux_sym_2843 (F := F) j, aux_le_lem_9731 F]

theorem of_witt_number_field_lem_2 (hE : wittPrimeDef_9) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → auxDef_7476 F (Fin 5) (Fin 2) 2 1 (aux_sym_1615 a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {aux_sym_5294 : (𝓞 F)[X][X]} {x y w u1 aux_sym_8753 m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (h_step_25591 : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (h_step_22564 : T ≤ h)
    (h_step_27164 : (aux_sym_2217 a N : ℝ) + 1 ≤ B ^ 2) (h_step_23733 : B ≤ (aux_sym_1615 a N : ℝ)) (h_step_29442 : 20 * μ ≤ B) (h_step_21050 : (a : ℝ) ≤ μ)
    (aux_sym_10903 : aux_sym_2211 x ≤ h + Λ) (aux_sym_4960 : aux_sym_2211 y ≤ a * (h + 3 * Λ))
    (aux_sym_2220 : 2 * N * aux_sym_2211 w ≤ h + Λ) (aux_sym_4998 : aux_sym_2211 u1 ≤ h + Λ) (aux_sym_10450 : aux_sym_2211 aux_sym_8753 ≤ h + Λ)
    (h_step_2711 : h - 1 ≤ aux_sym_4393 x)
    (hρ : ∀ q, (aux_sym_7793 a N aux_sym_5294 m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, aux_sym_2211 ((aux_sym_7793 a N aux_sym_5294 m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, aux_sym_8753] (aux_sym_7793 a N aux_sym_5294 m0 q) = 0)
    (hx0 : x ≠ 0) (aux_sym_7333 : M ≠ 0) (sM : aux_sym_2211 M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p)), IsUnit (σ M) → N < p →
      aux_sym_8606 a N l p (aux_sym_5294.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, aux_sym_8753] i)) : False := by
  obtain ⟨k₁, -, -, -, -, h_step_1136, h_step_26263, -⟩ := aux_le_lem_2104 ha hN le_rfl
  have k₄ := aux_le_lem_7537 ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_step_45120 : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have h_step_27654 : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have aux_sym_5952 : 0 < 10 * μ * h := by positivity
  have h_step_20671 : h ≤ 10 * μ * h := by linarith
  have h_step_33369 := aux_le_lem_8105 h_step_25591 n₃ (Nat.cast_nonneg (aux_sym_2217 a N)) h_step_27164 le_rfl hμ1 (h_step_29442.trans h_step_23733)
    ((one_mul _).trans_le h_step_2711)
  rw [one_mul] at h_step_33369
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have h_step_31128 : 0 ≤ τ := by positivity
  have h_step_47702 : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ aux_sym_5952.ne'
  have h_step_23836 : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← h_step_47702]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, h_step_47702, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc h_step_31128).trans h_step_23836⟩
  have hMk : aux_sym_2211 M ≤ (aux_sym_1615 a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (aux_sym_1615 a N : ℝ) * (10 * μ * h) :=
      mul_le_mul h_step_23733 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, h_step_41104, hkp, h_step_17180⟩ := hC (10 * μ * h) (h_step_22564.trans h_step_20671) ![x, y, w, u1, aux_sym_8753] (aux_sym_7793 a N aux_sym_5294 m0) (fun _ => 0)
    (fun _ => aux_sym_2217 a N + 1) (fun i => τ * wt a N i) (fun _ => aux_sym_2217 a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (aux_sym_2211 x) hμ1 (by linarith)
      · exact hsize a (aux_sym_2211 y) h_step_21050 aux_sym_4960
      · refine hsize (1 / (2 * N)) (aux_sym_2211 w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (aux_sym_2211 u1) hμ1 (by linarith)
      · exact hsize 1 (aux_sym_2211 aux_sym_8753) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (h_step_1136.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans h_step_20671)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact h_step_33369⟩) aux_sym_7333 ((aux_le_lem_10065 M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, aux_sym_8036⟩ := hE a N l p hkp _ _ _ (hp p σ h_step_41104 (lt_of_le_of_lt (h_step_26263.trans k₄) hkp))
  simp only [aux_lem_3266 a N _ _ σ aux_sym_5294 m0] at h₃
  exact aux_sym_8036 (h_step_17180 P (mem_of_witt_mvpoly_lem_7 h₁ (mul_comm τ (aux_sym_2217 a N : ℝ) ▸ D.aux_mem_lem_2226 h_step_31128 h₂) h₃))

theorem aux_lem_1522 (hM : AuxNs400) (hE : wittPrimeDef_9) : AuxNs166 := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst aux_sym_6589
  obtain ⟨Y, hY⟩ : ∃ Y, Y = auxDef_168 G + Real.log (l + 1) + aux_sym_7889 F + numberFieldFinrankIdealDef_3 S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, aux_sym_6184, h_step_6099, h_step_14542, hBN, h_step_27164, -, h_step_29442⟩ := aux_le_lem_450 ha hN le_rfl
  have h_step_23733 : aux_sym_363 a N 1 ≤ (aux_sym_1615 a N : ℝ) := by unfold aux_sym_363; exact_mod_cast aux_le_lem_7537 ha hN
  simp only [Nat.cast_one, mul_one] at aux_sym_6184 h_step_14542
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_step_21050 : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ auxDef_168 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := aux_le_lem_6563 (F := F)
  have y₄ : 0 ≤ numberFieldFinrankIdealDef_3 S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨aux_sym_5294, j, s', h_step_45126, h_step_44711, h_step_44140, aux_sym_7917, aux_sym_2202, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, aux_sym_8753, m0, hx, hx0, hw0, hm0, h_step_20222, aux_sym_10903, aux_sym_2220, aux_sym_4998, aux_sym_10450, aux_sym_10448, h_step_2711⟩ :=
    aux_lem_22464 (2 * N) F S (t + j) Y (by omega) hφ
      (fun v h_step_36671 => (Valuation.map_add _ _ _).trans (max_le (aux_sym_6589 v h_step_36671) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := le_of_number_field_finrank_lem_2 t hj
  have aux_sym_5102 := fun Λ h₁ h₂ => le_of_eval_lem aux_lem_6565 aux_lem_21433 ha hN h_step_45126 (Λ := Λ) h₁ h₂ h_step_44711.ne (t := t + j)
  have h_step_26621 := fun Λ L h₁ => aux_lem_8915 a N F aux_sym_5294 s' (t + j) x w u1 aux_sym_8753 m0 Λ L ha hN h_step_45126 h₁ aux_sym_2202 hx h_step_20222
  have h_step_52168 := fun z Λ L => aux_lem_24510 a N 0 F aux_sym_5294 m0 z Λ L h_step_45126 h_step_44711 h_step_44140
  generalize aux_sym_4157.ht (t + j) = h at aux_sym_10903 aux_sym_2220 aux_sym_4998 aux_sym_10450 h_step_2711 hsub aux_sym_5102
  generalize ((max a 1 : ℕ) : ℝ) = μ at h_step_29442 h_step_21050
  generalize aux_sym_363 a N 1 = B at hlt hB0 aux_sym_6184 h_step_6099 h_step_14542 hBN h_step_27164 h_step_23733 h_step_29442 aux_sym_7917 h_step_52168 h_step_26621 aux_sym_5102
  have hB : 100 ≤ B := by linarith
  have h_step_40752 : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, h_step_18959, h_step_16489⟩ := aux_le_lem_9354 hB h_step_40752 hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have h_step_22564 : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have aux_sym_6910 : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 aux_sym_6184) (by linarith)).trans n₁
  have hbd' : aux_sym_5701 aux_sym_5294 (B ^ 3 * Y) := fun i j =>
    (aux_sym_7917 i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h_step_26857 : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ h_step_18959 h_step_16489 aux_sym_6910 hbd' h_step_26857
  have h_step_25591 : 1 ≤ Λ := by linarith
  have hdisc : (aux_sym_2804 (up aux_sym_5294) (derivative (up aux_sym_5294))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := aux_sym_5102 Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right h_step_6099 (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at aux_sym_2220
  have h_step_35726 : aux_sym_2211 x ≤ h + Λ := by linarith
  have h_step_14492 : 2 * N * aux_sym_2211 w ≤ h + Λ := by push_cast at aux_sym_6910; linarith
  obtain ⟨y, aux_sym_4960, hρ⟩ := h_step_26621 Λ (h + Λ) hbd' h_step_35726 h_step_14492 (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, aux_sym_7333, sM, hp⟩ := h_step_52168 ![x, y, w, u1, aux_sym_8753] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) h_step_35726 h_step_14492 hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact of_witt_number_field_lem_2 hE hC ha hN hB h_step_25591 n₃ n₄ h_step_22564 h_step_27164 h_step_23733 h_step_29442 h_step_21050 h_step_35726 (by linarith) h_step_14492
    (by linarith) (by linarith) h_step_2711
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 aux_sym_7333 (by linarith) hp

end aux_sym_5167.AuxNs4750.AuxNs3829
