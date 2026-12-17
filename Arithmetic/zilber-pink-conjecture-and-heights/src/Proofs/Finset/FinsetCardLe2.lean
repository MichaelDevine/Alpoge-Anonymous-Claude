import Proofs.General.AuxLemmas597

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

private theorem aux_le_lem_3381 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_step_8187 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have h_step_40367 : 0 < Q ^ 100 := by positivity
  have h_step_17920 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ h_step_40367
  have h_step_31429 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_step_53575 : Q ≤ Q ^ 100 := le_self_pow h_step_8187 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_step_8187 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_step_16523 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem aux_le_lem_4756 {J u v x z : ℝ} (hu : 0 < u) (aux_sym_6589 : v ≤ u ^ 4) (aux_sym_5952 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have h_step_14865 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ h_step_14865).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ h_step_14865, mul_comm J]
    exact mul_le_mul_of_nonneg_right aux_sym_6589 aux_sym_5952
  exact ⟨hx, by linarith, h1⟩

private theorem aux_le_lem_9200 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (h_step_24323 : 8 * x * u ^ 4 ≤ z) (h_step_52143 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have h_step_18726 : 0 ≤ z := le_trans (by positivity) h_step_24323
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg h_step_18726 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem aux_lem_14347 : auxDef_6492 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, h_step_16473, hV, hUt⟩ := hP.fld_374
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨aux_sym_5952, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_step_7095, h_step_11437⟩ := aux_le_lem_3381 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, h_step_16932⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have h_step_22935 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_step_7537 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_step_13830 : (n : ℝ) ≤ U := by exact_mod_cast h_step_16473.trans h_step_7095
  have h_step_36076 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_step_11437
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have aux_sym_799 : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have aux_sym_9572 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ aux_sym_799
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := h_step_22935.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.AuxNs6720.auxDef_154 n * 530 := by
    unfold E.AuxNs6720.auxDef_154
    omega
  have aux_sym_10873 : t ^ 4 ≤ J := (pow_le_pow_right₀ aux_sym_799 hK).trans hKW
  have h_step_4066 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_step_36891 : t ≤ t ^ 2 := le_self_pow₀ aux_sym_799 (by norm_num)
  have aux_sym_10182 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (h_step_4066.trans h_step_36891) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := aux_sym_10873
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) aux_sym_10182
  have h_step_16585 : J ≤ V * J := le_mul_of_one_le_left h_step_35628 (by linarith)
  have h_step_4175 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_step_13809 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_step_42022 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [finsetIUnionDef_4, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact aux_le_lem_4756 hu0 hV4 h_step_35628 le_rfl (by linarith)
    · exact aux_le_lem_4756 hu0 hV4 h_step_35628 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ aux_sym_9572 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := aux_le_lem_9200 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact aux_le_lem_4756 hu0 hV4 h_step_35628 h1 h2
  · have hcard : (finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold finsetIUnionDef_4
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => aux_sym_1884.aux_sym_10276 (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ aux_sym_9572 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul h_step_11437 hp₂
      omega
    have h_step_24792 : ((finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have aux_sym_8200 : 100 * (n : ℝ) * (finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_step_24792 (Nat.cast_nonneg _) (by positivity)
    have aux_sym_10106 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_step_14821 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have aux_sym_393 : t ≤ t ^ 3 := le_self_pow₀ aux_sym_799 (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
