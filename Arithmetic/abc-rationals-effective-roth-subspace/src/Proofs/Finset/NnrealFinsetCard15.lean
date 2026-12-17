import Proofs.Metric.ZmodDistLogDefs2
import Proofs.Prime.PrimeLogFinset3
import Proofs.Metric.DistExpLog5
import Proofs.Topology.PrimeFilterNnreal2
import Proofs.General.AuxLemmas1336
import Proofs.Metric.ZmodDistNnreal6

noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def finsetCardDef_91 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.logDef_146 ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.logDef_146 ^ 3 →
  ∃ S : AuxNs2854 d n, CardStruct S W.fld_506 W.scale W.logDef_146 ∧ S.sizes = 𝔖 ∧
    S.aux_sym_9884 = W.aux_sym_9884 ∧ S.aux_sym_5969 = W.aux_sym_5969 ∧ S.fld_1627 = W.fld_1627

def auxDef_6687 : Prop := logFinsetCardDef_5 → distFinsetCardDef → nnrealSumDef_12 →
  zmodDistNnrealDef_7 → auxDef_9443 → finsetCardDef_91

private theorem aux_le_lem_3620 {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h_step_33655 : 0 ≤ Y)
    (hY : Y ≤ J) (aux_sym_5952 : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have h_step_54353 : 0 ≤ X := le_trans (by positivity) hX
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) aux_sym_5952
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h_step_33655 (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h_step_54353 hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 h_step_35628

private theorem aux_le_lem_7443 {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have aux_sym_9449 : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have aux_sym_10106 : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem aux_lem_23886 : auxDef_6687 := by
  intro h_step_38639 h_step_13349 h_step_53000 h_step_4500 h_step_52120 A d n W 𝔖 h𝔖 hcard
  have hL : LogStruct7 n W.fld_506 W.fld_339 W.aux_sym_9884 W.scale W.logDef_146 :=
    W.aux_sym_9646
  have ht : (20 : ℝ) ≤ W.logDef_146 := by linarith [hL.fld_2889.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have aux_sym_799 : 1 ≤ W.logDef_146 := by linarith
  have htJ : ∀ i ≤ 500, W.logDef_146 ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ aux_sym_799 (by have := hL.fld_1177; omega)).trans hL.fld_2533
  have aux_sym_5952 : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have h_step_35628 : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => h_step_13349 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set aux_sym_8494 := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have h_step_25578 : (aux_sym_8494.card : ℝ) ≤ (aux_sym_5528 W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.logDef_146⁻¹ ^ 3 * aux_sym_5528 W.scale + 2 * W.scale ^ 4
    have h1 : (aux_sym_8494.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (aux_sym_8494.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.logDef_146⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h_step_24254 : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ aux_sym_5528 W.scale := Nat.cast_nonneg _
    calc (aux_sym_8494.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.logDef_146⁻¹ ^ 3) * aux_sym_5528 W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * aux_sym_5528 W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (aux_sym_5528 W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos h_step_35628 5]
  obtain ⟨h_step_6503, h_step_3053⟩ := h_step_38639 W.scale aux_sym_5952 aux_sym_8494 h_step_25578
  have mem : ∀ P ∈ primeFinsetDef_10 W.scale \ aux_sym_8494, P ∈ primeFinsetDef_10 W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := h_step_52120 W
  have aux_sym_6910 : W.logDef_146 ^ W.fld_506 ≤ (aux_sym_7722 W.fld_506 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    aux_sym_9884 := W.aux_sym_9884
    aux_sym_9712 := W.aux_sym_9712
    aux_sym_5528 := primeFinsetDef_10 W.scale \ aux_sym_8494
    fld_1468 := ⌈W.scale ^ 10⌉₊
    fld_2324 := 11 * W.logDef_146
    log_fld_30 := fun P hP => ⟨(h_step_3053 P (mem P hP)).2.2.1, (h_step_3053 P (mem P hP)).2.2.2⟩
    lam := aux_sym_7722 W.fld_506 W.scale
    κ := aux_sym_10288 W.scale W.logFinsetDef_4
    κ₁ := aux_sym_4666 W.scale W.logFinsetDef_4
    κ' := AuxNs4096.finsetSumDef_40 (aux_sym_36 W.scale) W.logFinsetDef_4
    fld_2906 := le_trans (by positivity) hK.1
    aux_sym_2535 := W.aux_sym_2535
    aux_sym_5969 := W.aux_sym_5969
    fld_1627 := W.fld_1627
    fld_76 := fun P hP => (h_step_4500 W P (mem P hP)).1
    fld_2802 := fun P hP => (h_step_4500 W P (mem P hP)).2.2.2
    isExact := fun P hP => (h_step_4500 W P (mem P hP)).2.1
    fld_2160 := fun P hP => (h_step_4500 W P (mem P hP)).2.2.1
    aux_sym_3088 := W.aux_sym_3088
    aux_sym_3671 := fun P hP => (h_step_53000 W).1 P (mem P hP)
    sizes := 𝔖
    fld_812 := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    aux_sym_9537 := W.aux_sym_9537
    aux_sym_4213 := W.aux_sym_4213
    aux_sym_2456 := W.aux_sym_2456
    aux_sym_3221 := W.aux_sym_3221
    fld_2872 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun h_step_55255 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_step_55255⟩⟩
    aux_sym_1745 := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    aux_sym_8016 := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    fld_1139 := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    fld_2681 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card_fld_5 := h_step_6503
      fld_348 := fun P hP => ⟨(h_step_3053 P (mem P hP)).1, (h_step_3053 P (mem P hP)).2.1⟩
      fld_1468 := Nat.le_ceil _
      fld_2324 := rfl
      aux_sym_9884 := hL.fld_2889.2.2
      lam := NNReal.coe_natCast _
      aux_sym_406 := by dsimp only; exact_mod_cast hK
      aux_sym_2535 := ?_
      aux_sym_3088 := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (h_step_53000 W).2 k s hk hs0 hs
      aux_sym_9537 := Nat.floor_le (by positivity)
      aux_sym_4213 := rfl
      aux_sym_2456 := ?_
      aux_sym_3221 := ?_
      fld_2872 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      aux_sym_1745 := rfl
      aux_sym_8016 := rfl
      η := rfl }
  · simp only [AuxNs3457.aux_sym_2535, aux_sym_36, NNReal.coe_natCast, AuxNs3457.logDef_146]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [AuxNs3457.aux_sym_2456, NNReal.coe_natCast]
    have h0 := W.aux_sym_9712.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.logDef_146 ^ 19 ≤ W.logDef_146 ^ W.fld_506 := by
      calc 4 * W.logDef_146 ^ 19 ≤ W.logDef_146 * W.logDef_146 ^ 19 := by gcongr; linarith
        _ = W.logDef_146 ^ 20 := by ring
        _ ≤ W.logDef_146 ^ W.fld_506 := pow_le_pow_right₀ aux_sym_799 hL.fld_1177
    have h_step_21241 : 8 * W.logDef_146 ^ 31 ≤ W.scale := by
      calc 8 * W.logDef_146 ^ 31 ≤ W.logDef_146 * W.logDef_146 ^ 31 := by gcongr; linarith
        _ = W.logDef_146 ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert aux_le_lem_3620 aux_sym_799 hX (by positivity) hL.fld_2932 h_step_21241 hL.fld_2889.2.2 aux_sym_6910
      using 2
    ring
  · simp only [AuxNs3457.aux_sym_3221, NNReal.coe_natCast]
    have hb := hL.fld_1177
    refine aux_le_lem_7443 ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem aux_lem_18109 : finsetCardDef_91 :=
  aux_lem_23886 (aux_lem_1181 aux_lem_2957)
    (aux_lem_19303 aux_lem_5906) (aux_lem_28692 aux_lem_27929)
    aux_lem_25413 aux_lem_14258

end aux_sym_4781
