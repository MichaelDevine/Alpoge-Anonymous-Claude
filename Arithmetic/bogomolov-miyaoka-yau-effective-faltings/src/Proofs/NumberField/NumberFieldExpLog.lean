import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 AuxNs1531)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs1976

variable {𝒜 : Type}

def auxDef_1218 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem aux_lem_3396 (u : ℕ) : AuxNs3403 (auxDef_1218 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [auxDef_1218, Pi.add_apply]
    ring
  · funext α
    simp [auxDef_1218]

theorem aux_lem_10609 [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    aux_sym_7624 (auxDef_1218 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨aux_lem_3396 u, fun _ v => ?_⟩
  simp only [aux_sym_198, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, auxDef_1218,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_263} {w : β → ℝ} {I : Finset aux_sym_247}
    (h : AuxNs1531 V w I) : AuxNs6477 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

end AuxNs1976

open AuxNs1976 in
theorem aux_lem_24783 : auxDef_1081 := by
  intro aux_sym_4862 aux_sym_10305 aux_sym_5561 aux_sym_7547 finish A n L hL 𝒜 _ _ z z₁ w a u D c h_step_6258 hu hz hlift
    Z aux_sym_5944
  obtain ⟨-, -, -, -, -, -, -, aux_sym_1449, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    aux_sym_9749, -, -, -, aux_sym_1163⟩ := aux_sym_5167.E.aux_lem_24737
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
  have aux_sym_5406 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_step_6258.card
  have aux_sym_4200 : Real.exp (-L.x) ≤ Real.exp (n * L.S.aux_sym_8911 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.aux_sym_10912.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_step_16837 := hL.aux_sym_10912.2.2.1
  have h_step_7409 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have aux_sym_6804 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.aux_sym_8911 - L.x)).le
  have h_step_41736 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) :=
          mul_le_mul h1 aux_sym_4200 (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_step_16837
  have h_step_53409 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π := by
    refine le_trans ?_ h_step_16837
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have aux_sym_5952 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold aux_sym_1884.h; positivity
  have hε : 0 ≤ L.ε := by unfold aux_sym_1884.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.aux_sym_5341.2.2.1
  obtain ⟨V, I, -, hV⟩ := aux_sym_1449 (∅ : Finset aux_sym_247) z₂
  have hVc : AuxNs6477 V z₂ 0 := aux_sym_5486 hV
  obtain ⟨y, hy, h_step_9918⟩ := hlift V hVc
  have aux_sym_903 := aux_sym_7547 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : aux_sym_387 (fun v α => v (.inl α) + u * v (.inr α)) V = aux_sym_387 (auxDef_1218 u) V := rfl
  rw [happ] at aux_sym_903
  obtain ⟨g, hg⟩ := aux_sym_1163 _ Z z _ 0 aux_sym_903 aux_sym_5944
  have hoff : aux_sym_10349 (auxDef_1178 g (aux_sym_387 (auxDef_1218 u) V)) Z L.π := by
    unfold aux_sym_10349 at hg ⊢
    linarith
  have aux_sym_9871 : L.S.AuxStruct302 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (aux_sym_5561 V z₂ L.x hVc).1 L.S h_step_6258.aux_sym_7269 P hP
    exact ⟨E, aux_sym_9749 _ V E _ _ hE h_step_53409⟩
  have hrep : L.S.AuxNs5071 V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (aux_sym_4862 L.S).mono h_step_9918 le_rfl fun P hP hq => ?_
    exact (aux_sym_10305 L.S P V _ a y _ _ hP hq).aux_sym_3679 y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.aux_sym_10912.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_step_11604⟩ :=
    finish L hL V Z (auxDef_1218 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep aux_sym_9871 (fun α => hVc.1 α) hoff (aux_lem_10609 u w)
    (by have := h_step_6258.card; rw [Fintype.card_sum] at this; omega) h_step_6258.sum
  refine ⟨y', hy', (aux_sym_4862 L.S).mono h_step_11604 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (aux_sym_10305 L.S P Z _ a y' _ _ hP hq).aux_sym_3679 y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
