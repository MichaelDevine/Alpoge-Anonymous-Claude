import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Finset.FinsetSumMem

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9
open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

private theorem aux_lem_358 {V m e aux_sym_1701 aux_sym_4070 ty Y c h_step_51660 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : h_step_51660 ≤ A) (h1 : e * (V - aux_sym_1701) ≤ aux_sym_4070) (h2 : aux_sym_4070 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + h_step_51660 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (aux_sym_1701 + m * (m - 1) / 2 * c) + B + t := by
  have aux_sym_8407 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + h_step_51660 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have aux_sym_6691 : m * (m - 1) / 2 * (Y + c + h_step_51660 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have aux_sym_5404 := mul_le_mul_of_nonneg_left aux_sym_6691 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem aux_sym_8173 : auxDef_2159 := by
  intro pl aux_sym_1403 ch st psum ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩ ⟨c₃, t₃, hc₃⟩
  have t1 : AuxNs5212 fun n : ℕ => Real.log n.factorial := .log_lem_52 (by fun_prop)
  refine ⟨fun p => c₃ p.2 * (p.2.1 * p.2.1 + 1) + ∑ s ∈ Finset.range (p.2.2.1 + 1), c₁ (p.2.1, s) +
      (2 * p.1 - 2) * p.2.2.1,
    fun p => c₂ (p.2.2.1, p.2.2.2.2, (2 * p.2.2.2.2 - 1) * (p.1 - 1)) + p.2.2.2.2 * (p.2.2.2.2 - 1) / 2 *
      ((2 * p.1 - 2) * Real.log p.2.2.1.factorial + (2 * p.1 - 2) * (p.2.2.1 * p.2.2.1)),
    .aux_lem_30031 (.aux_lem_30031 (by fun_prop) (FinsetSumNs8.aux_lem_29 (f := fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.2.1, q.2))
      (by fun_prop) (by fun_prop))) (by fun_prop),
    .aux_lem_30031 (by fun_prop) (.aux_lem_9962 (by fun_prop) (.aux_lem_30031 (.aux_lem_9962 (by fun_prop) (t1.comp (by fun_prop)))
      (by fun_prop))), fun g d N₀ J hg => ?_⟩
  obtain ⟨aux_sym_1633, eA, h_step_35244, h_step_47666⟩ := hc₃ d N₀ J
  choose AuxStruct76 aux_sym_2158 h_step_24630 h_step_43670 using fun s => hc₁ d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s := Finset.sum_nonneg fun s _ => h_step_24630 s
  refine ⟨aux_sym_1633 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s + (2 * g - 2) * N₀, by simp only [eA, aux_sym_2158],
    by positivity, fun m hm => ?_⟩
  obtain ⟨aux_sym_1701, eL, hleft⟩ := hc₂ N₀ m (dim g m) (by omega)
  refine ⟨aux_sym_1701 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), by rw [eL], ?_⟩
  clear eA aux_sym_2158 eL hc₁ hc₂ hc₃
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη aux_sym_4595 hmo h_step_27897
    hR aux_sym_2720 hno
  obtain ⟨h_step_52623, h_step_55425⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ aux_sym_4595
  obtain ⟨P⟩ := pl.aux_sym_5528 F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_step_48060⟩ := h_step_47666 F K n C hd P Y s r g n₀ n₁ b u η _ e R h_step_52623 hmo hgen hg h₀ h₁ hodd
    aux_sym_4595.rat.2 h_step_55425 hR
  obtain ⟨Z, aux_sym_5944⟩ := h_step_27897 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f aux_sym_2720)
  obtain ⟨E', _, _, _, h_step_266, h_step_25909⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_step_266)
  choose ι hι using fun a : F => (hFE.trans h_step_266) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, aux_sym_5826⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT h_step_266 h_step_52623
    (fun j => aux_sym_2720 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := aux_sym_4595.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := aux_sym_4595.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have h_step_30850 : 0 ≤ W := aux_sym_989.trans hW
  have x0 : 0 ≤ W + aux_decl_142 F + 1 := by positivity
  have x1 : 0 ≤ aux_sym_1633 * (d * d + 1) * (W + aux_decl_142 F + 1) := by positivity
  have aux_sym_9368 := mul_nonneg hS x0
  have aux_sym_9616 : 0 ≤ (2 * g - 2) * N₀ * (W + aux_decl_142 F + 1) := by positivity
  have hh : aux_sym_1633 * (finrank ℚ F * (finrank ℚ F * W) + ht b + aux_decl_142 F + 1) ≤ η + (aux_sym_1633 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s + (2 * g - 2) * N₀) * (W + aux_decl_142 F + 1) := by
    have aux_sym_2778 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (aux_decl_142 F + 1) := by positivity
    have h_step_28263 : aux_sym_1633 * (finrank ℚ F * (finrank ℚ F * W) + ht b + aux_decl_142 F + 1) ≤ aux_sym_1633 * ((d * d + 1) * (W + aux_decl_142 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h_step_35244
    nlinarith
  have key := aux_sym_5944 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l h_step_25909
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (h_step_43670 s F hd b r u η hη h_step_52623.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine aux_lem_358 hE (by exact_mod_cast hm) (h_step_51660 := (2 * g - 2) * N₀) hη ?_ hlt key (aux_sym_5826.trans (le_of_eq (by ring)))
    have : 0 ≤ aux_sym_1633 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' aux_sym_7787).mapMatrix ((c ν w).map ι) = (algebraMap F aux_sym_7787).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' aux_sym_7787).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have aux_sym_2778 : AuxStruct76 s ≤ ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s :=
      Finset.single_le_sum (fun s _ => h_step_24630 s) (Finset.mem_range.2 (by omega))
    have y2 : AuxStruct76 s * (ht b + aux_decl_142 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s) * (W + aux_decl_142 F + 1) :=
      mul_le_mul aux_sym_2778 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (aux_sym_1403.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have aux_sym_7858 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := h_step_48060 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.aux_sym_5051 v)
    rw [hyf]
    simpa only [aux_sym_192, Matrix.map_apply, hι] using this

end aux_sym_5167.aux_sym_7037
