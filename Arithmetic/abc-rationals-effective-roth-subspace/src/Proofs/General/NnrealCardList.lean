import Proofs.ZMod.ZmodPrimeLog5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 E
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_eq_lem_15621)

section aux_sym_8238
variable {ι V : Type} {e : ℝ}

def auxDef_13378 (e : ℝ) (r : AuxNs441 ι V) : AuxNs441 ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (aux_sym_3626 e)⟩ }

theorem aux_eq_lem_9525 (o : V) (r : AuxNs441 ι V) : (auxDef_13378 e r).K o = (r.K o).map (aux_sym_3626 e) := by
  unfold AuxNs441.K aux_sym_7815.map
  rw [aux_sym_7815.eq_of_list_lem_60, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ aux_sym_7815.atom (AuxNs4792.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ aux_sym_7815.atom (AuxNs4792.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem aux_le_lem_252 {θ k : ℝ} (he : 0 ≤ e) (aux_sym_7719 : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem aux_lem_17940 {k : ℕ} {A : Set V} (he : 0 ≤ e) (aux_sym_7719 : e ≤ 1 / 4) (hk : 1 ≤ k) {x : aux_sym_7815 (AuxNs4792 ι V)}
    (h : x.AuxNs366 fun a => a.AuxNs149 k ∧ a.AuxStruct101 A) (h' : x.AuxNs366 (auxDef_10325 (2 * e))) :
    (x.map (aux_sym_3626 e)).AuxNs366 fun a => a.AuxNs149 k ∧ a.AuxStruct101 A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, aux_le_lem_252 he aux_sym_7719 h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have aux_sym_5336 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end aux_sym_8238

@[reducible] def auxDef_6030 (e : ℝ) (T : AuxNs4834) : AuxNs4834 := { T with rules := T.rules.map (auxDef_13378 e) }

variable {T : AuxNs4834} {aux_sym_5190 : T.V → ℝ} {e : ℝ}

theorem aux_lem_33377 (wf : T.AuxNs406) (he : 0 ≤ e) (aux_sym_7719 : e ≤ 1 / 4) (sp : auxDef_7664 T aux_sym_5190 e) : (auxDef_6030 e T).AuxNs406 := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg aux_decl_877 (aux_eq_lem_9525 T.o r)).trans (aux_eq_lem_15621 _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, aux_le_lem_252 he aux_sym_7719 s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [aux_eq_lem_9525]
      exact aux_lem_17940 he aux_sym_7719 wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem aux_lem_14030 {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : LogStruct3 T Q J q y a) :
    LogStruct3 (auxDef_6030 e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.aux_sym_734 r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.aux_sym_734 r hr).1 f hf

theorem aux_lem_4107 {len : aux_sym_7815 (AuxNs4792 T.ι T.V) → aux_sym_7815 (AuxNs4792 T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (aux_sym_7719 : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (aux_sym_7815.map (aux_sym_3626 e) x) (aux_sym_7815.map (aux_sym_3626 e) x'))
    (h : sumDef_221 (auxDef_6030 e T) (fun v => (1 - e) * aux_sym_5190 v - e) len dp 0 η) :
    sumDef_221 T aux_sym_5190 (fun x x' => F * len (x.map (aux_sym_3626 e)) (x'.map (aux_sym_3626 e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [aux_eq_lem_9525] at h₀
  have h₁ : ((auxDef_13378 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((auxDef_13378 e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((aux_decl_205 aux_sym_5190 r).map (aux_sym_3626 e)) f.P +
      len ((aux_decl_205 aux_sym_5190 r).map (aux_sym_3626 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((aux_decl_205 aux_sym_5190 r).map (aux_sym_3626 e)) (f.P.map (aux_sym_3626 e)) +
        F * len ((aux_decl_205 aux_sym_5190 r).map (aux_sym_3626 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (aux_decl_205 aux_sym_5190 r) (r.K T.o)
  change F * ((((auxDef_13378 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((aux_decl_205 aux_sym_5190 r).map (aux_sym_3626 e)) ((r.K T.o).map (aux_sym_3626 e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem aux_lem_25762 : auxDef_12365 := by
  intro hD L hL T aux_sym_5190 c E wf hτ hc hE sp J aux_sym_5952 M hM h_step_19980
  obtain ⟨s, aux_sym_10768, h_step_6009, aux_sym_1581, sF, aux_sym_8186⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have aux_sym_4995 : 4 ≤ logDef_136 c T.n E := by
    have pos : 0 < logDef_136 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold auxDef_10039 at aux_sym_5952 ⊢
  generalize logDef_136 c T.n E = F at *
  have aux_sym_6929 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have aux_sym_7719 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) aux_sym_6929
  generalize (1 : ℝ) / E = e at *
  have aux_sym_5270 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_step_38146 : (4 : ℝ) ≤ F := by exact_mod_cast aux_sym_4995
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h_step_28570 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have AuxStruct153 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have aux_sym_9461 : 0 ≤ J := (Nat.cast_nonneg _).trans aux_sym_5952
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ := hL (auxDef_6030 e T) (fun v => (1 - e) * aux_sym_5190 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨aux_lem_33377 wf he aux_sym_7719 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), aux_sym_10768.trans AuxStruct153, h_step_6009, aux_sym_1581,
      sF.trans (mul_le_mul_of_nonneg_right AuxStruct153 s.aux_sym_2120.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact aux_le_lem_252 he aux_sym_7719 (sp r hr).1 (sp r hr).2.1)
    aux_sym_5952 M hM (h_step_19980.trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_9461))
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_step_41104, ex, un, h_step_28114, h_step_43158, rules⟩ := hy y a (aux_lem_14030 hV)
  have σ1 : 1 ≤ σ := by linarith
  have aux_sym_3759 := s.aux_sym_2120
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_step_28114) aux_sym_3759.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) aux_sym_1581
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_step_41104, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_step_28114).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_step_43158)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_step_43158
  · have law := aux_sym_8186 p W ζ σ X y' T.k wf.card.2.2 ex un h_step_28114 h_step_43158
    refine ⟨_, law, aux_lem_4107 he aux_sym_7719 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_5270, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end aux_sym_5167.AuxNs6095
