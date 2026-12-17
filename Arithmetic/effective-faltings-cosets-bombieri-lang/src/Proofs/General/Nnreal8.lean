import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem aux_lem_22483 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → auxDef_263) (p m : ℝ) (hm : 0 ≤ m) : AuxNs5071 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.aux_sym_9699 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, aux_sym_10020.zero_smul'] at hζ
  have hr := aux_sym_279.eq_of_nnreal_lem_449 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [aux_sym_10020.zero_smul'] at hr
  simp [hζ, hr]

theorem aux_lem_3377 : auxDef_9299 := by
  intro aux_sym_8572 aux_sym_798 A d n K hN σ _ _
  have hL := aux_sym_798 K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, aux_sym_8057, aux_sym_8747, -, -, h_step_32992, aux_sym_10275, -, -, -, -, -, -, h_step_34497, -, -,
    h_step_48785, h_step_7457, -⟩ := aux_sym_8572.rep
  obtain ⟨-, -, -, -, -, -, -, -, h_step_53055, -⟩ := aux_sym_8572.aux_sym_10485
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  have hμ : 0 ≤ K.μ := hN.aux_le_lem_9047
  have aux_sym_11027 : ∀ {Z : σ → auxDef_263} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      AuxNs5071 K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → AuxNs5071 K.S Z a y e' p' m' :=
    fun h he hp hm => aux_sym_8747 K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, aux_sym_5339 := ?_, zero := ?_, ext := ?_, aux_sym_1785 := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, aux_sym_11027 h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      h_step_32992 K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (aux_sym_8057 K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := aux_sym_10275 K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.AuxNs1402 y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have h_step_50089 : K.S.AuxNs1402 y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact aux_sym_11027 (h_step_48785 K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo h_step_50089) (by linarith [hN.aux_le_lem_3550]) le_rfl
      (by push_cast; linarith [hN.aux_sym_5341.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := h_step_7457 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have aux_sym_6804 : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact aux_sym_11027 h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.aux_sym_5339 y h.1.1 hs, ?_⟩
    have h' := h_step_7457 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, aux_lem_22483 K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, h_step_34497 K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show AuxNs5071 K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := h_step_53055 K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (aux_sym_8057 K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end aux_sym_5167.E.AuxStruct286
