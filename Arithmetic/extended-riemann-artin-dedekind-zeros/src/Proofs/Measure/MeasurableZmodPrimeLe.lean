module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs1474

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem finset_sum_le_of_zmod_lem_2 (S : aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, aux_sym_9833.AuxNs5949 n (b β)) (hc : ∀ β, aux_sym_9833.AuxNs5949 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K aux_sym_7733 : 𝔅 → aux_decl_584 r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_step_7753 : ∀ β i j μ, aux_sym_7733 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b β j μ) (s : ℤ) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun β => zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, aux_sym_2804 (zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, auxDef_3059 n ((3 * a) • aux_sym_7733 β) := by
    intro β i
    have h_step_36023 : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have aux_sym_9449 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have aux_sym_799 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : aux_sym_7793 r i ≤ (r : ℝ) / 2 := by
        unfold aux_sym_10207.AuxNs829.aux_sym_7793
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have aux_sym_7610 := (hc β).1 j
      have aux_sym_4348 := (hb β).1 j
      have aux_sym_8282 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • aux_sym_7733 β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * aux_sym_7793 r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, h_step_7753]
      show Measurable fun μ => ((3 * a) • aux_sym_7733 β) i j μ
      rw [this]
      exact measurable_const.mul (aux_sym_7610.add (aux_sym_8282.mul aux_sym_4348))
    · obtain ⟨aux_sym_7990, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (aux_sym_7990 + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, h_step_7753]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact h_step_36023 j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, h_step_7753]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, h_step_7753, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have h_step_5989 : ∀ β, AuxNs2909 fun ω => Z ω β := fun β =>
    aux_sym_5944.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => zmodDef_34 S n ((3 * a) • aux_sym_7733 β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, aux_sym_34 (fun ω => Z ω β) (t β) := fun β => aux_lem_4526 S (hT β) (h_step_5989 β) (some s)
  have h_step_13446 : ∀ β, AuxNs3846 (t β) := fun β => aux_lem_11483 S (hT β) (h_step_5989 β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      aux_sym_2804 ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => aux_sym_2804 (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → aux_sym_34 (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _
    | cons β l ih =>
      intro hnd
      obtain ⟨h_step_3434, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, h_step_38259⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        AuxNs2909.aux_lem_20109 (E := fun β ω => Z ω β) aux_sym_5944 (i := Subtype.val) fun γ => γ.2
      have hy := h_step_38259 β h_step_3434
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (aux_sym_4366.eq_of_nnreal_lem_205 hind (h_step_13446 β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [aux_sym_2604, aux_sym_2604] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have aux_sym_8036 : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine AuxNs4126.aux_sym_459 ((hfix β).mono fun ω ω' h => ?_) (h_step_38259 a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, aux_sym_8036⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end aux_sym_10207.AuxNs214.AuxNs1474
