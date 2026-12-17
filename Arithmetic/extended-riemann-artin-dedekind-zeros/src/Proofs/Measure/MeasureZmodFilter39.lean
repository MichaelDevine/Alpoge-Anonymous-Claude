module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureDistLogLe7
public import Proofs.Measure.MeasureZmodFilter13
public import Proofs.Measure.MeasureMatrixFilterEq4
public import Proofs.Measure.MeasureFilterNnreal12
public import Proofs.Measure.MeasureLogSqrtLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureZmodNs11

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs77.MeasureFilterNs20

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_27149 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ h_step_47798 : AuxStruct302 w Γ}
    {y aux_sym_3429 : AuxStruct302 w Δ} {δ : ℝ} (h : Le act h_step_47798 aux_sym_3429 δ) (h₁ : aux_sym_7087 ξ h_step_47798 0) (h₂ : aux_sym_7087 y aux_sym_3429 0) : Le act ξ y δ := by
  have h₁' : aux_sym_7087 h_step_47798 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : aux_sym_7087 aux_sym_3429 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := aux_lem_32163 (aux_lem_9056 h h₁') h₂'
  simpa using this

theorem aux_lem_21893 {Δ : Type} [Fintype Δ] :
    aux_sym_7087 (aux_sym_256 : AuxStruct302 w Δ) (nnrealDef_50 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (aux_sym_256 : AuxStruct302 w Δ).Y X = 0 := rfl
  rw [e, eq_of_nnreal_lem_482, one_smul]
  have e' : aux_sym_9505 w.A.toAuxStruct53 (fun o => (fun _ : Δ => ()) (X o)) = 0 := aux_eq_zero_lem_579 ()
  rw [e', dist_self]

theorem of_log_finset_lem {Γ Δ Θ aux_sym_2771 Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → aux_sym_2771)
    (V : Γ → Δ → Ω) (c : aux_sym_2771 → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (h_step_36316 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (h_step_13602 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ h_step_36316).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (nnrealDef_50 (w := w) 1 φ) (nnrealDef_50 1 ψ) (2 * aux_sym_406 τ h) := by
  refine ⟨hact, fun A X h_step_34477 => ?_⟩
  simp only [eq_of_nnreal_lem_482, one_smul]
  exact MeasureDistNs24.dist_le_of_log_finset_lem_3 hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ h_step_36316 t ht h_step_13602 hτ hh A X h_step_34477

theorem bijective_of_finset_lem_3 {κ m k N aux_sym_10933 : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (h_step_31778 : Finset (AuxStruct196 κ k → ℤ))
    (γ : aux_sym_8954 h_step_31778 aux_sym_10933) : Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 x γ := by
  constructor
  · intro x y hxy
    simp only [zmodFinsetDef_29, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (auxDef_4143 k (finsetDef_400 h_step_31778 aux_sym_10933 γ) α : ZMod N)), ?_⟩
    simp only [zmodFinsetDef_29, sub_add_cancel]

end aux_sym_10207.AuxNs77.MeasureZmodNs11

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs77.MeasureFilterNs20

theorem of_log_finset_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {κ m k N aux_sym_10933 : ℕ} [NeZero N] [NeZero aux_sym_10933]
    {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {h_step_31778 : Finset (AuxStruct196 κ k → ℤ)} {B : ℝ} (hT : aux_sym_7357.auxDef_12108 sc) (aux_sym_9143 : k < m)
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) (h_step_23218 : Function.Injective (finsetDef_400 h_step_31778 aux_sym_10933))
    (hB : ∀ x α, |(finsetDef_400 h_step_31778 aux_sym_10933 x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : AuxNs269) :
    Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))
      (AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))) (aux_sym_7357.aux_decl_302 sc 7) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_42554 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_step_20417 : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (h_step_42554.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with h_step_9051
  have h_step_1735 : 0 ≤ B' := le_max_right _ _
  have h_step_1260 : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [h_step_9051, max_eq_right hb, zero_mul]
      exact aux_sym_6804.le
    · rw [h_step_9051, max_eq_left hb]
      exact hBN
  have h_step_1550 : B' ≤ N := le_trans (le_mul_of_one_le_right h_step_1735 aux_sym_2708) h_step_1260
  have h_step_2064 : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left h_step_20417 hb
        _ ≤ N := hBN
  have h_step_45557 : ∀ γ α, |(finsetDef_400 h_step_31778 aux_sym_10933 γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have h_step_13602 : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, MeasureZmodNs13.aux_decl_454 𝓔 N h_step_31778 aux_sym_10933 x γ ∈
      Fintype.piFinset fun _ : AuxStruct196 κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => MeasureZmodNs13.aux_mem_lem_1764 hB h_step_2064 x γ
  have hh : Real.log (Fintype.piFinset fun _ : AuxStruct196 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := MeasureZmodNs13.finset_card_ne_zero_lem_3 (𝓔 := 𝓔) (h_step_31778 := h_step_31778) h_step_45557 h_step_1735 h_step_1550
  have hact : ∀ γ, Function.Bijective fun x => zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933 x γ := fun γ =>
    MeasureZmodNs11.bijective_of_finset_lem_3 𝓔 h_step_31778 γ
  have hsum := MeasureLogNs10.log_finset_le_lem_22 hT aux_sym_6804 h_step_1735 h_step_1260 hκ
  have h_step_12338 : ∀ (v : AuxNs269) (i : ℕ) {aux_sym_2771 : Type} (ψ : aux_sym_8954 h_step_31778 aux_sym_10933 → aux_sym_2771)
      (c : aux_sym_2771 → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, auxDef_10052 v i (auxDef_4143 (m := m) k (finsetDef_400 h_step_31778 aux_sym_10933 γ)) = c (ψ γ)) →
      Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933) (nnrealDef_50 (w := w) 1 fun a => auxDef_10052 v i (finsetDef_400 𝓔 N a)) (nnrealDef_50 1 ψ)
        (2 * aux_sym_406 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i aux_sym_2771 ψ c hc
    refine MeasureZmodNs11.of_log_finset_lem hact (fun a => auxDef_10052 v i (finsetDef_400 𝓔 N a)) ψ (MeasureZmodNs13.aux_decl_454 𝓔 N h_step_31778 aux_sym_10933) c
      (fun u => auxDef_10052 v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht h_step_13602 hτ hh
    beta_reduce
    rw [MeasureZmodNs13.of_finset_lem_282, MeasureMatrixNs60.aux_eq_lem_6722, MeasureMatrixNs60.aux_eq_lem_987, hc]
  cases v with
  | none =>
    refine aux_lem_29511 (MeasureZmodNs11.aux_lem_27149 (aux_lem_18612 hact m
      (δ := fun _ => 2 * aux_sym_406 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (aux_lem_22274 m none _) (aux_lt_lem_445 aux_sym_9143.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := h_step_12338 none i (fun _ => ()) (fun _ => 0)
        (fun γ => MeasureMatrixNs60.aux_eq_zero_lem_722 hik _)
      exact MeasureZmodNs11.aux_lem_27149 h0 (fun X _ => by simp) MeasureZmodNs11.aux_lem_21893
    · rw [if_neg hik]
      refine h_step_12338 none i (fun γ => auxDef_10052 none (i + k - m) (finsetDef_400 h_step_31778 aux_sym_10933 γ))
        (fun e => if hx : ∃ γ, auxDef_10052 none (i + k - m) (finsetDef_400 h_step_31778 aux_sym_10933 γ) = e then
          auxDef_10052 none i (auxDef_4143 (m := m) k (finsetDef_400 h_step_31778 aux_sym_10933 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', auxDef_10052 none (i + k - m) (finsetDef_400 h_step_31778 aux_sym_10933 γ') = auxDef_10052 none (i + k - m) (finsetDef_400 h_step_31778 aux_sym_10933 γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact MeasureMatrixNs60.aux_eq_lem_12083 (by omega) aux_sym_9143.le hx.choose_spec.symm
  | some s =>
    refine aux_lem_29511 (MeasureZmodNs11.aux_lem_27149 (aux_lem_18612 hact m
      (δ := fun _ => 2 * aux_sym_406 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (aux_lem_22274 m (some s) _) (nnreal_lt_lem_18 aux_sym_9143.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine h_step_12338 (some s) i (fun γ => auxDef_10052 (some s) i (finsetDef_400 h_step_31778 aux_sym_10933 γ))
        (fun e => if hx : ∃ γ, auxDef_10052 (some s) i (finsetDef_400 h_step_31778 aux_sym_10933 γ) = e then
          auxDef_10052 (some s) i (auxDef_4143 (m := m) k (finsetDef_400 h_step_31778 aux_sym_10933 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', auxDef_10052 (some s) i (finsetDef_400 h_step_31778 aux_sym_10933 γ') = auxDef_10052 (some s) i (finsetDef_400 h_step_31778 aux_sym_10933 γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact MeasureMatrixNs60.aux_eq_lem_16619 s hik.le aux_sym_9143.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact h_step_12338 (some s) i id (fun γ => auxDef_10052 (some s) i (auxDef_4143 (m := m) k (finsetDef_400 h_step_31778 aux_sym_10933 γ)))
        (fun _ => rfl)

end aux_sym_10207.AuxNs77
