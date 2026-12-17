module
public import Proofs.Measure.MeasureGaloisNumberField339

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5611 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P, h_step_32314⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P h_step_32314
  have hle := (sc.aux_sym_7862 P h_step_32314).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem alg_hom_finset_ne_zero_lem : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ γ : finsetDef_376 κ Ps sc.n, finsetDef_61 (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_49283 : sc.T ^ c ≤ g.β := hH.aux_sym_7415.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_step_49283
  have h_step_24761 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have h_step_45884 : 1 < g.β * sc.T := by linarith
  have hx : 1 < auxDef_9944 g sc.T := one_lt_pow₀ h_step_45884 (by norm_num)
  have hP2 : 2 ≤ aux_sym_1974 p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have h_step_44540 : ((aux_sym_1974 p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.aux_sym_5528 p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((aux_sym_1974 p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ aux_sym_1974 p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨h_step_13255, h_step_28309, -⟩ := aux_le_lem_10037 hP2 hx
  have h_step_1785 : (1 : ℝ) ≤ (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) : ℝ) := by linarith
  have h_step_52442 : (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ auxDef_9944 g sc.T := by linarith
    have h5 : ((aux_sym_1974 p : ℕ) : ℝ) * auxDef_9944 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (h_step_44540.trans h_step_24761) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold auxDef_3200; push_cast; ring
      rw [e1]
      have s1 : (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ h_step_1785 (by omega)
      have s2 : (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) h_step_52442 _
      have aux_sym_7098 : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ h_step_45884.le (by nlinarith)
      have aux_sym_9858 : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (aux_le_lem_5611 sc))
      exact s1.trans (s2.trans (aux_sym_7098.trans (aux_sym_9858.trans (hH.side α))))
    exact_mod_cast hR
  exact (aux_le_lem_3153 hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem eq_of_finset_lem_28 (w : AuxNs1686 L) (g : aux_sym_6503) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (aux_sym_360 L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : finsetDef_376 κ Ps n, NeZero (finsetDef_61 (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α)
    (h_step_5023 : AuxNs2909 (fun o α => (X α o, V α o))) :
    ∃ (aux_sym_2771 : Type) (_ : Fintype aux_sym_2771) (_ : DecidableEq aux_sym_2771) (Z : aux_sym_1797 → aux_sym_2771)
      (aux_sym_1614 : ∀ γ : finsetDef_376 κ Ps n, aux_sym_1797 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q γ)),
      AuxNs2909 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, aux_sym_1614 (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : aux_sym_2771 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q (Sum.inr x)), ∀ o, aux_sym_1614 (Sum.inr x) o = f (Z o)) ∧
      AuxNs2909 (fun o => ((fun γ => aux_sym_1614 γ o), (fun α => V α o))) := by
  haveI aux_sym_8036 : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, aux_sym_5944, hind⟩ :=
    aux_lem_9289 (∀ x : Ps × κ × Fin (2 * n + 1), aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q (Sum.inr x))) h_step_5023.1
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o α => (X α o, V α o)) Z) := aux_sym_3104.mpr ⟨h_step_5023, aux_sym_5944, hind.symm⟩
  let aux_sym_1614 : ∀ γ : finsetDef_376 κ Ps n, aux_sym_1797 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => aux_sym_1797 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, aux_sym_8728 w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : finsetDef_376 κ Ps n, aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, aux_sym_1614, h_step_16059, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := aux_sym_1069.aux_lem_17925 h_step_16059 e
  have h_step_55675 : (fun o => ((fun γ => aux_sym_1614 γ o), (fun α => V α o))) =
      fun o => e (aux_sym_352 (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [h_step_55675]
  convert hu using 1

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
