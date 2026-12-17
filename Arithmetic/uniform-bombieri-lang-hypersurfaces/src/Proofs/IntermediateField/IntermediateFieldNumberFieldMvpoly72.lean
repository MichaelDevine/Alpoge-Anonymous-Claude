import Proofs.General.AuxLemmas864
import Proofs.NumberField.NumberFieldMvpolyLog6

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_4157 MvPolynomial NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_5167.AuxNs890.aux_sym_7242

variable {n r : ℕ}

abbrev aux_sym_6047.aux_sym_163 (X : aux_sym_6047 n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  intermediate_field_fld_3 := top
  n := n
  aux_sym_1508 := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : aux_sym_6047 n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem aux_sym_6047.aux_lem_20244 (hT : x ∘ T = X.τ) {s : ℕ} (h : X.AuxStruct302 s x) :
    auxDef_4018 s (X.aux_sym_163 x h₀ hx top) T ∧ aux_sym_8946.auxDef_5423 (X.aux_sym_163 x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem aux_sym_6047.aux_eq_lem_4955 (u : Fin n → X.K) : (X.aux_sym_163 x h₀ hx top).aux_sym_10671 u = auxDef_13294 X.D u :=
  (Matrix.det_transpose _).symm
end

theorem aux_le_lem_7517 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.aux_le_lem_2123 s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.aux_sym_266 h₁ h₁
  omega

theorem AuxNs4714.aux_decl_143 (present : AuxNs4714) (X : aux_sym_6047 n) {s : ℕ} (hs : AuxNs4866 s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.AuxStruct302 (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : aux_sym_9762 E)

theorem aux_lem_503 : AuxNs416.aux_sym_9762.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem aux_eq_lem_4688 : AuxNs416.aux_sym_9762.aux_sym_4393 w = w.aux_sym_4393 := by cases w <;> rfl

theorem aux_lem_23262 (N : ℕ+) : AuxNs416.aux_sym_9762.bound w N = w.bound N := by
  rw [AuxNs416.aux_sym_9762.bound, aux_sym_9762.bound, aux_lem_503]

theorem aux_eq_lem_4935 (u : ι → E) : AuxNs416.normDef_23 w u = w.normDef_23 u := by
  rw [AuxNs416.normDef_23, aux_sym_9762.normDef_23, aux_lem_503, aux_eq_lem_4688]

omit [NumberField E] in
theorem aux_lem_611 (z : aux_sym_3292 K E) : (⟨z.A, z.φ⟩ : AuxStruct13 K E).val = z.val := rfl

theorem aux_eq_lem_13793 : AuxNs416.aux_decl_18 = aux_decl_18 := rfl
end

theorem aux_lem_26247 (h : AuxNs416.AuxNs1230) : AuxNs1230 := fun F _ _ => by
  simpa only [aux_lem_503, aux_eq_lem_4688, aux_lem_23262] using h F

end aux_sym_5167.aux_sym_7962.Cone
