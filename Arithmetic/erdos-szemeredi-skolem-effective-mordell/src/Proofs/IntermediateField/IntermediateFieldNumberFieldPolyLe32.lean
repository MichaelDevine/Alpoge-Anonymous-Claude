module
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly40
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPoly40

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section Size
variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b g r m : ℕ}
include hG

private theorem aux_sym_6187 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.aux_le_lem_105 (hG.aux_sym_351 hr hm)

private theorem aux_le_lem_349 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : auxDef_8952 r m ≤ G^[i + 3] b :=
  hG.aux_lem_490 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (by norm_num)) (aux_sym_6187 hG hr hm))

private theorem aux_le_lem_4149 (hm : m ≤ G^[i] b) : auxDef_2741 m ≤ G^[i + 4] b :=
  hG.aux_sym_266 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.aux_le_lem_107 (i := i + 1) (x := 2) (by norm_num))

private theorem aux_le_lem_1383 (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.aux_sym_351 (aux_le_lem_5056 hG hg) (hG.up hm (by omega))

private theorem aux_le_lem_1920 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    auxDef_10633 g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.aux_sym_266 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.aux_le_lem_107 (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.aux_sym_351 (aux_le_lem_1383 hG hg hm) (hG.up (aux_sym_6187 hG hr hm) (by omega))
  exact hG.aux_sym_266 (hG.up h₃ (by omega)) hp

private theorem aux_le_lem_3426 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * auxDef_10633 g r m ≤ G^[i + 7] b :=
  hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 4) (by norm_num)) (aux_le_lem_1920 hG hg hr hm)

private theorem aux_le_lem_7231 {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : auxDef_3743 g Γ r m) : auxDef_8769 t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.aux_le_lem_107 (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (aux_le_lem_1310 hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.aux_le_lem_107 (i := i + 5) (by norm_num)
  · show auxDef_8952 r m ≤ G^[i + 7] b
    exact hG.up (aux_le_lem_349 hG hr hm) (by omega)
  · show 4 * auxDef_10633 g r m ≤ G^[i + 7] b
    exact aux_le_lem_3426 hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (aux_le_lem_1383 hG hg hm)
    fin_cases j
    · show auxDef_2741 m ≤ G^[i + 7] b
      exact hG.up (aux_le_lem_4149 hG hm) (by omega)
    · show auxDef_2741 m + (e.1 + 1) * auxDef_8952 r m ≤ G^[i + 7] b
      exact hG.up (hG.aux_sym_266 (hG.up (aux_le_lem_4149 hG hm) (by omega))
        (hG.aux_sym_351 he (hG.up (aux_le_lem_349 hG hr hm) (by omega)))) (by omega)
    · show auxDef_9178 g r m e.1 ≤ G^[i + 7] b
      exact hG.aux_lem_490 (hG.aux_lem_490 (aux_le_lem_3426 hG hg hr hm))

private theorem card_le_lem_355 {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (auxDef_3743 g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.card_le_lem_283 (hG.aux_le_lem_107 (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.card_le_lem_283 (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.card_le_lem_177 (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.card_le_lem_283 (aux_le_lem_1383 hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.card_le_lem_177 (hG.up h₃ (by omega)) (hG.card_le_lem_177 hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.card_le_lem_150 (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.card_le_lem_150 (hG.card_le_lem_18 (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.card_le_lem_150 (hG.card_le_lem_283 (hG.aux_le_lem_107 (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (auxDef_13761 g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.card_le_lem_150 (card_le_lem_363 hG hg) (hG.up h₂ (by omega))
  exact hG.card_le_lem_150 (hG.up hA (by omega)) hB

end Size
theorem lt_of_card_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (aux_sym_4509 : Type) (_ : Fintype aux_sym_4509) (wt : aux_sym_4509 → ℕ) (aux_sym_1698 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → aux_sym_4509)
      (aux_sym_8720 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → aux_sym_4509) (aux_sym_6531 : ∀ j, wt (inf j) = 40)
      (β : AuxNs4401 ⟨g, hg, Γ, base, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩) (basis : auxDef_13761 g → aux_sym_4509)
      (aux_sym_702 : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        AuxNs1294.AuxNs670 ⟨⟨g, hg, Γ, base, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩, β, basis, aux_sym_702⟩ ∧
        AuxNs1294.AuxNs5898 ⟨⟨g, hg, Γ, base, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩, β, basis, aux_sym_702⟩
          (G^[i + 30] b) := by
  classical
  let σ : AuxNs38 := ⟨g, hg, Γ, base, auxDef_3743 g Γ r m, auxDef_8769, aux_lt_lem_318, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : AuxNs4401 σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := auxDef_10633 g r m
      eta := .inr (.inr (.inr (.inl ())))
      fld_2286 := by change auxDef_8952 r m + 1 = _; unfold auxDef_8952; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      aux_sym_10379 := fun _ _ => rfl
      fld_1839 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      fld_136 := fun _ => rfl
      fld_410 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      fld_21 := fun _ e => (aux_le_lem_761 e.2).2 }
  have aux : ∀ l, β.auxDef_11165 l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : AuxNs1294.AuxNs5898 ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (card_le_lem_355 hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (aux_le_lem_7231 hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (aux_sym_6187 hG hr hm') (by omega),
        hG.up (aux_le_lem_1920 hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.aux_sym_4509, σ.h_step_36964, σ.wt, σ.aux_sym_1698, σ.s, σ.aux_sym_8720, σ.inf, σ.aux_sym_6531, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (aux_le_lem_761 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end aux_sym_5167.aux_sym_3096
