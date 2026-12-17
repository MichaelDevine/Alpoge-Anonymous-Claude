module
public import Proofs.Polynomial.PolyAlgHomFinsetEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace61
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly47

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037

structure AuxNs38.AuxNs5898 (σ : AuxNs38) (n : ℕ) : Prop where
  aux_sym_2928 : σ.g ≤ n
  aux_sym_10633 : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.aux_sym_4509 ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure AuxNs4401.AuxNs5898 {σ : AuxNs38} (β : AuxNs4401 σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  aux_sym_1393 : β.M ≤ n

structure AuxNs1294.AuxNs5898 (s : AuxNs1294) (n : ℕ) : Prop where
  model : s.σ.AuxNs5898 n
  branch : s.β.AuxNs5898 n

structure AuxNs6733.AuxNs5898 {s : AuxNs1294} {φ : Type} (c : AuxNs6733 s φ) (n : ℕ) : Prop where
  aux_sym_930 : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure AuxNs4972.AuxNs5898 {s : AuxNs1294} {ψ φ : Type} (c : AuxNs4972 s ψ φ) (n : ℕ) : Prop where
  aux_sym_930 : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem AuxNs38.AuxNs5898.mono {σ : AuxNs38} (h : σ.AuxNs5898 m) (hm : m ≤ n) : σ.AuxNs5898 n :=
  ⟨h.aux_sym_2928.trans hm, h.aux_sym_10633.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem AuxNs4401.AuxNs5898.mono {σ : AuxNs38} {β : AuxNs4401 σ} (h : β.AuxNs5898 m) (hm : m ≤ n) : β.AuxNs5898 n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.aux_sym_1393.trans hm⟩

theorem AuxNs1294.AuxNs5898.mono {s : AuxNs1294} (h : s.AuxNs5898 m) (hm : m ≤ n) : s.AuxNs5898 n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem AuxNs6733.AuxNs5898.mono {s : AuxNs1294} {φ : Type} {c : AuxNs6733 s φ} (h : c.AuxNs5898 m) (hm : m ≤ n) :
    c.AuxNs5898 n :=
  ⟨h.aux_sym_930.trans hm, fun f l => (h.index f l).trans hm⟩

theorem AuxNs4972.AuxNs5898.mono {s : AuxNs1294} {ψ φ : Type} {c : AuxNs4972 s ψ φ} (h : c.AuxNs5898 m) (hm : m ≤ n) :
    c.AuxNs5898 n :=
  ⟨h.aux_sym_930.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev auxDef_9048 (σ : AuxNs38) : Type :=
  (σ.Γ × auxDef_43 σ.auxDef_1669) ⊕ (σ.Γ × Σ s : σ.aux_sym_4509, auxDef_43 (σ.wt s * σ.auxDef_1669 ^ 2)) ⊕
    (σ.Γ × auxDef_43 (σ.auxDef_1669 + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × auxDef_43 (3 * σ.auxDef_1669 + 1)) ⊕
    (σ.Γ × (Fin (σ.auxDef_1669 + 1) × Fin (σ.auxDef_1669 - 1)) × auxDef_43 (4 * σ.auxDef_1669)) ⊕
    (σ.Γ × auxDef_43 (4 * σ.auxDef_1669 ^ 3))

private def auxDef_758 {σ : AuxNs38} : σ.AuxInd2 → auxDef_9048 σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem aux_injective_lem_312 {σ : AuxNs38} : Function.Injective (auxDef_758 (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [auxDef_758]

private def coeffDef_26 {σ : AuxNs38} {β : AuxNs4401 σ} : β.CoeffInd → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem aux_injective_lem_301 {σ : AuxNs38} {β : AuxNs4401 σ} :
    Function.Injective (coeffDef_26 (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [coeffDef_26]

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

section AuxNs3968
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem aux_le_lem_5056 : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.aux_lem_490 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem aux_le_lem_9565 : auxDef_3974 g ≤ G^[i + 5] b := by
  have h_step_24319 : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.aux_sym_32 (aux_le_lem_5056 hG hg) (hG.aux_le_lem_107 (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 2) (by norm_num)) h_step_24319

theorem aux_le_lem_5218 (hd : d ≤ G^[i] b) : aux_sym_8316 g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.aux_le_lem_105 hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (by norm_num)) (hG.aux_lem_490 (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.aux_sym_351 h₁ h₇

theorem aux_le_lem_2075 (hd : d ≤ G^[i] b) : Nat.card (aux_sym_6503 g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (aux_sym_8316 g d)) ≤ G^[i + 6] b :=
    hG.card_le_lem_283 (hG.up (aux_le_lem_5218 hG hg hd) (by omega))
  have hS : Nat.card (Fin (auxDef_3974 g + 1)) ≤ G^[i + 6] b := hG.card_le_lem_283 (hG.aux_le_lem_105 (aux_le_lem_9565 hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.card_le_lem_283 (hG.aux_le_lem_107 (i := i + 5) (by norm_num))
  exact hG.card_le_lem_67 h₃ (hG.card_le_lem_67 hF hS)

theorem aux_le_lem_10246 (hk : k ≤ G^[i] b) : auxDef_6044 g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.aux_sym_351 (hG.aux_lem_490 h₂) (hG.aux_lem_490 (hG.up hg (by omega)))

private theorem aux_le_lem_6826 : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.aux_sym_266 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) (aux_le_lem_5056 hG hg))
    (hG.aux_le_lem_107 (i := i + 2) (by norm_num))

theorem aux_le_lem_1310 (k : AuxNs175 g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (aux_le_lem_6826 hG hg)

theorem card_le_lem_200 : Nat.card (AuxNs175 g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.aux_le_lem_105 (aux_le_lem_6826 hG hg))

theorem card_le_lem_363 : Nat.card (auxDef_13761 g) ≤ G^[i + 10] b :=
  hG.card_le_lem_420 (hG.up (card_le_lem_200 hG hg) (by omega)) fun k =>
    hG.card_le_lem_283 (aux_le_lem_10246 hG (i := i + 5) (hG.up hg (by omega)) (aux_le_lem_1310 hG hg k))

theorem card_le_lem_273 : Nat.card (auxDef_12251 g) ≤ G^[i + 11] b :=
  hG.card_le_lem_150 (card_le_lem_363 hG hg) (hG.card_le_lem_431 (i := i + 9))

end AuxNs3968

namespace AuxNs38.AuxNs5898
variable {σ : AuxNs38} (h : σ.AuxNs5898 (G^[i] b))
include h

theorem aux_le_lem_3215 : σ.auxDef_1669 ≤ G^[i + 3] b := aux_le_lem_5056 hG h.aux_sym_2928

theorem aux_le_lem_10364 (t : σ.aux_sym_4509) : σ.wt t * σ.auxDef_1669 ^ 2 ≤ G^[i + 5] b :=
  hG.aux_sym_351 (hG.up (h.weight t) (by omega)) (hG.aux_sym_32 (h.aux_le_lem_3215 hG) (hG.aux_le_lem_107 (i := i + 1) (by norm_num)))

theorem card_le_lem_435 : Nat.card σ.AuxInd2 ≤ G^[i + 16] b := by
  have hp := h.aux_le_lem_3215 hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.aux_sym_10633 (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (auxDef_43 d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.card_le_lem_87 hd) hj
  have hA : Nat.card (σ.Γ × auxDef_43 σ.auxDef_1669) ≤ G^[i + 11] b := hG.card_le_lem_177 hΓ (hT hp (by omega))
  have h_step_6888 : Nat.card σ.aux_sym_4509 ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.aux_sym_4509, auxDef_43 (σ.wt s * σ.auxDef_1669 ^ 2)) ≤ G^[i + 11] b :=
    hG.card_le_lem_177 hΓ (hG.card_le_lem_420 h_step_6888 fun t => hG.up (hG.card_le_lem_87 (h.aux_le_lem_10364 hG t)) (by omega))
  have hC : Nat.card (σ.Γ × auxDef_43 (σ.auxDef_1669 + 8)) ≤ G^[i + 11] b :=
    hG.card_le_lem_177 hΓ (hT (hG.aux_sym_266 hp (hG.aux_le_lem_107 (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × auxDef_43 (3 * σ.auxDef_1669 + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.auxDef_1669 + 1 ≤ G^[i + 5] b :=
      hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.card_le_lem_283 (hG.aux_le_lem_107 (i := i + 6) (by omega))
    have aux_sym_9278 : Nat.card (auxDef_43 (3 * σ.auxDef_1669 + 1)) ≤ G^[i + 8] b := hG.up (hG.card_le_lem_87 h3) (by omega)
    have h₁ : Nat.card (Fin 2 × auxDef_43 (3 * σ.auxDef_1669 + 1)) ≤ G^[i + 9] b := hG.card_le_lem_177 (hn (by norm_num)) aux_sym_9278
    have h₂ : Nat.card (Fin 3 × Fin 2 × auxDef_43 (3 * σ.auxDef_1669 + 1)) ≤ G^[i + 10] b :=
      hG.card_le_lem_177 (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.card_le_lem_177 (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.auxDef_1669 + 1) × Fin (σ.auxDef_1669 - 1)) × auxDef_43 (4 * σ.auxDef_1669)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.auxDef_1669 ≤ G^[i + 4] b := hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.auxDef_1669 + 1)) ≤ G^[i + 4] b := hG.card_le_lem_283 (hG.aux_le_lem_105 hp)
    have hp₂ : Nat.card (Fin (σ.auxDef_1669 - 1)) ≤ G^[i + 4] b := hG.card_le_lem_283 (hG.up (hG.aux_lem_490 hp) (by omega))
    have aux_sym_903 : Nat.card (Fin (σ.auxDef_1669 + 1) × Fin (σ.auxDef_1669 - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.card_le_lem_177 hp₁ hp₂) (by omega)
    have aux_sym_2708 : Nat.card (auxDef_43 (4 * σ.auxDef_1669)) ≤ G^[i + 9] b := hG.up (hG.card_le_lem_87 h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.auxDef_1669 + 1) × Fin (σ.auxDef_1669 - 1)) × auxDef_43 (4 * σ.auxDef_1669)) ≤ G^[i + 10] b :=
      hG.card_le_lem_177 aux_sym_903 aux_sym_2708
    exact hG.card_le_lem_177 hΓ h₁
  have hF : Nat.card (σ.Γ × auxDef_43 (4 * σ.auxDef_1669 ^ 3)) ≤ G^[i + 11] b := by
    have h_step_53731 : 4 * σ.auxDef_1669 ^ 3 ≤ G^[i + 5] b :=
      hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 2) (by norm_num)) (hG.aux_sym_32 hp (hG.aux_le_lem_107 (i := i + 1) (by norm_num)))
    exact hG.card_le_lem_177 hΓ (hT h_step_53731 (by omega))
  have hsum : Nat.card (auxDef_9048 σ) ≤ G^[i + 16] b :=
    hG.card_le_lem_150 (hG.up hA (by omega)) (hG.card_le_lem_150 (hG.up hB (by omega)) (hG.card_le_lem_150 (hG.up hC (by omega))
      (hG.card_le_lem_150 (hG.up hD (by omega)) (hG.card_le_lem_150 hE hF))))
  exact hG.card_le_lem_5 aux_injective_lem_312 hsum

end AuxNs38.AuxNs5898

theorem AuxNs4401.AuxNs5898.card_le_lem_408 {σ : AuxNs38} {β : AuxNs4401 σ} (h : β.AuxNs5898 (G^[i] b)) :
    Nat.card β.CoeffInd ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.card_le_lem_283 (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.card_le_lem_283 h.values
  have h_step_12771 : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.card_le_lem_150 (hG.up hr (by omega)) (hG.card_le_lem_177 hr hr)
  exact hG.card_le_lem_5 aux_injective_lem_301 (hG.card_le_lem_150 hd h_step_12771)

namespace AuxNs1294.AuxNs5898
variable {s : AuxNs1294} (h : s.AuxNs5898 (G^[i] b))
include h

theorem aux_le_lem_9500 : s.auxDef_3911 ≤ G^[i + 5] b :=
  hG.aux_le_lem_105 (hG.aux_sym_351 (h.model.aux_le_lem_3215 hG) (hG.up h.branch.degree (by omega)))

theorem aux_lem_12650 (η : s.auxDef_1933) : s.auxDef_922 η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.aux_sym_95
  | inr v => exact hG.up h.branch.degree (by omega)

theorem aux_le_lem_1952 (c : auxDef_12251 s.σ.g) : s.auxDef_5715 c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact aux_le_lem_1310 hG h.model.aux_sym_2928 k.1
  | inr _ => exact Nat.zero_le _

theorem card_le_lem_71 : Nat.card (auxDef_58 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_283 h.branch.values
  exact hG.up (hG.card_le_lem _ (hG.card_le_lem_177 (hG.finset_card_le_lem_54 hr) (hG.card_le_lem_177 hr hr)))
    (by omega)

theorem card_le_lem_366 : Nat.card (aux_sym_5642 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_283 h.branch.values
  exact hG.card_le_lem_177 (hG.up hr (by omega)) (hG.card_le_lem_177 (hG.up hr (by omega)) (hG.card_le_lem_177 hr hr))

theorem card_le_lem_383 : Nat.card s.auxDef_1933 ≤ G^[i + 4] b :=
  hG.card_le_lem_150 (hG.up h.model.aux_sym_10633 (by omega)) (h.card_le_lem_71 hG)

theorem card_le_lem_237 : Nat.card (auxDef_12251 s.σ.g → Fin s.auxDef_3911) ≤ G^[i + 12] b :=
  hG.card_le_lem_67 (card_le_lem_273 hG h.model.aux_sym_2928) (hG.card_le_lem_283 (hG.up (h.aux_le_lem_9500 hG) (by omega)))

theorem aux_le_lem_8758 : s.auxDef_6500 ≤ G^[i + 5] b :=
  hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 2) (by norm_num))
    (hG.aux_sym_32 (h.model.aux_le_lem_3215 hG) (hG.aux_le_lem_107 (i := i + 1) (by norm_num)))

private theorem aux_le_lem_4293 : s.aux_decl_836 ≤ G^[i + 5] b :=
  hG.aux_sym_266 (hG.aux_sym_32 (h.model.aux_le_lem_3215 hG) (hG.aux_le_lem_107 (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem aux_le_lem_4696 : s.aux_decl_836 ≤ G^[i + 12] b := hG.up (h.aux_le_lem_4293 hG) (by omega)

theorem aux_le_lem_10483 : s.aux_sym_4591 ≤ G^[i + 20] b := by
  have hF : Fintype.card (auxDef_12251 s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_le_lem_273 hG h.model.aux_sym_2928
  have hT : s.auxDef_3911 ≤ G^[i + 11] b := hG.up (h.aux_le_lem_9500 hG) (by omega)
  have h_step_21241 : 8 * s.σ.auxDef_1669 + 2 ≤ G^[i + 5] b :=
    hG.aux_sym_266 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) (h.model.aux_le_lem_3215 hG))
      (hG.aux_le_lem_107 (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836 ≤ G^[i + 12] b :=
    hG.up (hG.aux_sym_351 h_step_21241 (h.aux_le_lem_4293 hG)) (by omega)
  unfold AuxNs1294.aux_sym_4591
  exact hG.up (hG.aux_sym_351 (hG.aux_sym_351 hF hT) hP) (by omega)

end AuxNs1294.AuxNs5898

end aux_sym_5167.aux_sym_3096
