module
public import Proofs.CombinatoricsGraph.CurveReductionCoeffEq530
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1850
public import Proofs.WittSubspace.CurveReductionWittSubspaceStruct288
public import Proofs.ArtinGalois.CurveReductionArtinGalois754

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm

structure WittSubspaceNs8.CoreArithmeticNs3446 (σ : WittSubspaceNs8) (n : ℕ) : Prop where
  genus : σ.g ≤ n
  artin_galois_iff_of_mvpoly_poly_lem_72 : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.CoreArithmeticStepNs2 ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure CoreArithmeticNs2576.CoreArithmeticNs3446 {σ : WittSubspaceNs8} (β : CoreArithmeticNs2576 σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  artin_galois_eq_lem_1140 : β.M ≤ n

structure ArtinGaloisNs502.CoreArithmeticNs3446 (s : ArtinGaloisNs502) (n : ℕ) : Prop where
  model : s.σ.CoreArithmeticNs3446 n
  branch : s.β.CoreArithmeticNs3446 n

structure CoreArithmeticNs3926.CoreArithmeticNs3446 {s : ArtinGaloisNs502} {φ : Type} (c : CoreArithmeticNs3926 s φ) (n : ℕ) : Prop where
  matrixLinearDef_136 : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure CoreArithmeticNs2900.CoreArithmeticNs3446 {s : ArtinGaloisNs502} {ψ φ : Type} (c : CoreArithmeticNs2900 s ψ φ) (n : ℕ) : Prop where
  matrixLinearDef_136 : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem WittSubspaceNs8.CoreArithmeticNs3446.mono {σ : WittSubspaceNs8} (h : σ.CoreArithmeticNs3446 m) (hm : m ≤ n) : σ.CoreArithmeticNs3446 n :=
  ⟨h.genus.trans hm, h.artin_galois_iff_of_mvpoly_poly_lem_72.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem CoreArithmeticNs2576.CoreArithmeticNs3446.mono {σ : WittSubspaceNs8} {β : CoreArithmeticNs2576 σ} (h : β.CoreArithmeticNs3446 m) (hm : m ≤ n) : β.CoreArithmeticNs3446 n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.artin_galois_eq_lem_1140.trans hm⟩

theorem ArtinGaloisNs502.CoreArithmeticNs3446.mono {s : ArtinGaloisNs502} (h : s.CoreArithmeticNs3446 m) (hm : m ≤ n) : s.CoreArithmeticNs3446 n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem CoreArithmeticNs3926.CoreArithmeticNs3446.mono {s : ArtinGaloisNs502} {φ : Type} {c : CoreArithmeticNs3926 s φ} (h : c.CoreArithmeticNs3446 m) (hm : m ≤ n) :
    c.CoreArithmeticNs3446 n :=
  ⟨h.matrixLinearDef_136.trans hm, fun f l => (h.index f l).trans hm⟩

theorem CoreArithmeticNs2900.CoreArithmeticNs3446.mono {s : ArtinGaloisNs502} {ψ φ : Type} {c : CoreArithmeticNs2900 s ψ φ} (h : c.CoreArithmeticNs3446 m) (hm : m ≤ n) :
    c.CoreArithmeticNs3446 n :=
  ⟨h.matrixLinearDef_136.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev AbsStruct72 (σ : WittSubspaceNs8) : Type :=
  (σ.Γ × CoreArithmeticStruct2 σ.coreArithmeticDef_362) ⊕ (σ.Γ × Σ s : σ.CoreArithmeticStepNs2, CoreArithmeticStruct2 (σ.wt s * σ.coreArithmeticDef_362 ^ 2)) ⊕
    (σ.Γ × CoreArithmeticStruct2 (σ.coreArithmeticDef_362 + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1)) ⊕
    (σ.Γ × (Fin (σ.coreArithmeticDef_362 + 1) × Fin (σ.coreArithmeticDef_362 - 1)) × CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362)) ⊕
    (σ.Γ × CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362 ^ 3))

private def injAbsDef {σ : WittSubspaceNs8} : σ.AbsVariant6 → AbsStruct72 σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem inj_coeff_abs_lt_lem {σ : WittSubspaceNs8} : Function.Injective (injAbsDef (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [injAbsDef]

private def injCoeffAbsDef {σ : WittSubspaceNs8} {β : CoreArithmeticNs2576 σ} : β.CoeffAbsVariant → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem inj_prop_lem_202 {σ : WittSubspaceNs8} {β : CoreArithmeticNs2576 σ} :
    Function.Injective (injCoeffAbsDef (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [injCoeffAbsDef]

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

section Genus
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem core_arithmetic_le_lem_3288 : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.combinatorics_graph_le_lem_32 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem core_arithmetic_le_lem_6068 : wittSubspaceDef_332 g ≤ G^[i + 5] b := by
  have h_le_hyp_6776 : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.artin_galois_le_of_nat_deg_lem (core_arithmetic_le_lem_3288 hG hg) (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num)) h_le_hyp_6776

theorem core_arithmetic_le_lem_3394 (hd : d ≤ G^[i] b) : abelianHeightsDef_646 g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.combinatorics_graph_le_lem_26 hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (hG.combinatorics_graph_le_lem_32 (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.tensor_liouville_le_lem_8 h₁ h₇

theorem card_le_lem_246 (hd : d ≤ G^[i] b) : Nat.card (CoreArithmeticNs2422 g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (abelianHeightsDef_646 g d)) ≤ G^[i + 6] b :=
    hG.card_le_lem_784 (hG.up (core_arithmetic_le_lem_3394 hG hg hd) (by omega))
  have hS : Nat.card (Fin (wittSubspaceDef_332 g + 1)) ≤ G^[i + 6] b := hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_26 (core_arithmetic_le_lem_6068 hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_30 (i := i + 5) (by norm_num))
  exact hG.card_le_lem_160 h₃ (hG.card_le_lem_160 hF hS)

theorem core_arithmetic_le_lem_6530 (hk : k ≤ G^[i] b) : coreArithmeticDef_1262 g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_32 h₂) (hG.combinatorics_graph_le_lem_32 (hG.up hg (by omega)))

private theorem core_arithmetic_le_lem_4424 : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) (core_arithmetic_le_lem_3288 hG hg))
    (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num))

theorem exp_le_lem_82 (k : CoreArithmeticNs88 g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (core_arithmetic_le_lem_4424 hG hg)

theorem card_le_lem_554 : Nat.card (CoreArithmeticNs88 g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.combinatorics_graph_le_lem_26 (core_arithmetic_le_lem_4424 hG hg))

theorem card_le_lem_1050 : Nat.card (CoreArithmeticStruct508 g) ≤ G^[i + 10] b :=
  hG.card_le_lem_1206 (hG.up (card_le_lem_554 hG hg) (by omega)) fun k =>
    hG.card_le_lem_784 (core_arithmetic_le_lem_6530 hG (i := i + 5) (hG.up hg (by omega)) (exp_le_lem_82 hG hg k))

theorem card_le_lem_760 : Nat.card (CoreArithmeticStruct444 g) ≤ G^[i + 11] b :=
  hG.card_le_lem_396 (card_le_lem_1050 hG hg) (hG.card_le_lem_1230 (i := i + 9))

end Genus

namespace WittSubspaceNs8.CoreArithmeticNs3446
variable {σ : WittSubspaceNs8} (h : σ.CoreArithmeticNs3446 (G^[i] b))
include h

theorem core_arithmetic_le_lem_2126 : σ.coreArithmeticDef_362 ≤ G^[i + 3] b := core_arithmetic_le_lem_3288 hG h.genus

theorem core_arithmetic_le_lem_6610 (t : σ.CoreArithmeticStepNs2) : σ.wt t * σ.coreArithmeticDef_362 ^ 2 ≤ G^[i + 5] b :=
  hG.tensor_liouville_le_lem_8 (hG.up (h.weight t) (by omega)) (hG.artin_galois_le_of_nat_deg_lem (h.core_arithmetic_le_lem_2126 hG) (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)))

theorem card_le_lem_1236 : Nat.card σ.AbsVariant6 ≤ G^[i + 16] b := by
  have hp := h.core_arithmetic_le_lem_2126 hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.artin_galois_iff_of_mvpoly_poly_lem_72 (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (CoreArithmeticStruct2 d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.card_le_lem_222 hd) hj
  have hA : Nat.card (σ.Γ × CoreArithmeticStruct2 σ.coreArithmeticDef_362) ≤ G^[i + 11] b := hG.card_le_lem_482 hΓ (hT hp (by omega))
  have h_step_hyp_7826 : Nat.card σ.CoreArithmeticStepNs2 ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.CoreArithmeticStepNs2, CoreArithmeticStruct2 (σ.wt s * σ.coreArithmeticDef_362 ^ 2)) ≤ G^[i + 11] b :=
    hG.card_le_lem_482 hΓ (hG.card_le_lem_1206 h_step_hyp_7826 fun t => hG.up (hG.card_le_lem_222 (h.core_arithmetic_le_lem_6610 hG t)) (by omega))
  have hC : Nat.card (σ.Γ × CoreArithmeticStruct2 (σ.coreArithmeticDef_362 + 8)) ≤ G^[i + 11] b :=
    hG.card_le_lem_482 hΓ (hT (hG.log_le_lem_14 hp (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.coreArithmeticDef_362 + 1 ≤ G^[i + 5] b :=
      hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_30 (i := i + 6) (by omega))
    have val_fld_5644 : Nat.card (CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1)) ≤ G^[i + 8] b := hG.up (hG.card_le_lem_222 h3) (by omega)
    have h₁ : Nat.card (Fin 2 × CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1)) ≤ G^[i + 9] b := hG.card_le_lem_482 (hn (by norm_num)) val_fld_5644
    have h₂ : Nat.card (Fin 3 × Fin 2 × CoreArithmeticStruct2 (3 * σ.coreArithmeticDef_362 + 1)) ≤ G^[i + 10] b :=
      hG.card_le_lem_482 (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.card_le_lem_482 (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.coreArithmeticDef_362 + 1) × Fin (σ.coreArithmeticDef_362 - 1)) × CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.coreArithmeticDef_362 ≤ G^[i + 4] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.coreArithmeticDef_362 + 1)) ≤ G^[i + 4] b := hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_26 hp)
    have hp₂ : Nat.card (Fin (σ.coreArithmeticDef_362 - 1)) ≤ G^[i + 4] b := hG.card_le_lem_784 (hG.up (hG.combinatorics_graph_le_lem_32 hp) (by omega))
    have prod_prop_lem : Nat.card (Fin (σ.coreArithmeticDef_362 + 1) × Fin (σ.coreArithmeticDef_362 - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.card_le_lem_482 hp₁ hp₂) (by omega)
    have val_fld_1524 : Nat.card (CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362)) ≤ G^[i + 9] b := hG.up (hG.card_le_lem_222 h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.coreArithmeticDef_362 + 1) × Fin (σ.coreArithmeticDef_362 - 1)) × CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362)) ≤ G^[i + 10] b :=
      hG.card_le_lem_482 prod_prop_lem val_fld_1524
    exact hG.card_le_lem_482 hΓ h₁
  have hF : Nat.card (σ.Γ × CoreArithmeticStruct2 (4 * σ.coreArithmeticDef_362 ^ 3)) ≤ G^[i + 11] b := by
    have h_eq_hyp_9418 : 4 * σ.coreArithmeticDef_362 ^ 3 ≤ G^[i + 5] b :=
      hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num)) (hG.artin_galois_le_of_nat_deg_lem hp (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)))
    exact hG.card_le_lem_482 hΓ (hT h_eq_hyp_9418 (by omega))
  have hsum : Nat.card (AbsStruct72 σ) ≤ G^[i + 16] b :=
    hG.card_le_lem_396 (hG.up hA (by omega)) (hG.card_le_lem_396 (hG.up hB (by omega)) (hG.card_le_lem_396 (hG.up hC (by omega))
      (hG.card_le_lem_396 (hG.up hD (by omega)) (hG.card_le_lem_396 hE hF))))
  exact hG.card_le_of_inj_lem inj_coeff_abs_lt_lem hsum

end WittSubspaceNs8.CoreArithmeticNs3446

theorem CoreArithmeticNs2576.CoreArithmeticNs3446.card_le_lem_1176 {σ : WittSubspaceNs8} {β : CoreArithmeticNs2576 σ} (h : β.CoreArithmeticNs3446 (G^[i] b)) :
    Nat.card β.CoeffAbsVariant ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.card_le_lem_784 (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.card_le_lem_784 h.values
  have h_eq_hyp_2206 : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.card_le_lem_396 (hG.up hr (by omega)) (hG.card_le_lem_482 hr hr)
  exact hG.card_le_of_inj_lem inj_prop_lem_202 (hG.card_le_lem_396 hd h_eq_hyp_2206)

namespace ArtinGaloisNs502.CoreArithmeticNs3446
variable {s : ArtinGaloisNs502} (h : s.CoreArithmeticNs3446 (G^[i] b))
include h

theorem deg_le_lem_70 : s.coreArithmeticDef_822 ≤ G^[i + 5] b :=
  hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 (h.model.core_arithmetic_le_lem_2126 hG) (hG.up h.branch.degree (by omega)))

theorem deg_abs_le_lem_2 (η : s.CoreArithmeticStruct60) : s.coreArithmeticDef_238 η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.matrix_linear_le_lem_14
  | inr v => exact hG.up h.branch.degree (by omega)

theorem card_abs_le_lem_30 (c : CoreArithmeticStruct444 s.σ.g) : s.coreArithmeticDef_1188 c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact exp_le_lem_82 hG h.model.genus k.1
  | inr _ => exact Nat.zero_le _

theorem card_le_lem_170 : Nat.card (CoreArithmeticStruct4 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_784 h.branch.values
  exact hG.up (hG.card_le_lem _ (hG.card_le_lem_482 (hG.card_le_lem_652 hr) (hG.card_le_lem_482 hr hr)))
    (by omega)

theorem card_le_lem_1058 : Nat.card (CoreArithmeticNs2110 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_784 h.branch.values
  exact hG.card_le_lem_482 (hG.up hr (by omega)) (hG.card_le_lem_482 (hG.up hr (by omega)) (hG.card_le_lem_482 hr hr))

theorem card_le_lem_1110 : Nat.card s.CoreArithmeticStruct60 ≤ G^[i + 4] b :=
  hG.card_le_lem_396 (hG.up h.model.artin_galois_iff_of_mvpoly_poly_lem_72 (by omega)) (h.card_le_lem_170 hG)

theorem card_le_lem_660 : Nat.card (CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822) ≤ G^[i + 12] b :=
  hG.card_le_lem_160 (card_le_lem_760 hG h.model.genus) (hG.card_le_lem_784 (hG.up (h.deg_le_lem_70 hG) (by omega)))

theorem core_arithmetic_le_lem_5576 : s.artinGaloisDef_754 ≤ G^[i + 5] b :=
  hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num))
    (hG.artin_galois_le_of_nat_deg_lem (h.model.core_arithmetic_le_lem_2126 hG) (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)))

private theorem core_arithmetic_le_lem_2818 : s.wittSubspaceDef_754 ≤ G^[i + 5] b :=
  hG.log_le_lem_14 (hG.artin_galois_le_of_nat_deg_lem (h.model.core_arithmetic_le_lem_2126 hG) (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem core_arithmetic_le_lem_3072 : s.wittSubspaceDef_754 ≤ G^[i + 12] b := hG.up (h.core_arithmetic_le_lem_2818 hG) (by omega)

theorem card_le_lem_1214 : s.logSumDef_4 ≤ G^[i + 20] b := by
  have hF : Fintype.card (CoreArithmeticStruct444 s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_le_lem_760 hG h.model.genus
  have hT : s.coreArithmeticDef_822 ≤ G^[i + 11] b := hG.up (h.deg_le_lem_70 hG) (by omega)
  have h_dvd_hyp_98 : 8 * s.σ.coreArithmeticDef_362 + 2 ≤ G^[i + 5] b :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) (h.model.core_arithmetic_le_lem_2126 hG))
      (hG.combinatorics_graph_le_lem_30 (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754 ≤ G^[i + 12] b :=
    hG.up (hG.tensor_liouville_le_lem_8 h_dvd_hyp_98 (h.core_arithmetic_le_lem_2818 hG)) (by omega)
  unfold ArtinGaloisNs502.logSumDef_4
  exact hG.up (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 hF hT) hP) (by omega)

end ArtinGaloisNs502.CoreArithmeticNs3446

end Arithmetic2.CurveReduction
