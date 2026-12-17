module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodFilter36
public import Proofs.Measure.MeasureZmodFilter35
public import Proofs.Measure.MeasureFilterNnrealMem2
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Finset.NnrealFinsetListMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section h_step_7573

private theorem aux_eq_lem_5999 {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : auxDef_10052 none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem aux_eq_lem_6846 {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    auxDef_10052 (some a) i x p = aux_sym_8814 a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem aux_eq_lem_4691 {Δ Δ' : Type} (X : aux_sym_1797 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => f' (X o)) :=
  aux_eq_lem_12077 (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem aux_eq_zero_lem_1320 {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : aux_sym_8814 a Z l = 0 := by
  rw [AuxNs829.sum_lem_137]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem aux_eq_lem_5656 (a : ℤ) (Z : Fin (r + 1) → ℤ) : aux_sym_8814 (-a) (aux_sym_8814 a Z) = Z := by
  unfold aux_sym_8814
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, neg_add_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

private theorem aux_lem_7292 {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    aux_sym_8814 a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      aux_sym_8814 a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [AuxNs829.sum_lem_137]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem aux_sym_3911 (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ aux_sym_9864 hm T γ = aux_sym_9864 hm T γ' := by
  constructor
  · intro h; funext p; simp only [aux_sym_9864, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [aux_sym_9864] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem aux_eq_lem_6285 {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    auxDef_10052 none i (T γ) = fun _ => 0 := by
  funext p
  rw [aux_eq_lem_5999]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem aux_iff_lem_1029 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    auxDef_10052 none (j + (r - m)) (T γ) = auxDef_10052 none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [aux_eq_lem_5999, Fin.rev_rev] using this
  · intro h
    funext p
    rw [aux_eq_lem_5999, aux_eq_lem_5999]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem aux_iff_lem_365 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    auxDef_10052 none j (aux_sym_9864 hm T γ) = auxDef_10052 none j (aux_sym_9864 hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [aux_eq_lem_5999, Fin.rev_rev, aux_sym_9864] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [aux_eq_lem_5999, aux_eq_lem_5999]
    simp only [aux_sym_9864]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem aux_iff_lem_327 (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    auxDef_10052 (some a) i (T γ) = auxDef_10052 (some a) i (T γ') ↔
      auxDef_10052 (some a) i (aux_sym_9864 hm T γ) = auxDef_10052 (some a) i (aux_sym_9864 hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), aux_sym_8814 a (fun l => aux_sym_9864 hm T γ (φ, l)) l' =
      aux_sym_8814 a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => aux_lem_7292 hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [aux_eq_lem_6846]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [aux_eq_lem_6846] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [aux_eq_lem_6846] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem aux_iff_lem_1150 {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    auxDef_10052 (some a) i (T γ) = auxDef_10052 (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, aux_sym_8814 a (fun l => T γ (φ, l)) = aux_sym_8814 a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [aux_eq_lem_6846] using this
      · rw [aux_eq_zero_lem_1320 (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          aux_eq_zero_lem_1320 (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (aux_sym_8814 (-a)) (ht φ)) l
    simpa only [aux_eq_lem_5656] using this
  · intro h; rw [h]

private theorem aux_lt_lem_1109 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    ∃ 𝒦 : Set w.A.M.F, AuxNs938 𝒦 ∧
      (∀ i, i < r → aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 v i (T (X o))) ∈ 𝒦) ∧
      aux_sym_9505 w.A.toAuxStruct53 (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then auxDef_22 v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, h_step_11735, hmem⟩ := AuxNs5632.aux_mem_lem_78 (w := w) X hX g hg
  refine ⟨𝒦, h_step_11735, fun i hi => ?_, ?_⟩
  · have e : aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 v i (T (X o))) =
        aux_sym_9505 w.A.toAuxStruct53 (fun o => g i (X o)) := by
      refine aux_eq_lem_4691 (w := w) X (fun γ => auxDef_10052 v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : aux_sym_9505 w.A.toAuxStruct53 (fun o => T (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => g r (X o)) := by
      refine aux_eq_lem_4691 (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end h_step_7573

theorem of_zmod_log_lem_7 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : AuxStruct302 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zmodDef_66 Z (T γ)) (aux_sym_201 q' v ρ₀ Y) (nnrealDef_133 r v ρ₀ T) (aux_sym_7357.aux_decl_302 sc 5) := by
  exact MeasureZmodNs89.of_zmod_log_lem_13 aux_sym_9897 v ρ₀ hρ Y T hT hq hΓ hnm

theorem nnreal_of_zmod_log_lem_2 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : AuxStruct302 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zmodDef_66 Z (T γ)) (aux_sym_201 q' v ρ₀ Y) (nnrealDef_222 ((r : ℝ≥0) + ρ₀) T) (aux_sym_7357.aux_decl_302 sc 5) := by
  exact MeasureZmodNs125.nnreal_of_zmod_log_lem aux_sym_9897 v ρ₀ hρ Y T hT hq hΓ hnm

theorem nnreal_lem_43 {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    aux_sym_7087 (nnrealDef_133 (w := w) r (some a) ρ₀ T)
      (nnrealDef_133 m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (aux_sym_9864 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, h_step_11735, h_step_43743, h_step_7877⟩ := aux_lt_lem_1109 (w := w) (some a) T X hX
  have hP : aux_sym_9505 w.A.toAuxStruct53 (fun o => T (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => aux_sym_9864 hm T (X o)) :=
    aux_eq_lem_4691 (w := w) X _ _ (aux_sym_3911 hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : aux_sym_4518 (Finset.range m) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 (some a) i (T (X o))) =
      aux_sym_4518 (Finset.range m)
        (fun j => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 (some a) j (aux_sym_9864 hm T (X o))) := by
    refine aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_eq_lem_11186 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact aux_eq_lem_4691 (w := w) X _ _ (aux_iff_lem_327 hm hj a T hz)
  have hhi : aux_sym_4518 (Finset.Ico m r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => T (X o)) := by
    rw [aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_eq_lem_11186
        (v := fun _ => aux_sym_9505 w.A.toAuxStruct53 (fun o => T (X o))) fun i hi => ?_,
      aux_sym_4249.aux_sym_1256.aux_sym_4366.nnreal_card_eq_of_finset_lem h_step_11735 h_step_7877, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact aux_eq_lem_4691 (w := w) X _ _ (aux_iff_lem_1150 hi.1 a T hz)
  have h_step_33644 : aux_sym_4518 (Finset.range m)
      (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 (some a) i (T (X o))) ∈ 𝒦 :=
    aux_sym_9833.mem_of_finset_lem_69 h_step_11735 _ fun i hi => h_step_43743 i (by simp only [Finset.mem_range] at hi; omega)
  simp only [nnrealDef_133, nnrealDef_200, auxDef_66, finsetDef_102]
  rw [hsplit, aux_sym_9833.eq_of_finset_lem_24 h_step_11735 hd fun i hi => h_step_43743 i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    aux_sym_10020.AuxNs938.aux_lem_58 h_step_11735 h_step_33644 (h_step_11735.smul _ _ h_step_7877) (h_step_11735.smul _ _ h_step_7877), aux_sym_10020.aux_sym_2792, hlo, hP]
  exact (dist_self _).le

theorem of_nnreal_lem_114 {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    aux_sym_7087 (nnrealDef_133 (w := w) r none ρ₀ T) (nnrealDef_133 m none ρ₀ (aux_sym_9864 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, h_step_11735, h_step_43743, -⟩ := aux_lt_lem_1109 (w := w) none T X hX
  have hP : aux_sym_9505 w.A.toAuxStruct53 (fun o => T (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => aux_sym_9864 hm T (X o)) :=
    aux_eq_lem_4691 (w := w) X _ _ (aux_sym_3911 hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have aux_sym_5060 : aux_sym_4518 ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 none i (T (X o))) =
      aux_sym_4518 (Finset.range m) (fun j => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 none (j + (r - m)) (T (X o))) :=
    aux_sym_4249.aux_sym_1256.aux_sym_4366.eq_of_finset_lem_98 h_step_11735 (addRightEmbedding (r - m)) fun i hi => h_step_43743 _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have aux_sym_6647 : aux_sym_4518 (Finset.range (r - m)) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 none i (T (X o))) = 0 :=
    aux_sym_4249.aux_sym_1256.aux_eq_zero_lem_1626 fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [aux_eq_lem_6285 (m := m) (i := i) (by omega) T hz]
      exact aux_eq_zero_lem_579 _
  have hA : aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 none i (T (X o))) =
      aux_sym_4518 (Finset.range m) (fun j => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 none j (aux_sym_9864 hm T (X o))) := by
    rw [hsplit, aux_sym_9833.eq_of_finset_lem_24 h_step_11735 hd fun i hi => h_step_43743 i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), aux_sym_6647, aux_sym_10020.aux_sym_3680, aux_sym_5060]
    refine aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_eq_lem_11186 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact aux_eq_lem_4691 (w := w) X (fun γ => auxDef_10052 none (j + (r - m)) (T γ))
      (fun γ => auxDef_10052 none j (aux_sym_9864 hm T γ))
      fun γ γ' => (aux_iff_lem_1029 hm hj T hz γ γ').trans (aux_iff_lem_365 hm hj T hz γ γ').symm
  simp only [nnrealDef_133, nnrealDef_200, auxDef_66, finsetDef_102]
  rw [hA, hP]
  exact (dist_self _).le

end aux_sym_10207.aux_sym_86
