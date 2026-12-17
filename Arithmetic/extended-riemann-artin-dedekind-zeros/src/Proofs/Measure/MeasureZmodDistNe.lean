module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Measure.MeasureFilterNnreal12
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1163

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs77.MeasureFilterNs20

variable {w : aux_sym_9833.AuxNs1686}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def zmodDef_161 (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem finset_eq_lem_122 {𝒦 : Set w.A.M.F} (h_step_11735 : AuxNs938 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : aux_sym_4518 Finset.univ u = u α ⊞₂ aux_sym_4518 (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [eq_of_finset_lem_289 h_step_11735 (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem of_finset_lem_272 {𝒦 : Set w.A.M.F} (h_step_11735 : AuxNs938 𝒦) {Δ : Type} {Z : aux_sym_1797 → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, aux_sym_34 Z (u β)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  induction s using Finset.induction_on with
  | empty => rw [aux_sym_8059]; exact AuxNs423.aux_sym_10174 Z
  | insert a s ha ih =>
    rw [eq_of_finset_lem_289 h_step_11735 ha (fun i _ => hu i)]
    exact AuxNs1721.aux_sym_459 (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem of_finset_lem_179 {𝒦 : Set w.A.M.F} (h_step_11735 : AuxNs938 𝒦) (hN : ∀ y ∈ 𝒦, AuxNs3846 y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : AuxNs3846 (aux_sym_4518 s u) :=
  hN _ (AuxNs938.aux_mem_lem_868 h_step_11735 fun i _ => hu i)

theorem dist_le_of_zmod_nnreal_lem_6 (K : ∀ α, AuxStruct302 w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : aux_sym_1797 → ∀ β, ZMod (q β)} {X : aux_sym_1797 → Γ} (hUX : AuxNs2909 (aux_sym_352 U X)) (h_step_55302 : AuxNs2909 (aux_sym_352 U' X))
    (h_step_44515 : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (h_step_6688 : aux_sym_297 (fun o => aux_sym_1850 (fun o => U' o α) o ≠
      aux_sym_1850 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (h_step_3873 : aux_sym_297 (fun o => aux_sym_1850 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + aux_sym_1850 (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((AuxStruct302.aux_decl_151 K).Y U ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o)))
      ((AuxStruct302.aux_decl_151 K).Y U' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : aux_sym_1797 → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with h_step_49860
  set F : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o)) with h_step_29193
  obtain ⟨hU, hX, h_step_27936⟩ := aux_sym_3104.1 hUX
  obtain ⟨hU', -, -⟩ := aux_sym_3104.1 h_step_55302
  obtain ⟨hUc, h_step_54534⟩ := (aux_iff_lem_1763 (E := fun β o => U o β)).1 hU
  obtain ⟨h_step_19464, h_step_33160⟩ := (aux_iff_lem_1763 (E := fun β o => U' o β)).1 hU'
  have h_step_26134 : AuxNs2909 (aux_sym_352 (fun o => U o α) X) :=
    aux_sym_3104.2 ⟨hUc α, hX, h_step_27936.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : AuxNs2909 V := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 h_step_26134 (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : aux_sym_1797 → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with h_step_28647
  set Z' : aux_sym_1797 → ZMod (q α) × Γ := aux_sym_352 (fun o => U o α) X with h_step_30936
  have h_step_29191 : Indep Z Z' := by
    have h := AuxNs2909.comp hUX (aux_lem_18682 (zmodDef_161 (q := q) (Γ := Γ) α))
    exact (aux_sym_3104.1 h).2.2
  have h_step_37027 : Loc fun o => c (X o) := Loc.comp hX.1 c
  have h_step_10659 : aux_sym_34 Z' F := aux_sym_34.mono (aux_sym_9660 h_step_37027) (fun o o' h => by
    simp only [h_step_30936, aux_sym_352, Prod.mk.injEq] at h; simp only [h.2])
  have h_step_4137 : aux_sym_34 Z' (J.Y fun o => U o α) := aux_sym_34.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [h_step_30936, aux_sym_352, Prod.mk.injEq] at h; exact h.1)
  have h_step_820 : aux_sym_34 Z' (J.Y V) := aux_sym_34.mono (J.fix _ hV) (fun o o' h => by
    simp only [h_step_30936, aux_sym_352, Prod.mk.injEq] at h; simp only [h_step_49860, h.1, h.2])
  obtain ⟨𝒦, h_step_11735, hmem, hN⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) h_step_54534
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨aux_lem_17726 ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨h_step_50515, h_step_14466, h_step_25680, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) h_step_33160
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨aux_lem_17726 ((K β).mean _ (h_step_19464 β)), (K β).fix _ (h_step_19464 β)⟩
  set aux_sym_5108 : w.A.M.F := aux_sym_4518 (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with h_step_12352
  have h_step_56052 : aux_sym_4518 (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = aux_sym_5108 := by
    refine aux_eq_lem_11186 fun β hβ => ?_
    have aux_sym_8036 : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [h_step_44515 _ β aux_sym_8036]
  have h_step_4911 : AuxNs3846 aux_sym_5108 := of_finset_lem_179 h_step_11735 hN _ _ hmem
  have h_step_52614 : aux_sym_34 Z aux_sym_5108 := of_finset_lem_272 h_step_11735 _ _ hmem fun β hβ =>
    aux_sym_34.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [h_step_28647] using this)
  have h_step_36880 : (AuxStruct302.aux_decl_151 K).Y U = (J.Y fun o => U o α) ⊞₂ aux_sym_5108 := by
    show aux_sym_4518 Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [finset_eq_lem_122 h_step_11735 α _ hmem, hK]
  have h_step_33677 : (AuxStruct302.aux_decl_151 K).Y U' = (J.Y fun o => U' o α) ⊞₂ aux_sym_5108 := by
    show aux_sym_4518 Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [finset_eq_lem_122 h_step_14466 α _ h_step_25680, hK, h_step_56052]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine aux_sym_10207.AuxNs204.dist_le_of_zmod_coprime_lem w J J (aux_sym_9563 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      h_step_37027 hcard (hUc α) ?_ κ hV ?_
    · exact (h_step_27936.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using h_step_3873
  have h_step_54295 : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T :=
    AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w J J (h_step_19464 α) hV hp h_step_6688
  have hA := (dist_eq_lem_62 (W := w.A.toAuxStruct53) h_step_29191 h_step_4911 h_step_52614 h_step_4137 h_step_10659).2
  have hB := (dist_eq_lem_62 (W := w.A.toAuxStruct53) h_step_29191 h_step_4911 h_step_52614 h_step_820 h_step_10659).2
  have hC := (dist_eq_lem_62 (W := w.A.toAuxStruct53) h_step_29191 h_step_4911 h_step_52614 (AuxNs1721.aux_sym_459 h_step_820 h_step_10659)
    (AuxNs1721.aux_sym_459 h_step_4137 h_step_10659)).1
  rw [h_step_36880, h_step_33677]
  calc dist ((J.Y fun o => U o α) ⊞₂ aux_sym_5108 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ aux_sym_5108 ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ aux_sym_5108 ⊞₂ F) (J.Y V ⊞₂ aux_sym_5108 ⊞₂ F) +
        dist (J.Y V ⊞₂ aux_sym_5108 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ aux_sym_5108 ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [aux_sym_7494 (J.Y fun o => U o α), aux_sym_7494 (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact h_step_54295

end Step

section h_step_41567

variable {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ aux_sym_2771 : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def zmodFinsetDef_10 (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem card_of_zmod_exp_lem (f : Γ₀ → ∀ α, ZMod (q' α)) (h_step_43223 : AuxNs234 f) (h_step_20491 : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, AuxStruct302 w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = AuxNs207.aux_sym_256)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.AuxNs3805 sc (q' α) (a α)) (h_step_24797 : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → aux_sym_2771) (c : Γ → Θ) (aux_sym_8786 : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => zmodFinsetDef_10 f act S a x)
    (h_step_6688 : ∀ (A : aux_sym_1797 → Γ₀) (X : aux_sym_1797 → Γ), AuxNs2909 (aux_sym_352 A X) → ∀ α ∈ L,
      aux_sym_297 (fun o => aux_sym_1850 (fun o => f (act (A o) (X o)) α) o ≠
        aux_sym_1850 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_step_3873 : ∀ (A : aux_sym_1797 → Γ₀) (X : aux_sym_1797 → Γ), AuxNs2909 (aux_sym_352 A X) → ∀ α ∈ L,
      aux_sym_297 (fun o => aux_sym_1850 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + aux_sym_1850 (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (AuxNs207.aux_sym_254 f h_step_43223 (AuxStruct302.aux_decl_151 K)) (nnrealDef_50 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X h_step_34477 => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_step_47360 : aux_sym_9505 w.A.toAuxStruct53 (fun o => g (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o)) :=
    aux_eq_lem_12077 (fun o o' h => (aux_sym_8786 _ _).2 h) (fun o o' h => (aux_sym_8786 _ _).1 h)
  have aux_sym_4677 : (nnrealDef_50 (w := w) 1 g).Y X = aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o)) := by
    rw [eq_of_nnreal_lem_482, one_smul, h_step_47360]
  have h_step_51920 : ∀ S : Finset σ, AuxNs2909 (aux_sym_352 (fun o => zmodFinsetDef_10 f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (zmodFinsetDef_10 f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (zmodFinsetDef_10 f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, h_step_20491]
    exact AuxNs2909.comp h_step_34477 (aux_lem_18682 (Equiv.ofBijective _ hb))
  have aux_sym_5024 : ∀ S ⊆ L, dist ((AuxStruct302.aux_decl_151 K).Y (fun o => zmodFinsetDef_10 f act ∅ (A o) (X o)) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o)))
      ((AuxStruct302.aux_decl_151 K).Y (fun o => zmodFinsetDef_10 f act S (A o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro aux_sym_9614
      have h_step_8430 : α ∈ L := aux_sym_9614 (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => aux_sym_9614 (Finset.mem_insert_of_mem hβ))
      have h2 := dist_le_of_zmod_nnreal_lem_6 (sc := sc) K α (J α) (h_step_24797 α h_step_8430) c hcard (κ α) (h_step_51920 S) (h_step_51920 (insert α S))
        (fun o β hβ => by simp [zmodFinsetDef_10, Finset.mem_insert, hβ]) hp
        (by
          have := h_step_6688 A X h_step_34477 α h_step_8430
          simpa [zmodFinsetDef_10, hα] using this)
        (by
          have := h_step_3873 A X h_step_34477 α h_step_8430
          simpa [zmodFinsetDef_10, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => zmodFinsetDef_10 f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [zmodFinsetDef_10]
  have hL : (AuxStruct302.aux_decl_151 K).Y (fun o => zmodFinsetDef_10 f act L (A o) (X o)) = (AuxStruct302.aux_decl_151 K).Y (fun o => f (act (A o) (X o))) := by
    show aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    refine aux_eq_lem_11186 fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [zmodFinsetDef_10, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have h_step_7688 := aux_sym_5024 L le_rfl
  rw [h0, hL] at h_step_7688
  show dist ((AuxStruct302.aux_decl_151 K).Y (fun o => f (A o)) ⊞₂ (nnrealDef_50 (w := w) 1 g).Y X)
    ((AuxStruct302.aux_decl_151 K).Y (fun o => f (act (A o) (X o))) ⊞₂ (nnrealDef_50 (w := w) 1 g).Y X) ≤ _
  rw [aux_sym_4677]
  exact h_step_7688

end h_step_41567

section finsetSumDef_52

theorem aux_eq_lem_12321 {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (aux_sym_6589 : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, aux_sym_6129 z u = aux_sym_6129 z v) : u = v := by
  have h1 := h u hu
  have h2 := h v aux_sym_6589
  have hd := dist_lem u v
  rw [← aux_sym_2604, ← aux_sym_2604] at hd
  have hc : aux_sym_6129 v u = aux_sym_6129 u v := aux_sym_876 v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def zmodDef_191 (K : ∀ α : Fin κ × Fin (m + 1), AuxStruct302 w (ZMod (q α))) (i' : ℕ) : AuxStruct302 w (∀ α, ZMod (q α)) :=
  AuxStruct302.aux_decl_151 fun α => if (α.2 : ℕ) ≤ i' then K α else AuxNs207.aux_sym_256

theorem finset_eq_lem_126 {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (h_step_11735 : AuxNs938 𝒦) (t : ℕ → AuxStruct302 w Γ)
    (X : aux_sym_1797 → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (aux_decl_49 t n).Y X = aux_sym_4518 (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, aux_sym_8059]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, eq_of_finset_lem_289 h_step_11735 (by simp) hmem]
    show (aux_decl_49 t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), aux_sym_7494]

theorem nnreal_of_zmod_lem_5 (K : ∀ α : Fin κ × Fin (m + 1), AuxStruct302 w (ZMod (q α))) :
    AuxNs207.aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (aux_decl_49 (zmodDef_191 K) m) 0 := by
  classical
  intro X hX
  obtain ⟨h_step_18364, h_step_33693⟩ := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) h_step_33693
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨aux_lem_17726 ((K α).mean _ (h_step_18364 α)), (K α).fix _ (h_step_18364 α)⟩
  have aux_sym_8976 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else AuxNs207.aux_sym_256).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have h_step_18988 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact h_step_11735.zero
  have hpi : ∀ i', (zmodDef_191 K i').Y X =
      aux_sym_4518 Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show aux_sym_4518 Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else AuxNs207.aux_sym_256).Y fun o => X o α) = _
    exact aux_eq_lem_11186 fun α _ => aux_sym_8976 i' α
  have h_step_56006 : ∀ i', (zmodDef_191 K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact AuxNs938.aux_mem_lem_868 h_step_11735 fun α _ => h_step_18988 i' α
  rw [finset_eq_lem_126 h_step_11735 _ X m fun i _ => h_step_56006 i]
  have hL : (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      aux_sym_4518 Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have h_step_9496 : (aux_sym_4518 Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    AuxNs938.aux_mem_lem_868 h_step_11735 fun α _ => h_step_11735.smul _ _ (hmem α)
  have h_step_51115 : (aux_sym_4518 (Finset.range m) fun i => (zmodDef_191 K i).Y X) ∈ 𝒦 :=
    AuxNs938.aux_mem_lem_868 h_step_11735 fun i _ => h_step_56006 i
  rw [aux_eq_lem_12321 h_step_9496 h_step_51115 ?_, dist_self]
  intro z hz
  rw [aux_sym_4366.sum_eq_lem_800 h_step_11735 hz (fun α _ => h_step_11735.smul _ _ (hmem α)),
    aux_sym_4366.sum_eq_lem_800 h_step_11735 hz (fun i _ => h_step_56006 i)]
  simp_rw [hpi, aux_sym_4366.sum_eq_lem_800 h_step_11735 hz (fun α _ => h_step_18988 _ α), eq_of_nnreal_lem_359]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_step_45713 : ∑ i ∈ Finset.range m, aux_sym_6129 z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * aux_sym_6129 z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h_step_45713]
  have h_step_5932 : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [h_step_5932, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end finsetSumDef_52

end aux_sym_10207.AuxNs1163
