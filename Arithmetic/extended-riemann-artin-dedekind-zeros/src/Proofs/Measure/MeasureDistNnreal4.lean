module

public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureTendstoNhdsEqZero2
import Proofs.Measure.MeasureMatrixRingHom4
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureNnrealFinset4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem of_nnreal_lem_481 (θ : ℝ≥0) (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ) (A : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ)
    (h : AuxNs2909 (aux_sym_352 A X)) :
    aux_sym_23 w.A.toAuxStruct53 θ (ξ.Y A ⊞₂ y.Y X) =
      aux_sym_23 w.A.toAuxStruct53 θ (ξ.Y A) ⊞₂ aux_sym_23 w.A.toAuxStruct53 θ (y.Y X) := by
  have hA : AuxNs2909 A := h.aux_decl_90
  have h_step_45997 : AuxNs2909 X := h.snd
  have hb := dist_le_of_nnreal_lem_48 hA h.aux_lem_150 (ξ.fix A hA) (y.fix X h_step_45997) θ (aux_lem_25551 w.A.prod (ξ.mean A hA))
    (aux_lem_25551 w.A.prod (eq_zero_of_nnreal_lem_30 θ ξ A hA))
  have hpr : aux_sym_10645 (aux_sym_23 w.A.toAuxStruct53 θ (y.Y X)) = 0 :=
    (aux_iff_lem_2107 _).1 (aux_lem_25551 w.A.prod (eq_zero_of_nnreal_lem_30 θ y X h_step_45997))
  rw [hpr, show aux_sym_2804 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem aux_lem_29888 {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : AuxStruct302 w (Γ × Γ₂)) (y : AuxStruct302 w (Δ × Δ₂))
    (A₁ : aux_sym_1797 → Γ) (A₂ : aux_sym_1797 → Γ₂) (X₁ : aux_sym_1797 → Δ) (X₂ : aux_sym_1797 → Δ₂)
    (h : AuxNs2909 (aux_sym_352 (aux_sym_352 A₁ A₂) (aux_sym_352 X₁ X₂))) :
    aux_decl_921 (aux_sym_352 A₁ X₁) (ξ.Y (aux_sym_352 A₁ A₂) ⊞₂ y.Y (aux_sym_352 X₁ X₂)) =
      aux_decl_921 A₁ (ξ.Y (aux_sym_352 A₁ A₂)) ⊞₂ aux_decl_921 X₁ (y.Y (aux_sym_352 X₁ X₂)) := by
  have hN := aux_lem_25551 w.A.prod (ξ.mean _ h.aux_decl_90)
  have hN₀ := aux_lem_25551 w.A.prod (AuxNs57.aux_eq_zero_lem_1052 A₁ (ξ.mean _ h.aux_decl_90))
  have hd := dist_le_lem_52 h.aux_lem_150 (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.aux_decl_90) (y.fix _ h.snd) hN hN₀
  have hpr : aux_sym_10645 (aux_decl_921 X₁ (y.Y (aux_sym_352 X₁ X₂))) = 0 :=
    (aux_iff_lem_2107 _).1 (aux_lem_25551 w.A.prod (AuxNs57.aux_eq_zero_lem_1052 X₁ (y.mean _ h.snd)))
  rw [hpr, show aux_sym_2804 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem aux_eq_lem_1679 (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_23 w.A.toAuxStruct53 1 (y.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 X) = y.Y X := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hfy := y.fix X hX
  have h_step_20863 : aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 X) := aux_sym_9660 hX.1
  have hu : aux_sym_34 X (y.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 X) := (aux_lem_5172 X).1.box _ hfy _ h_step_20863
  rw [aux_eq_lem_11924 hB hu 1, ← aux_sym_788.Is.top (W := w.A.toAuxStruct53) hB]
  have aux_sym_9255 : B.top w.A.toAuxStruct53 ⊞₂ B.aux_sym_191 w.A.toAuxStruct53 = 0 := aux_sym_788.aux_sym_2786 B
  have hp : aux_sym_5591 (B.top w.A.toAuxStruct53) (B.aux_sym_191 w.A.toAuxStruct53) (y.Y X) :=
    AuxNs2796.aux_lem_2025 (AuxNs2796.aux_lem_19688 hB hfy)
  have h1 := (aux_sym_5591.eq_of_nnreal_lem_505 aux_sym_9255 hp 0 1).2
  rw [zero_add, one_smul, one_smul, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at h1
  rw [one_smul, h1]
  exact AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 X).1 (aux_lem_5172 X).2 hfy (fun v _ => le_rfl) (aux_sym_2604 _).ge

theorem dist_eq_lem_88 {X : aux_sym_1797 → Γ} {W : aux_sym_1797 → Δ} (hX : Loc X) (hW : Loc W) (h_step_16836 : Indep X W)
    {u u' p : w.A.M.F} (hu : aux_sym_34 X u) (hu' : aux_sym_34 X u') (hp : aux_sym_34 W p) (hu0 : u.aux_sym_181 = 0)
    (h_step_42436 : u'.aux_sym_181 = 0) (hp0 : p.aux_sym_181 = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := aux_lem_25551 w.A.prod hu0
  have hN' := aux_lem_25551 w.A.prod h_step_42436
  have h_step_48616 : AuxNs3846 (u ⊞₂ u') := aux_lem_25551 w.A.prod (by rw [aux_sym_6440.aux_eq_lem_2289, hu0, h_step_42436, add_zero])
  obtain ⟨hd, -, -⟩ := dist_eq_lem_155 h_step_16836 hN hN' h_step_48616 hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem eq_zero_of_nnreal_lem_62 {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : aux_sym_1797 → Θ) (hX : AuxNs2909 X) :
    aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F) = 0 := by
  have hm : (aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F)).aux_sym_181 = 0 := eq_zero_of_nnreal_lem_30 θ (aux_sym_10207.AuxNs207.aux_sym_256 : AuxStruct302 w Θ) X hX
  have hc : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : aux_sym_34 (fun _ : aux_sym_1797 => ()) (aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F)) :=
    of_nnreal_lem_120 hc ((aux_lem_5172 _).1.zero) θ
  have h1 : aux_decl_921 (fun _ : aux_sym_1797 => ()) (aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F)) = aux_sym_23 w.A.toAuxStruct53 θ 0 :=
    AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 _).1 (aux_lem_5172 _).2 hf (fun v _ => le_rfl) (aux_sym_2604 _).ge
  rw [aux_eq_lem_8332] at h1
  rw [← h1]
  exact (aux_iff_lem_2107 _).1 (aux_lem_25551 w.A.prod hm)

private theorem aux_lem_30413 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : aux_sym_1797 → ∀ α, Γ α} (hX : AuxNs2909 X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, h_step_32633⟩ := AuxNs2970.aux_lem_24768 ((aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (aux_decl_574 g (fun ω => X ω b)) (I b : Set aux_sym_247) := h_step_32633 b
  have h2 : DependsOn (aux_decl_574 g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset aux_sym_247) : Set aux_sym_247) := by
    intro ω ω' h
    funext β
    exact h_step_32633 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (of_finset_lem_76 h1 h2 hdisj).aux_decl_574 g⁻¹
  rwa [← aux_sym_1069.aux_eq_lem_8772, ← aux_sym_1069.aux_eq_lem_8772, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem eq_of_nnreal_lem_236 (θ : ℝ≥0) (F : ∀ α, AuxStruct302 w (Γ α)) (X : aux_sym_1797 → ∀ α, Γ α) (hX : AuxNs2909 X) :
    (aux_sym_1960 θ (AuxStruct302.aux_decl_151 F)).Y X = (AuxStruct302.aux_decl_151 fun α => aux_sym_1960 θ (F α)).Y X := by
  classical
  show aux_sym_23 w.A.toAuxStruct53 θ (AuxStruct302.auxDef_6884 F X) = AuxStruct302.auxDef_6884 (fun α => aux_sym_1960 θ (F α)) X
  unfold AuxStruct302.auxDef_6884
  set E : ∀ α, aux_sym_1797 → Γ α := fun α o => X o α with hE
  have h_step_37940 := (aux_iff_lem_1763 (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => aux_sym_23 w.A.toAuxStruct53 θ (x α) with hx'
  show aux_sym_23 w.A.toAuxStruct53 θ (aux_sym_4518 Finset.univ x) = aux_sym_4518 Finset.univ x'
  have hN : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (E α) (x α) := fun α =>
    ⟨aux_lem_25551 w.A.prod ((F α).mean _ (h_step_37940.1 α)), (F α).fix _ (h_step_37940.1 α)⟩
  have hN' : ∀ α, AuxNs3846 (x' α) ∧ aux_sym_34 (E α) (x' α) := fun α =>
    ⟨aux_lem_25551 w.A.prod (eq_zero_of_nnreal_lem_30 θ (F α) _ (h_step_37940.1 α)), of_nnreal_lem_486 θ (F α) _ (h_step_37940.1 α)⟩
  obtain ⟨K, hK, h_step_38958, -⟩ := aux_mem_lem_1470 h_step_37940.2 hN
  obtain ⟨K', hK', h_step_52568, h_step_24933⟩ := aux_mem_lem_1470 h_step_37940.2 hN'
  have key : ∀ s : Finset σ, aux_sym_23 w.A.toAuxStruct53 θ (aux_sym_4518 s x) = aux_sym_4518 s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [aux_sym_4518] using eq_zero_of_nnreal_lem_62 θ X hX
    | @insert b s hb ih =>
      rw [eq_of_finset_lem_289 hK hb (fun i _ => h_step_38958 i), eq_of_finset_lem_289 hK' hb (fun i _ => h_step_52568 i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := aux_lem_30413 hX hb
      have hfix : aux_sym_34 (fun ω (β : s) => X ω β) (aux_sym_4518 s x) := by
        intro g hg
        rw [eq_of_finset_lem_52]
        exact AuxNs2796.aux_eq_lem_11186 fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := dist_le_of_nnreal_lem_48 (h_step_37940.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : aux_sym_10645 (aux_sym_23 w.A.toAuxStruct53 θ (aux_sym_4518 s x)) = 0 := by
        rw [ih]
        exact (aux_iff_lem_2107 _).1 (h_step_24933 _ ((AuxNs1266.aux_lem_28937 hK').aux_sym_4518 fun i _ => h_step_52568 i))
      rw [hpr, show aux_sym_2804 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def auxDef_10805 : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem aux_eq_lem_6429 [∀ α, Nonempty (Φ α)] (F : ∀ α, AuxStruct302 w (Γ α × Φ α)) (X : aux_sym_1797 → ∀ α, Γ α) (hX : AuxNs2909 X) :
    (push (aux_sym_254 auxDef_10805 (aux_lem_18682 auxDef_10805) (AuxStruct302.aux_decl_151 F))).Y X = (AuxStruct302.aux_decl_151 fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := aux_lem_9289 (∀ α, Φ α) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hUX.symm⟩
  have hV : AuxNs2909 fun ω α => (X ω α, U ω α) := aux_lem_24513 (aux_lem_18682 auxDef_10805) (aux_sym_352 X U) h_step_36681
  have h_step_47508 := (aux_iff_lem_1763 (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [aux_eq_lem_14559 _ X U h_step_36681]
  have hR : (AuxStruct302.aux_decl_151 fun α => push (F α)).Y X =
      aux_sym_4518 Finset.univ fun α => aux_decl_921 (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show aux_sym_4518 _ _ = _
    exact AuxNs2796.aux_eq_lem_11186 fun α _ => aux_eq_lem_14559 (F α) _ _ (h_step_47508.1 α)
  rw [hR]
  exact MeasureNnrealNs.finset_eq_lem_121 _ X U hV fun α => ⟨(F α).mean _ (h_step_47508.1 α), (F α).fix _ (h_step_47508.1 α)⟩

end Pi

end AuxNs207

end aux_sym_10207
