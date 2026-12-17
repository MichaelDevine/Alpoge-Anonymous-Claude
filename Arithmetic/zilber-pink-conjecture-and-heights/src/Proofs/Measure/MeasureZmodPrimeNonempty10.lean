module
public import Proofs.Measure.MeasureZmodPrime168
public import Proofs.Finset.NnrealFinsetCardLe20
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Metric.DistLogNnrealLe26
public import Proofs.ZMod.ZmodFinsetCard23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime]

theorem log_card_nonempty_of_zmod_lem (W : zmodPrimeDef_17 p) {n : ℕ} {I₀ : Finset aux_sym_247} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)}
    (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {AuxStruct77 : Set ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247)))} (hφ : Set.InjOn φ AuxStruct77)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))))
    (ℓ aux_sym_3989 : ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (h_step_31253 : Function.Injective dec) (hℓ : ∀ x ∈ AuxStruct77, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (h_step_30142 : ∀ x ∈ AuxStruct77, aux_sym_3989 x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (h_step_13602 : 0 ≤ τ₀)
    (h_step_24901 : aux_sym_297 (fun o => (h_step_36706 o, h_step_26997 o) ≠ ((((φ (aux_sym_9859 I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (aux_sym_9859 I₀ o)).2.1, (φ (aux_sym_9859 I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * aux_sym_297 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77) ≤ 1) :
    Nonempty (AuxNs5255 W n v h_step_36706 h_step_26997 I₀ (fun o => ℓ (aux_sym_9859 I₀ o)) (fun o => aux_sym_3989 (aux_sym_9859 I₀ o))
      (2 * aux_sym_406 (4 * τ₀ + 2 * aux_sym_297 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77))
        (Real.log (Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (zmodDef_240 p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := zmod_injective_lem_4 (p := p) (n := n)
        (show (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (x, d) =
          (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let h_step_37178 := Equiv.ofBijective G hG
  obtain ⟨V, h_step_49860⟩ : ∃ V : aux_sym_1797 → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => h_step_37178.symm (φ (aux_sym_9859 I₀ o)) := ⟨_, rfl⟩
  have h_step_8321 : ∀ o, G (V o) = φ (aux_sym_9859 I₀ o) := by
    intro o
    rw [h_step_49860]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) := by
    rw [Fintype.card_congr h_step_37178]
    exact hc
  have h_step_25479 : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      aux_sym_297 (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        aux_sym_297 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77) := by
    intro A
    rw [h_step_49860]
    exact card_le_of_finset_lem_20 (of_finset_lem_335 I₀) (fun x => h_step_37178.symm (φ x)) (h_step_37178.symm.injective.comp_injOn hφ) hc' A
  have h_step_25688 : Loc V := by
    rw [h_step_49860]
    exact (aux_sym_1069.of_finset_lem_390 I₀).comp fun x => h_step_37178.symm (φ x)
  have h_step_5175 : AuxNs2909 fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) :=
    aux_sym_1069.aux_lem_17925 h_step_53101
      ⟨fun aux_sym_1303 => (aux_sym_1303.1 + (v : ZMod (p ^ n)) * aux_sym_1303.2, aux_sym_1303.2), fun aux_sym_1303 => (aux_sym_1303.1 - (v : ZMod (p ^ n)) * aux_sym_1303.2, aux_sym_1303.2),
        fun aux_sym_1303 => by simp, fun aux_sym_1303 => by simp⟩
  have h0 : aux_sym_297 (fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (AuxNs325.aux_le_lem_3747 ?_) h_step_24901
    intro o aux_sym_8036 heq
    apply aux_sym_8036
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (aux_sym_9859 I₀ o)).1 = zmodDef_240 p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (h_step_8321 o)).symm
    have g2 : (φ (aux_sym_9859 I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (h_step_8321 o)).symm
    refine Prod.ext ?_ ?_
    · show h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o = (V o).1.1
      rw [ha, hb, g1, zmod_eq_lem_188]
      ring
    · show h_step_26997 o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, aux_sym_5944, h_step_14523⟩ := le_of_finset_card_lem_12 h_step_25688 h_step_25479 h_step_5175 h0
  obtain ⟨e, he, h_step_15621⟩ := aux_lem_9289 (ZMod p) aux_sym_5944.1
  have h_step_4066 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o)) Z) e) :=
    aux_sym_3104.2 ⟨aux_sym_5944, he, h_step_15621.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (zmodDef_240 p n t.1.1.1 t.1.2.1, zmodDef_240 p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have aux_sym_5336 := zmod_injective_lem_4 (p := p) (n := n)
        (show (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (x, d) =
          (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (x₂, d₂) from h1)
      have aux_sym_5555 := zmod_injective_lem_4 (p := p) (n := n)
        (show (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (y, d') =
          (fun aux_sym_9684 : ZMod (p ^ n) × ZMod p => zmodDef_240 p n aux_sym_9684.1 aux_sym_9684.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at aux_sym_5336 aux_sym_5555
      obtain ⟨rfl, rfl⟩ := aux_sym_5336
      obtain ⟨rfl, rfl⟩ := aux_sym_5555
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have h_step_29993 := aux_sym_1069.aux_lem_17925 h_step_4066 (Equiv.ofBijective F hF)
  have key : ∀ A : aux_sym_1797 → Prop, (∀ o, (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) = (V o).1 → Z o = (V o).2 →
      aux_sym_9859 I₀ o ∈ AuxStruct77 → ¬ A o) → aux_sym_297 A ≤ 4 * τ₀ + 2 * aux_sym_297 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77) := by
    intro A hA
    have s1 : aux_sym_297 A ≤ aux_sym_297 (fun o => (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) ≠ (V o).1) +
        aux_sym_297 (fun o => Z o ≠ (V o).2 ∨ aux_sym_9859 I₀ o ∉ AuxStruct77) := by
      refine AuxNs325.aux_le_lem_2945 ?_
      intro o h1 h2 h_step_42651
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 h_step_42651
    have s2 : aux_sym_297 (fun o => Z o ≠ (V o).2 ∨ aux_sym_9859 I₀ o ∉ AuxStruct77) ≤
        aux_sym_297 (fun o => Z o ≠ (V o).2) + aux_sym_297 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77) := by
      refine AuxNs325.aux_le_lem_2945 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have h_step_38019 : ∀ o, (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) = (V o).1 → Z o = (V o).2 →
      (zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1, h_step_26997 o, (Z o).2.1, (Z o).2.2) =
        φ (aux_sym_9859 I₀ o) := by
    intro o hA hB
    have hA1 : h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : h_step_26997 o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact h_step_8321 o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * aux_sym_297 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77) := by
    have := AuxNs325.aux_sym_9130 (fun o => aux_sym_9859 I₀ o ∉ AuxStruct77)
    linarith
  have aux_sym_5417 : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247)))) + 2 := by
    intro k hk
    have h_step_51736 : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | aux_sym_6142
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast aux_sym_6142) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have h_step_7409 : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have h_step_3831 : ∀ f : ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (AuxClass.size (m : aux_sym_247)))) + 2 :=
    fun f => aux_sym_5417 _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1
    E₂ := fun o => zmodDef_240 p n (h_step_26997 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    aux_sym_4795 := h_step_29993
    aux_sym_3282 := fun o => zmod_eq_lem_188 _ _
    aux_sym_1497 := fun o => zmod_eq_lem_188 _ _
    fld_2390 := fun o o' h => congrArg ℓ h
    fld_1588 := fun o o' h => congrArg aux_sym_3989 h
    aux_sym_3679 := ?_
    aux_sym_827 := ?_
    dist_fld_2 := ?_ }⟩
  · refine dist_le_of_log_finset_lem_2 W (show Loc fun o => ℓ (aux_sym_9859 I₀ o) from (aux_sym_1069.of_finset_lem_390 I₀).comp ℓ)
      (show Loc (aux_sym_352 (fun o => zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1) fun o => (Z o).2.1) from AuxNs325.aux_sym_9630 h_step_4066.1 (AuxNs325.aux_lem_10750 ()) fun t _ => (zmodDef_240 p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_step_3831 ℓ) (aux_sym_5417 _ (by rw [Finset.card_univ]; exact h_step_7409))
    · intro o hA hB hG aux_sym_8036
      apply aux_sym_8036
      rw [hℓ _ hG, ← h_step_38019 o hA hB]
    · intro o hA hB hG aux_sym_8036
      apply aux_sym_8036
      have h1 : ℓ (aux_sym_9859 I₀ o) = dec (zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← h_step_38019 o hA hB]
      show _ = Function.invFun dec (ℓ (aux_sym_9859 I₀ o))
      rw [h1, Function.leftInverse_invFun h_step_31253]
  · refine dist_le_of_log_finset_lem_2 W (show Loc fun o => aux_sym_3989 (aux_sym_9859 I₀ o) from (aux_sym_1069.of_finset_lem_390 I₀).comp aux_sym_3989)
      (show Loc (aux_sym_352 (fun o => zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * zmodDef_240 p n (h_step_26997 o) (e o)) fun o => (Z o).2.2) from AuxNs325.aux_sym_9630 h_step_4066.1 (AuxNs325.aux_lem_10750 ()) fun t _ => (zmodDef_240 p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * zmodDef_240 p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image aux_sym_3989) Finset.univ
      (fun o => Finset.mem_image_of_mem aux_sym_3989 (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_step_3831 aux_sym_3989) (aux_sym_5417 _ (by rw [Finset.card_univ]; exact h_step_7409))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * zmodDef_240 p n (h_step_26997 o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((h_step_26997 o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [zmod_eq_lem_153 (Y := ((h_step_26997 o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : aux_sym_3989 (aux_sym_9859 I₀ o) = dec (zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * zmodDef_240 p n (h_step_26997 o) (e o), (Z o).2.2) := by
        rw [h_step_30142 _ hG, ← h_step_38019 o hA hB, hm]
      intro aux_sym_8036
      apply aux_sym_8036
    · exact h1
    · show _ = Function.invFun dec (aux_sym_3989 (aux_sym_9859 I₀ o))
      rw [h1, Function.leftInverse_invFun h_step_31253]
  · refine dist_le_of_log_finset_lem_2 W (aux_sym_1069.of_finset_lem_390 I₀)
      (show Loc fun o => (zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1, h_step_26997 o, (Z o).2.1, (Z o).2.2) from
        AuxNs325.aux_sym_9630 h_step_4066.1 h_step_53101.1 fun t e' => (zmodDef_240 p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ AuxStruct77) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (aux_sym_5417 _ (by rw [Finset.card_univ])) (aux_sym_5417 _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG aux_sym_8036
      apply aux_sym_8036
      have hx := h_step_38019 o hA hB
      show _ = Function.invFunOn φ AuxStruct77
        (zmodDef_240 p n (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (Z o).1, h_step_26997 o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG aux_sym_8036
      exact aux_sym_8036 (h_step_38019 o hA hB)

end aux_sym_9833.Field.AuxNs305.AuxStruct27
