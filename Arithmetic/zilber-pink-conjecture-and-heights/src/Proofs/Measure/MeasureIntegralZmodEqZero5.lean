module

public import Proofs.Measure.MeasureIntegralMatrixNeZero3
public import Proofs.ZMod.ZmodPrimeNnrealLe4
import Proofs.Measure.MeasureZmodPrime161
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasurableMeasureIntegrable151
import Proofs.General.NnrealEq10
import Proofs.Measure.MeasureFilterNnreal14

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (Is aux_sym_7508 top)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.Is
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788.Is (top)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.Is
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.aux_sym_7508
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788.aux_sym_7508 (aux_sym_6757)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.aux_sym_7508
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_24822 aux_sym_2975)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (on)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4366
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_4366 (aux_exists_lem_448)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4366
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5666
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_5666 (smul aux_sym_60)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5666
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
export _root_.aux_sym_4249.aux_sym_1256.Loc (comp)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_zero_lem_277 zmod_lem_154 card_le_of_zmod_finset_lem_4 aux_eq_lem_16612 aux_eq_lem_8139 aux_lem_1503)
export _root_.aux_sym_4249.aux_sym_1256 (sum_eq_lem_458)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (aux_eq_lem_3505)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l : ℝ}

theorem aux_sym_10579 (η l μ : ℝ) : aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := by
  unfold aux_sym_6937
  by_cases h : μ ∈ aux_sym_3054 η l <;> simp [h]

theorem aux_lem_32508 (η l : ℝ) : aux_sym_5666 p (1 - aux_sym_6937 η l) :=
  aux_sym_5666.aux_sym_60 (p := p) (aux_sym_5666.const (p := p) 1) (aux_sym_9561 (p := p) η l).1

omit [Fact p.Prime] in
theorem aux_sym_5666.aux_lem_591 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : aux_sym_5666 p γ) (c : Prop) [Decidable c] :
    aux_sym_5666 p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact aux_sym_5666.const 0

variable [W.IsDense]

theorem eq_of_nnreal_lem_133 {n k : ℕ} (hk : k < n) {L : aux_sym_1797 → ZMod (p ^ n)} (hL : AuxNs2909 L) (γ : ℝ → ℝ≥0) :
    nnreal_aux_3 D n (fun i => if i = k then γ else 0) L = D.aux_sym_2265 γ (aux_sym_1611 p k ∘ L) := by
  unfold nnreal_aux_3
  have hz : ∀ i ∈ Finset.range n, D.aux_sym_2265 (if i = k then γ else 0) (aux_sym_1611 p i ∘ L) =
      if i = k then D.aux_sym_2265 γ (aux_sym_1611 p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.aux_sym_256 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))
  rw [aux_eq_lem_11186 hz]
  exact aux_sym_7945.aux_eq_lem_3505 (Finset.mem_range.2 hk) _

namespace AuxNs5146
open aux_sym_4249.aux_sym_10020
private noncomputable def zmodNnrealDef_20 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  nnreal_aux_3 D (j + 1) (aux_sym_7499 η l j ϱ γ) (zmodDef_204 E₁ E₂ v) ⊞₂ nnreal_aux_3 D (j + 1) (aux_sym_7499 η l j ϱ 0)
      (aux_sym_8286 E₁ E₂ v)

private noncomputable def zmodNnrealDef_10 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.aux_sym_2265 (γ * (1 - aux_sym_6937 η l)) (aux_sym_4010 (aux_sym_1611 p 0 ∘ E₁) (aux_sym_1611 p 0 ∘ E₂) v) ⊞₂
    D.aux_sym_2265 (γ * aux_sym_6937 η l) (aux_sym_4010 (aux_sym_1611 p j ∘ E₁) (aux_sym_1611 p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}

private theorem aux_lem_33083 (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (γ * (1 - aux_sym_6937 η l)) :=
  hγ.mul (aux_lem_32508 η l)

private theorem aux_lem_16796 (hγ : aux_sym_5666 p γ) : aux_sym_5666 p (γ * aux_sym_6937 η l) :=
  hγ.mul (aux_sym_9561 η l)

private theorem eq_zero_of_zmod_lem_46 (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) (hγ : aux_sym_5666 p γ)
    (v : OnePoint (ZMod p)) :
    zmodNnrealDef_10 D η l j γ E₁ E₂ v = nnreal_aux_3 D (j + 1)
      ((fun i => if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) + fun i => if i = j then γ *
          aux_sym_6937 η l else 0)
      (zmodDef_204 E₁ E₂ v) := by
  have h_step_33782 : AuxNs2909 (zmodDef_204 E₁ E₂ v) := (aux_sym_3104.1 (aux_lem_13825 v hU)).1
  rw [(integral_finset_eq_of_zmod_lem (fun i => (aux_lem_33083 hγ).aux_lem_591 (i = 0))
      (fun i => (aux_lem_16796 hγ).aux_lem_591 (i = j)) 1 h_step_33782).1, eq_of_nnreal_lem_133 (Nat.succ_pos j) h_step_33782,
      eq_of_nnreal_lem_133 (Nat.lt_succ_self j) h_step_33782,
    aux_eq_lem_1304 E₁ E₂ v (Nat.succ_pos j), aux_eq_lem_1304 E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem eq_of_zmod_lem_275 (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) (hγ : aux_sym_5666 p γ) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_20 D η l j ϱ γ E₁ E₂ v = ϱ • zmodDef_213 D η l j E₁ E₂ ⊞₂ zmodNnrealDef_10 D η l j γ E₁ E₂ v := by
  classical
  have h_step_41299 := aux_lem_13825 v hU
  obtain ⟨h_step_1271, h_step_1184, -⟩ := aux_sym_3104.1 h_step_41299
  obtain ⟨h_step_3238, h_step_26219, -⟩ := aux_sym_3104.1 hU
  obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 (E := ![zmodDef_204 E₁ E₂ v, aux_sym_8286 E₁ E₂ v]) D (aux_lem_21941.2 h_step_41299)
  have hA1 : aux_sym_5666 p (aux_sym_6937 η l) := aux_sym_9561 η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then aux_sym_6937 η l else 0 with h_step_53407
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - aux_sym_6937 η l) else 0 with h_step_18648
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * aux_sym_6937 η l else 0 with h_step_9051
  have h_step_35244 : ∀ i, aux_sym_5666 p (A i) := fun i => hA1.aux_lem_591 _
  have h_step_44554 : ∀ i, aux_sym_5666 p (B i) := fun i => (aux_lem_33083 hγ).aux_lem_591 _
  have h_step_2313 : ∀ i, aux_sym_5666 p (B' i) := fun i => (aux_lem_16796 hγ).aux_lem_591 _
  have hBB' : ∀ i, aux_sym_5666 p ((B + B') i) := fun i => aux_sym_5666.add (h_step_44554 i) (h_step_2313 i)
  have hP : aux_sym_7499 η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [aux_sym_7499, h_step_53407, h_step_18648, h_step_9051, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : aux_sym_7499 η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [aux_sym_7499, h_step_53407, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have h_step_11464 : ∀ i, aux_sym_5666 p ((ϱ • A) i) := fun i => aux_sym_5666.smul (h_step_35244 i) ϱ
  have hsum := integral_finset_eq_of_zmod_lem (D := D) h_step_11464 hBB' 0 h_step_1271
  have aux_sym_2955 : ∀ {E : aux_sym_1797 → ZMod (p ^ (j + 1))}, AuxNs2909 E → nnreal_aux_3 D (j + 1) (ϱ • A) E = ϱ • nnreal_aux_3 D
      (j + 1) A E :=
    fun hE => (integral_finset_eq_of_zmod_lem (D := D) h_step_35244 h_step_35244 ϱ hE).2.1
  have aux_sym_10764 : ∀ {E : aux_sym_1797 → ZMod (p ^ (j + 1))}, AuxNs2909 E → nnreal_aux_3 D (j + 1) A E =
      (aux_sym_8376 D η l j).up (j + 1) E :=
    fun hE => (lt_of_zmod_nnreal_lem_3 (D := D) (Nat.le_succ j) (γ := fun _ => aux_sym_6937 η l) (fun _ => hA1) hE).symm
  have h_step_3006 : nnreal_aux_3 D (j + 1) (B + B') (zmodDef_204 E₁ E₂ v) = zmodNnrealDef_10 D η l j γ E₁ E₂ v :=
    (eq_zero_of_zmod_lem_46 hU hγ v).symm
  have aux_sym_8287 : nnreal_aux_3 D (j + 1) (B + B') (zmodDef_204 E₁ E₂ v) ∈ 𝒦 :=
      by simpa using AuxNs2004.nnreal_aux_3 h_step_11735 hBB' 0
  have h_step_9531 := h_step_11735.flat
  have h_step_35046 := h_step_9531.smul ϱ (nnreal_aux_3 D (j + 1) A (zmodDef_204 E₁ E₂ v))
      (by simpa using AuxNs2004.nnreal_aux_3 h_step_11735 h_step_35244 0)
  have h_step_38846 := h_step_9531.smul ϱ (nnreal_aux_3 D (j + 1) A (aux_sym_8286 E₁ E₂ v))
      (by simpa using AuxNs2004.nnreal_aux_3 h_step_11735 h_step_35244 1)
  unfold zmodNnrealDef_20 zmodDef_213
  rw [hP, hP0, hsum.1, aux_sym_2955 h_step_1271, aux_sym_2955 h_step_1184, h_step_9531.aux_lem_58 h_step_35046 aux_sym_8287 h_step_38846, aux_sym_7494 _ (ϱ • _),
    ← h_step_9531.aux_lem_58 h_step_35046 h_step_38846 aux_sym_8287, ← aux_sym_7451, of_nnreal_lem_185 v hU h_step_35244 (D := D), aux_sym_10764 h_step_3238, aux_sym_10764 h_step_26219,
    h_step_3006]


private theorem aux_eq_zero_lem_1502 (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) (hγ : aux_sym_5666 p γ) :
    ∃ n', aux_sym_6440.aux_sym_9799 (zmodDef_213 D η l j E₁ E₂) n' ∧ AuxNs3846 (zmodDef_213 D η l j E₁ E₂) ∧
      (∀ x, aux_sym_6945 x → aux_sym_6440.AuxNs5301 (zmodDef_213 D η l j E₁ E₂) n' x ∧ aux_sym_6129 (zmodDef_213 D η l j E₁ E₂) x = 0) ∧
      ∀ v, aux_sym_6440.AuxNs5301 (zmodDef_213 D η l j E₁ E₂) n' (zmodNnrealDef_10 D η l j γ E₁ E₂ v) ∧
        aux_sym_6129 (zmodNnrealDef_10 D η l j γ E₁ E₂ v) (zmodDef_213 D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hU
  have hA : aux_sym_5666 p (aux_sym_6937 η l) := aux_sym_9561 η l
  have h_step_49023 : ∀ μ, aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := aux_sym_10579 η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then aux_sym_6937 η l else 0 with h_step_6211
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - aux_sym_6937 η l else 1 with h_step_12036
  have ha : ∀ i, aux_sym_5666 p (a i) := fun i => hA.aux_lem_591 _
  have hc : ∀ i, aux_sym_5666 p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [aux_lem_32508 η l, aux_sym_5666.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases h_step_49023 μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : zmodDef_213 D η l j E₁ E₂ = nnreal_aux_3 D (j + 1) a E₁ ⊞₂ nnreal_aux_3 D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (lt_of_zmod_nnreal_lem_3 (Nat.le_succ j) (fun _ => hA) h₁)
        (lt_of_zmod_nnreal_lem_3 (Nat.le_succ j) (fun _ => hA) h₂)
  set aux_sym_10735 := nnreal_aux_3 D (j + 1) c E₁ ⊞₂ nnreal_aux_3 D (j + 1) c E₂ with h_step_52690
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hU
  obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 (n := j + 1) D (aux_lem_21941.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (δ i)) →
      nnreal_aux_3 D (j + 1) δ E₁ ⊞₂ nnreal_aux_3 D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    h_step_11735.flat.box _ (h_step_11735.nnreal_aux_3 hδ 0) _ (h_step_11735.nnreal_aux_3 hδ 1)
  have h_step_18435 : B.auxDef_12924 (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, AuxNs3846 x ∧ B.aux_sym_7508 x := fun x hx =>
    ⟨h_step_11735.aux_sym_3123 x hx, aux_sym_34.on (h_step_11735.fix x hx) h_step_18435⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (δ i)) → nnreal_aux_3 D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => h_step_11735.nnreal_aux_3 hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (δ i)) → nnreal_aux_3 D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => h_step_11735.nnreal_aux_3 hδ 1
  have hsum : zmodDef_213 D η l j E₁ E₂ ⊞₂ aux_sym_10735 = aux_sym_788.top W B := by
    rw [hV, h_step_52690, h_step_11735.flat.aux_eq_lem_10110 (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (integral_finset_eq_of_zmod_lem ha hc 1 h₁).1, ← (integral_finset_eq_of_zmod_lem ha hc 1 h₂).1, hac,
      aux_sym_10185 h₁, aux_sym_10185 h₂, ← (aux_sym_9780 h₁₂).1,
      aux_sym_788.Is.top hB]
  have h_step_31131 : zmodDef_213 D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨h_step_19063, h_step_49969, h_step_23721, aux_sym_9539⟩ := aux_sym_158 (hon _ h_step_31131) (hon _ (hmem hc)) hsum
  refine ⟨_, h_step_19063, (hon _ h_step_31131).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := aux_eq_zero_lem_277 h_step_19063 ⟨(hon _ h_step_31131).1, aux_sym_788.aux_sym_7508.aux_sym_6757 (hon _ h_step_31131).2⟩
      ⟨h_step_49969, aux_sym_788.aux_sym_7508.aux_sym_6757 h_step_23721⟩ hx
    exact ⟨k, e⟩
  have hFG := aux_lem_13825 v hU
  obtain ⟨hF, hG, h_step_11776⟩ := aux_sym_3104.1 hFG
  obtain ⟨h_step_3642, h_step_13149⟩ := aux_exists_lem_532 (n := j + 1) D (aux_lem_21941.2 hFG)
  have h_step_2033 : zmodDef_213 D η l j E₁ E₂ = nnreal_aux_3 D (j + 1) a (zmodDef_204 E₁ E₂ v) ⊞₂ nnreal_aux_3 D (j + 1) a
      (aux_sym_8286 E₁ E₂ v) :=
    hV.trans (of_nnreal_lem_185 v hU ha).symm
  have h_step_6005 : zmodDef_213 D η l j E₁ E₂ ∈ h_step_3642 := h_step_2033 ▸ h_step_13149.flat.box _ (h_step_13149.nnreal_aux_3 ha 0) _ (h_step_13149.nnreal_aux_3 ha 1)
  have h_step_40434 : aux_sym_10735 ∈ h_step_3642 := by
    rw [h_step_52690, ← of_nnreal_lem_185 v hU hc]; exact h_step_13149.flat.box _ (h_step_13149.nnreal_aux_3 hc 0) _ (h_step_13149.nnreal_aux_3 hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) + fun i => if i = j then γ * aux_sym_6937 η l
        else 0 with h_step_42297
  have hb : ∀ i, aux_sym_5666 p (b i) := fun i => ((aux_lem_33083 hγ).aux_lem_591 _).add
      ((aux_lem_16796 hγ).aux_lem_591 _)
  have hu : zmodNnrealDef_10 D η l j γ E₁ E₂ v = nnreal_aux_3 D (j + 1) b (zmodDef_204 E₁ E₂ v) :=
    eq_zero_of_zmod_lem_46 hU hγ v
  have hum : zmodNnrealDef_10 D η l j γ E₁ E₂ v ∈ h_step_3642 := hu ▸ h_step_13149.nnreal_aux_3 hb 0
  have h_step_35196 : B.auxDef_12924 (fun ω α => ![zmodDef_204 E₁ E₂ v, aux_sym_8286 E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (AuxNs6494.aux_decl_255 (aux_lem_18812 E₁ E₂ v) ω ω').1 (h_step_18435 h)
  refine ⟨(aux_sym_9539 _ (aux_sym_34.on (h_step_13149.fix _ hum) h_step_35196)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact h_step_13149.flat.add _ h_step_6005 _ h_step_40434 _ hum
  have h_step_27391 : nnreal_aux_3 D (j + 1) a (zmodDef_204 E₁ E₂ v) ∈ h_step_3642 := h_step_13149.nnreal_aux_3 ha 0
  have h_step_38063 : nnreal_aux_3 D (j + 1) a (aux_sym_8286 E₁ E₂ v) ∈ h_step_3642 := h_step_13149.nnreal_aux_3 ha 1
  rw [h_step_2033, h_step_13149.flat.add _ h_step_27391 _ h_step_38063 _ hum, hu]
  have hnb := of_nnreal_lem_153 (D := D) (j := j + 1) hb
  rw [aux_eq_zero_lem_338 h_step_11776 (hnb.aux_sym_3123 _ hF) (Eqv.aux_sym_35 hnb.eqv hF)
      (Eqv.aux_sym_35 (of_nnreal_lem_153 (D := D) (j := j + 1) ha).eqv hG),
    (integral_finset_eq_of_zmod_lem hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases h_step_49023 μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem aux_eq_lem_13275 (aux_sym_5649 : aux_sym_5591 p η l) (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    aux_sym_2804 (zmodDef_213 D η l j E₁ E₂) ^ 2 = 2 * (j * aux_sym_197 η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) aux_sym_5649.aux_sym_9678
  have hA : aux_sym_5666 p (aux_sym_6937 η l) := aux_sym_9561 η l
  have hr₁ : AuxNs2909 (aux_sym_27 p j ∘ E₁) := AuxNs2909.comp h₁ (zmod_lem_146 (Nat.le_succ j))
  have hr₂ : AuxNs2909 (aux_sym_27 p j ∘ E₂) := AuxNs2909.comp h₂ (zmod_lem_146 (Nat.le_succ j))
  have h_step_3006 : ∀ i : ℕ, aux_sym_5666 p ((fun _ : ℕ => aux_sym_6937 η l) i) := fun _ => hA
  have h_step_50400 := of_nnreal_lem_153 (D := D) (j := j) h_step_3006
  have hsq : ∀ {E : aux_sym_1797 → ZMod (p ^ j)}, AuxNs2909 E → aux_sym_2804 (nnreal_aux_3 D j (fun _ => aux_sym_6937 η l) E) ^ 2 =
      j * aux_sym_197 η := by
    intro E hE
    rw [← aux_sym_2604, (integral_finset_eq_of_zmod_lem h_step_3006 h_step_3006 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, AuxNs413.aux_sym_3515 D hp3, ← (aux_sym_5591.integral_eq_lem_21 aux_sym_5649).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases aux_sym_10579 η l μ with h | h <;> simp [h]
  have hip : aux_sym_6129 (nnreal_aux_3 D j (fun _ => aux_sym_6937 η l) (aux_sym_27 p j ∘ E₁))
      (nnreal_aux_3 D j (fun _ => aux_sym_6937 η l) (aux_sym_27 p j ∘ E₂)) = 0 :=
    aux_eq_zero_lem_338 (Indep.mono h₁₂ (aux_sym_1069.aux_lem_24822 E₁ (aux_sym_27 p j))
        (aux_sym_1069.aux_lem_24822 E₂ (aux_sym_27 p j)))
      (h_step_50400.aux_sym_3123 _ hr₁) (Eqv.aux_sym_35 h_step_50400.eqv hr₁) (Eqv.aux_sym_35 h_step_50400.eqv hr₂)
  show aux_sym_2804 (nnreal_aux_3 D j (fun _ => aux_sym_6937 η l) (aux_sym_27 p j ∘ E₁) ⊞₂ nnreal_aux_3 D j (fun _ => aux_sym_6937 η l)
      (aux_sym_27 p j ∘ E₂)) ^ 2 = _
  rw [aux_eq_lem_15214, hsq hr₁, hsq hr₂, hip]
  ring

private theorem of_zmod_lem_272 (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    AuxNs2909 (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) :=
  (aux_sym_3104.1 (aux_lem_14401 (aux_lem_1379 hU hi) v).1).1

private theorem of_zmod_lem_227 {e e' : aux_sym_1797 → ZMod p} (v : OnePoint (ZMod p)) :
    auxDef_10189 (aux_sym_4010 e e' v) (aux_sym_352 e e') := by
  cases v with
  | infty => exact aux_sym_1069.aux_sym_2975 e e'
  | coe s => exact aux_sym_1069.aux_lem_24822 (aux_sym_352 e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem aux_lem_950 (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) (hj : 0 < j) :
    Indep (aux_sym_352 (aux_sym_1611 p 0 ∘ E₁) (aux_sym_1611 p 0 ∘ E₂)) (aux_sym_352 (aux_sym_1611 p j ∘ E₁) (aux_sym_1611 p j ∘ E₂)) := by
  have h := aux_sym_8692 (aux_lem_21941.2 hU)
  exact aux_lem_4968 h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem aux_eq_zero_lem_704 (μ : ℝ) : (γ * (1 - aux_sym_6937 η l)) μ * (γ * aux_sym_6937 η l) μ = 0 := by
  rcases aux_sym_10579 η l μ with h | h <;> simp [h]

private theorem aux_eq_lem_9733 : γ * (1 - aux_sym_6937 η l) + γ * aux_sym_6937 η l = γ := by
  funext μ
  rcases aux_sym_10579 η l μ with h | h <;> simp [h]

omit [AuxStruct53.IsDense W] in
private theorem of_finset_lem_50 {n n' : W.M.F} (h : aux_sym_6440.aux_sym_9799 n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, aux_sym_6440.AuxNs5301 n n' (u i)) : aux_sym_6440.AuxNs5301 n n' (aux_sym_4518 t u) := by
  simp only [← Finset.mem_toList] at hu; unfold aux_sym_4518; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.aux_sym_6701 0).2 (by simp)
  | cons a L ih => exact h.aux_lem_29127 (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem aux_lem_29309 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) : Indep Z fun _ : aux_sym_1797 => () :=
  ⟨aux_sym_5944, Loc.comp aux_sym_5944 fun _ => (), fun c z => by
    rw [aux_sym_1069.aux_eq_lem_2827 (fun _ => Subsingleton.elim _ _ : ∀ _ : aux_sym_1797, () = z), mul_one]
    simp⟩

private theorem aux_eq_zero_lem_1266 (hU : AuxNs2909 (aux_sym_352 E₁ E₂)) (hγ : aux_sym_5666 p γ) :
    ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 ∧
      (∀ x, aux_sym_6945 x → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 x ∧ aux_sym_6129
          (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 (zmodNnrealDef_20 D η l j ϱ γ E₁ E₂ v) := by
  have aux_sym_3777 : AuxNs2909 fun ω α => ![E₁, E₂] α ω := aux_lem_21941.2 hU
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 aux_sym_3777 (aux_lem_29309 aux_sym_3777.1)
  obtain ⟨h_step_14826, h_step_19063, ⟨h_step_34582, hXB⟩, ⟨h_step_3184, h_step_24924⟩, -, h_step_24235⟩ := aux_lt_lem_943 (W := W) aux_sym_3777 hB
  refine ⟨h_step_14826, h_step_19063, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := aux_eq_zero_lem_277 h_step_19063 ⟨h_step_34582, aux_sym_788.aux_sym_7508.aux_sym_6757 hXB⟩ ⟨h_step_3184, aux_sym_788.aux_sym_7508.aux_sym_6757 h_step_24924⟩ hx
    exact ⟨h1, h2⟩
  have aux_sym_9001 : ∀ i, auxDef_10189 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂))
      (fun ω α => aux_sym_1611 p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have h_step_9759 : ∀ i < j + 1, ∀ x : W.M.F, aux_sym_34 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) x →
      aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 x := fun i hi x hx =>
    h_step_24235 i hi x (aux_sym_34.mono hx (aux_sym_9001 i))
  unfold zmodNnrealDef_20 nnreal_aux_3
  refine h_step_19063.aux_lem_29127 (of_finset_lem_50 h_step_19063 _ _ fun i hi => ?_) (of_finset_lem_50 h_step_19063 _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [aux_eq_lem_1304 E₁ E₂ v hi']
    exact h_step_9759 i hi' _ (of_zmod_lem_88 D (aux_lem_1379 hU hi') (aux_sym_10382 hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := aux_sym_3104.1 (aux_lem_1379 hU hi')
    have hP := aux_sym_10382 (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (aux_sym_5666.const 0) i
    rw [aux_eq_lem_5933 E₁ E₂ v i]
    rcases v with _ | v
    exacts [h_step_9759 i hi' _ (aux_sym_34.mono (Eqv.aux_sym_35 (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      h_step_9759 i hi' _ (aux_sym_34.mono (Eqv.aux_sym_35 (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end AuxNs5146

variable {j : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))

include hE

open AuxNs5146 in
theorem integral_nnreal_le_of_zmod_lem_2 (h : aux_sym_5591 p η l) {ϱ : ℝ≥0} {γ} (hγ : aux_sym_5666 p γ) {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (aux_sym_8639 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L) (aux_sym_92 D η l j ϱ γ L))
    (ny : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (y L) (aux_sym_92 D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ≤
        aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ ⊞₂ zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, AuxNs3846 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s ⊞₂ t • zmodFinsetDef_2 W (j + 1) ![E₁, E₂])) := by
  have h1 := aux_lem_33083 (η := η) (l := l) hγ
  have h2 := aux_lem_16796 (η := η) (l := l) hγ
  obtain ⟨h_step_14826, h_step_19063, hinv, h_step_1592⟩ := aux_eq_zero_lem_1266 (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := card_le_of_zmod_finset_lem_4 h_step_19063 C (fun v _ => h_step_1592 v) (fun v _ =>
    let ⟨aux_sym_9303, hL2, _⟩ := aux_sym_3104.1 (aux_lem_14401 hE v).1
    aux_lem_27523 v hE (le_trans (by norm_num) h.aux_sym_9678) (aux_sym_10382 hγ)
        (aux_sym_10382 (aux_sym_5666.const 0))
      (Eqv.aux_sym_35 hq aux_sym_9303) (Eqv.aux_sym_35 hy hL2) (aux_sym_8639 _ aux_sym_9303) (ny _ hL2)) s
  obtain ⟨n', h_step_32354, -, h_step_12149, hV⟩ := aux_eq_zero_lem_1502 (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have h_step_3006 : aux_sym_312 p C (zmodNnrealDef_10 D η l j γ E₁ E₂) s = zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : zmodNnrealDef_10 D η l 0 γ E₁ E₂ = fun v =>
          D.aux_sym_2265 (γ * (1 - aux_sym_6937 η l) + γ * aux_sym_6937 η l) (aux_sym_4010 (aux_sym_1611 p 0 ∘ E₁) (aux_sym_1611 p 0 ∘ E₂) v) := by
        funext v
        rw [AuxNs413.add D h1 h2 (of_zmod_lem_272 hE (by omega) v)]
        rfl
      rw [e, zmodNnrealFinsetDef_14]
      exact aux_lem_15419 D (aux_lem_1379 hE (by omega)) h1 C s h2 (aux_eq_zero_lem_704)
    · exact AuxNs413.of_zmod_finset_lem_4 D (aux_lem_1379 hE (by omega))
        (aux_lem_950 hE hj) h1 C _ (fun v _ => aux_sym_34.mono
          (Eqv.aux_sym_35 (D.eqv _ h2) (of_zmod_lem_272 hE (by omega) v)) (of_zmod_lem_227 v)) s
  have h_step_6774 : aux_sym_312 p C (zmodNnrealDef_20 D η l j ϱ γ E₁ E₂) s =
      zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ := by
    rw [aux_eq_lem_16612 (fun v _ => (eq_of_zmod_lem_275 hE hγ v).trans (aux_sym_7494 _ _)),
      aux_eq_lem_8139 h_step_32354 (fun v _ => (hV v).1) ϱ s, h_step_3006]
  have h_step_22589 : aux_sym_6440.AuxNs5301 (zmodDef_213 D η l j E₁ E₂) n' (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) :=
    h_step_3006 ▸ aux_lem_1503 h_step_32354 (fun v _ => (hV v).1) s
  have h_step_12765 : aux_sym_6129 (zmodDef_213 D η l j E₁ E₂) (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) = 0 := by
    rw [← h_step_3006, sum_eq_lem_458 h_step_32354 (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [aux_sym_876]; exact (hV v).2
  have h_step_34581 : aux_sym_2804 (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p := by
    have hm := AuxNs413.aux_sym_3515 D (by have := h.aux_sym_9678; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zmodNnrealFinsetDef_14, ← aux_lem_15419 D (aux_lem_1379 hE (by omega)) h1 C s h2 (aux_eq_zero_lem_704),
        aux_eq_lem_9733, integral_lem_23 D (aux_lem_1379 hE (by omega)) hγ C s, hm]
    · rw [zmodNnrealFinsetDef_14, aux_eq_lem_15214, aux_eq_zero_lem_338 (aux_lem_950 hE hj)
        (aux_lem_21186 D (aux_lem_1379 hE (by omega)) h1 C s)
            (aux_lem_32957 D (aux_lem_1379 hE (by omega)) h1 C s)
        (aux_lem_32957 D (aux_lem_1379 hE (by omega)) h2 C s), integral_lem_23 D
            (aux_lem_1379 hE (by omega)) h1 C s,
        integral_lem_23 D (aux_lem_1379 hE (by omega)) h2 C s, hm]
      obtain ⟨h_step_17208, hQi, -⟩ := (measure_integrable_eq_zero_of_finset_lem C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (measureEnnrealDef p) := hm ▸ AuxNs413.aux_lem_29987 D
      have hsupp : measureEnnrealDef p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ AuxNs413.aux_eq_zero_lem_292 D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases aux_sym_10579 η l μ with h | h <;> simp [h, h_step_17208]
  have hnorm : aux_sym_2804 (aux_sym_312 p C (zmodNnrealDef_20 D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * aux_sym_197 η) +
        ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p := by
    rw [h_step_6774, aux_eq_lem_15214, aux_eq_lem_14871, h_step_34581,
      eq_of_nnreal_lem_359, aux_sym_876, h_step_12765, mul_pow, aux_eq_lem_13275 h hE]
    push_cast; ring
  have h_step_23604 : AuxNs3846 (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zmodNnrealFinsetDef_14, ← aux_lem_15419 D (aux_lem_1379 hE (by omega)) h1 C s h2 (aux_eq_zero_lem_704),
        aux_eq_lem_9733]
      exact aux_lem_21186 D (aux_lem_1379 hE (by omega)) hγ C s
    · exact (aux_eq_lem_716 (aux_lem_950 hE hj) (aux_lem_21186 D (aux_lem_1379 hE (by omega)) h1 C s)
        (aux_lem_32957 D (aux_lem_1379 hE (by omega)) h1 C s)
            (aux_lem_32957 D (aux_lem_1379 hE (by omega)) h2 C s)).2
        (aux_lem_21186 D (aux_lem_1379 hE (by omega)) h2 C s)
  have h_step_23912 : AuxNs3846 (aux_sym_312 p C (zmodNnrealDef_20 D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [h_step_6774, aux_sym_876, aux_sym_4249.aux_sym_6440.aux_sym_9799.eq_of_nnreal_lem_214 h_step_32354 h_step_22589 (h_step_12149 x hx).1, aux_sym_876 x
        (zmodDef_213 D η l j E₁ E₂),
      (h_step_12149 x hx).2, mul_zero, add_zero, aux_sym_876]
    exact h_step_23604 x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (aux_sym_6881 _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (aux_sym_6881 _) heq) h3 hs
    exact ⟨by rw [h_step_6774, aux_sym_7494] at hn; exact hn, aux_sym_7087.aux_sym_3123 h_step_19063
        (aux_lem_1503 h_step_19063 (fun v _ => h_step_1592 v) s) hn h_step_23912 hinv⟩

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
