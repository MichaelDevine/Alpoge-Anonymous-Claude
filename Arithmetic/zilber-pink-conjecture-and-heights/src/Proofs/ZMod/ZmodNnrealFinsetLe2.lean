module
public import Proofs.General.Nnreal47
import Proofs.ZMod.ZmodFinsetCardLe5
import Proofs.Measure.MeasureZmodPrime136

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

private theorem aux_le_lem_8932 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : aux_sym_1797) : 0 ≤ aux_sym_1850 (aux_sym_271 q l) o ∧ aux_sym_1850 (aux_sym_271 q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [aux_sym_1850]; positivity, ?_⟩
  simp only [aux_sym_1850]
  exact_mod_cast ZMod.val_lt _

private theorem aux_le_lem_1405 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : aux_sym_1797) :
    0 ≤ auxDef_3995 H N' o ∧ auxDef_3995 H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := aux_le_lem_8932 hH 0 o
  obtain ⟨h3, h4⟩ := aux_le_lem_8932 hN 1 o
  simp only [auxDef_3995]
  constructor <;> nlinarith

theorem zmod_eq_lem_213 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : aux_sym_1797 → ZMod (H * N'), AuxNs2909 X ∧ aux_sym_1850 X = auxDef_3995 H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : AuxNs2909 (aux_sym_352 (aux_sym_271 H 0) (aux_sym_271 N' 1)) :=
    aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 hH 0, AuxNs325.aux_lem_11655 hN 1, AuxNs325.aux_lem_18645 (by intro h; have h2 := congrArg Prod.snd h; simp [aux_sym_225] at h2)⟩
  have hf : auxDef_10189 (auxDef_3995 H N') (aux_sym_352 (aux_sym_271 H 0) (aux_sym_271 N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [auxDef_3995, aux_sym_1850, h.1, h.2]
  have aux_sym_1515 : ∀ o, ((auxDef_3995 H N' o : ZMod (H * N')).val : ℤ) = auxDef_3995 H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := aux_le_lem_1405 hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (auxDef_3995 H N' o : ZMod (H * N')), ⟨(hU.1.aux_decl_1006 hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : aux_sym_297 (fun o => (auxDef_3995 H N' o : ZMod (H * N')) = c) =
        aux_sym_297 (fun o => ((aux_sym_271 H 0 o).val : ℤ) + (H : ℤ) * ((aux_sym_271 N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine aux_sym_1069.aux_eq_lem_4678 fun o => ?_
      constructor
      · intro h
        have := aux_sym_1515 o
        rw [h] at this
        simp only [auxDef_3995, aux_sym_1850] at this
        omega
      · intro h
        have h' : auxDef_3995 H N' o = (c.val : ℤ) := by simp only [auxDef_3995, aux_sym_1850]; omega
        rw [h']
        simp
    rw [e1, AuxNs325.finset_mem_of_zmod_lem_2 (Z := fun _ => ()) hU (AuxNs325.aux_lem_29309 hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, aux_sym_297 (fun _ : aux_sym_1797 => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact aux_sym_1069.aux_eq_lem_2827 fun _ => h
      · exact aux_sym_1069.aux_eq_zero_lem_86 fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact aux_sym_1515 o

theorem aux_eq_lem_10394 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : auxDef_4947, aux_decl_574 g (auxDef_3995 H N') = (fun o => auxDef_3995 H N' o + (H : ℤ) * auxDef_10829 N' o) ∧
      aux_decl_574 g (auxDef_10829 N') = fun o => -auxDef_10829 N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [auxDef_1269, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [auxDef_1269, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({aux_sym_225 N' 1, aux_sym_225 N' 2} : Finset aux_sym_247), auxDef_1269 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [auxDef_1269, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [auxDef_1269, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : auxDef_4947 := ⟨auxDef_4104 τ, ⟨_, aux_sym_1069.of_finset_lem_79 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : aux_sym_1797), aux_decl_574 g (aux_sym_271 q l) o = ((o (auxDef_1269 τ (aux_sym_225 q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [aux_decl_574, Function.comp, aux_sym_271, g]
    rw [aux_sym_1069.aux_eq_lem_13566]
  have e1 : auxDef_1269 τ (aux_sym_225 N' 1) = aux_sym_225 N' 2 := by
    (simp only [auxDef_1269, aux_sym_225, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : auxDef_1269 τ (aux_sym_225 N' 2) = aux_sym_225 N' 1 := by
    (simp only [auxDef_1269, aux_sym_225, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : auxDef_1269 τ (aux_sym_225 H 0) = aux_sym_225 H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [auxDef_1269, aux_sym_225, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [auxDef_1269, aux_sym_225, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, aux_sym_1850 (aux_sym_271 N' 1) (g.1.symm o) = aux_sym_1850 (aux_sym_271 N' 2) o := by
    intro o
    show ((aux_sym_271 N' 1 (g.1.symm o)).val : ℤ) = ((aux_sym_271 N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show aux_sym_271 N' 1 (g.1.symm o) = aux_decl_574 g (aux_sym_271 N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, aux_sym_1850 (aux_sym_271 N' 2) (g.1.symm o) = aux_sym_1850 (aux_sym_271 N' 1) o := by
    intro o
    show ((aux_sym_271 N' 2 (g.1.symm o)).val : ℤ) = ((aux_sym_271 N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show aux_sym_271 N' 2 (g.1.symm o) = aux_decl_574 g (aux_sym_271 N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, aux_sym_1850 (aux_sym_271 H 0) (g.1.symm o) = aux_sym_1850 (aux_sym_271 H 0) o := by
    intro o
    show ((aux_sym_271 H 0 (g.1.symm o)).val : ℤ) = ((aux_sym_271 H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show aux_sym_271 H 0 (g.1.symm o) = aux_decl_574 g (aux_sym_271 H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [aux_decl_574, Function.comp, auxDef_3995, auxDef_10829]
    rw [h0, h1]
    ring
  · funext o
    simp only [aux_decl_574, Function.comp, auxDef_10829]
    rw [h1, h2]
    ring

theorem zmod_le_lem_15 {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : aux_sym_1797 → ZMod m, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ Indep E₂ (aux_sym_352 (auxDef_3995 H N') E₁) ∧
      aux_sym_297 (fun o => E₁ o ≠ aux_sym_4713 m (auxDef_3995 H N') o) ≤ 2 * m / N' ∧
      aux_sym_297 (fun o => E₂ o ≠ aux_sym_4713 m (auxDef_10829 N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have aux_sym_6804 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have h_step_6656 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) aux_sym_6804]
    have h1 := mul_le_mul_of_nonneg_left h_step_6656 (mul_nonneg hm0 aux_sym_6804.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right aux_sym_6804]
    linarith
  set W : aux_sym_1797 → ZMod H × ZMod N' := aux_sym_352 (aux_sym_271 H 0) (aux_sym_271 N' 1) with h_step_33335
  let h_step_42803 : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : auxDef_3995 H N' = fun o => h_step_42803 (W o) := rfl
  have hW : DependsOn W ((({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1} : Finset aux_sym_247)) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 (AuxNs325.finset_lem_55 H 0) (AuxNs325.finset_lem_55 N' 1)
  have h_step_50197 : DependsOn (auxDef_3995 H N') ((({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1} : Finset aux_sym_247)) : Set aux_sym_247) := by
    rw [hUW]
    exact aux_sym_1069.aux_lem_12682 hW (aux_sym_1069.aux_lem_24822 W h_step_42803)
  set V : aux_sym_1797 → ZMod m := aux_sym_4713 m (auxDef_3995 H N') with h_step_49860
  have h_step_45451 : DependsOn V ((({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1} : Finset aux_sym_247)) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_12682 h_step_50197 (aux_sym_1069.aux_lem_24822 (auxDef_3995 H N') (fun z : ℤ => (z : ZMod m)))
  have h_step_25688 : Loc V := ⟨_, h_step_45451⟩
  obtain ⟨X, hX, h_step_36681⟩ := zmod_eq_lem_213 hH hN (H := H) (N' := N')
  have h_step_18364 : Indep X (fun _ => ()) := AuxNs325.aux_lem_29309 hX.1
  obtain ⟨E₀, h_step_35869, h_step_8944, h_step_24605⟩ := AuxNs325.aux_lem_8555 (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX h_step_18364
  have h_step_5947 : aux_sym_297 (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (AuxNs325.aux_eq_lem_4678 fun o => ?_)) (le_trans h_step_24605 hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [h_step_49860]
      simp only [aux_sym_4713]
      rw [← h_step_36681]
      simp only [aux_sym_1850, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, h_step_20940, -, h_step_55347, h_step_32138⟩ :=
    AuxNs325.finset_le_lem_22 (Z := fun _ : aux_sym_1797 => ()) h_step_25688 h_step_35869 h_step_8944 ({aux_sym_225 N' 2} : Finset aux_sym_247)
  have hconst : DependsOn (fun _ : aux_sym_1797 => ()) (((∅ : Finset aux_sym_247)) : Set aux_sym_247) := fun _ _ _ => rfl
  have h_step_32518 : DependsOn E₁ (((∅ ∪ ({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1}) ∪ U₁ : Finset aux_sym_247)) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_12682
      (aux_sym_1069.aux_lem_1273 (aux_sym_1069.aux_lem_1273 hconst h_step_45451) (aux_sym_1069.of_finset_lem_354 U₁))
      h_step_32138
  have h_step_45450 : DependsOn (aux_sym_352 (aux_sym_352 (auxDef_3995 H N') E₁) (aux_sym_271 N' 1))
      ((((({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1}) ∪ (∅ ∪ ({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1}) ∪ U₁)) ∪ {aux_sym_225 N' 1} : Finset aux_sym_247)) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 (aux_sym_1069.aux_lem_1273 h_step_50197 h_step_32518) (AuxNs325.finset_lem_55 N' 1)
  have h_step_41701 : aux_sym_225 N' 2 ≠ aux_sym_225 H 0 := by
    intro h; have := congrArg Prod.snd h; simp [aux_sym_225] at this
  have h21 : aux_sym_225 N' 2 ≠ aux_sym_225 N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [aux_sym_225] at this
  have h2U : aux_sym_225 N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({aux_sym_225 N' 2} : Finset aux_sym_247)
      ((({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1}) ∪ (∅ ∪ ({aux_sym_225 H 0} ∪ {aux_sym_225 N' 1}) ∪ U₁)) ∪ {aux_sym_225 N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨h_step_41701, h21⟩, ⟨h_step_41701, h21⟩, h2U⟩, h21⟩
  have hind : Indep (aux_sym_271 N' 2) (aux_sym_352 (aux_sym_352 (auxDef_3995 H N') E₁) (aux_sym_271 N' 1)) :=
    of_finset_lem_76 (AuxNs325.finset_lem_55 N' 2) h_step_45450 hdis
  obtain ⟨E', h_step_42058, h_step_29075, h_step_46314⟩ := AuxNs325.aux_lem_8555 (m := m) hmN (AuxNs325.aux_lem_11655 hN 2) hind
  obtain ⟨h_step_17275, h_step_460⟩ := Indep.aux_sym_4519 h_step_42058 h_step_29075 (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, aux_sym_3104.2 ⟨h_step_20940, h_step_17275, (AuxNs325.aux_lem_22720 h_step_460 (aux_sym_1069.aux_sym_10186 _ _)).symm.mono
    (aux_sym_1069.aux_sym_2975 _ _) (aux_sym_1069.aux_lem_22342 _)⟩,
    AuxNs325.aux_lem_22720 h_step_460 (aux_sym_1069.aux_sym_10186 _ _), le_trans h_step_55347 h_step_5947, ?_⟩
  refine le_trans (AuxNs325.aux_le_lem_3747 fun o h => ?_) (le_trans h_step_46314 hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, aux_sym_4713, auxDef_10829, aux_sym_1850, h']
  push_cast
  rfl

end aux_sym_9833
