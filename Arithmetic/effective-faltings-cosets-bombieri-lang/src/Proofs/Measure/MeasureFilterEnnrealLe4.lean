module

public import Proofs.Measure.MeasureFilterEnnrealLe3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

theorem i_inf_le_lem {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (aux_sym_6589 : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [aux_sym_7861.i_inf_eq_lem_11 aux_sym_6589.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, aux_sym_7861.i_inf_eq_lem_11 hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (aux_sym_6589 (le_max_left c d)) (hu (le_max_right c d))

theorem i_inf_le_of_finset_lem {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (i_inf_le_lem (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure AuxNs896 (x : aux_sym_6440 L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem aux_lem_16527 {x : aux_sym_6440 L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), AuxNs896 x β := by
  obtain ⟨n, β, strict, top, step⟩ := i_sup_le_lem_24 hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem AuxNs896.aux_decl_417 {x : aux_sym_6440 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : AuxNs896 x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem AuxNs896.finset_i_sup_lem {x : aux_sym_6440 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : AuxNs896 x β) (y : aux_sym_6440 L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem i_inf_le_lem_2 (y : aux_sym_6440 L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem i_sup_eq_lem_45 {x : aux_sym_6440 L} (hx : (range x.step).Finite) (y : aux_sym_6440 L) (c : ℝ) :
    (aux_sym_39 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := aux_lem_16527 hx
  rw [aux_eq_lem_6176]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.finset_i_sup_lem]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (i_inf_le_of_finset_lem (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (i_inf_le_lem_2 y c (β i))

theorem aux_mem_lem_1750 {S : Sublattice L} {x y : aux_sym_6440 L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (aux_sym_39 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := aux_lem_16527 hx
  obtain ⟨a, ha⟩ := h.aux_decl_417
  rw [i_sup_eq_lem_45 hx, h.finset_i_sup_lem]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem aux_eq_lem_129 (x y : aux_sym_6440 L) : aux_sym_39 x y = aux_sym_39 y x := by
  have aux_sym_8482 : ∀ (x y : aux_sym_6440 L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [aux_eq_lem_6176, (aux_sym_8482 x y _).antisymm (aux_sym_8482 y x _)]

end aux_sym_4249.aux_sym_6440.AuxNs4192
