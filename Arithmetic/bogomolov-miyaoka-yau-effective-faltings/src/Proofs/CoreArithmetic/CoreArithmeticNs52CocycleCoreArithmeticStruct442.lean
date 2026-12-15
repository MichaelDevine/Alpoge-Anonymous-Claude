import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

noncomputable section

open Filter Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open _root_.Arithmetic2.MilnorWood.Order

section h_step_hyp_20136

variable {d : ℕ}

private abbrev CoreArithmeticStruct442 (d j : ℕ) : Type := {l : List (Fin d) // PolynomialRingsNs6 l ∧ l.length ≤ j}

private lemma core_arithmetic_eq_lem_15740 (d j : ℕ) : Finite (CoreArithmeticStruct442 d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | PolynomialRingsNs6 l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def IsCoreArithmeticLePred338 (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma core_arithmetic_le_lem_5660 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : PolynomialRingsNs6 l ∧ l.length ≤ j) :
    PolynomialRingsNs6 (IsCoreArithmeticLePred338 j i l) ∧ (IsCoreArithmeticLePred338 j i l).length ≤ j := by
  unfold IsCoreArithmeticLePred338
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy h_lt_hyp_560
    subst h_lt_hyp_560
    exact h1 hy
  · exact h

private lemma core_arithmetic_eq_lem_21728 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : PolynomialRingsNs6 l ∧ l.length ≤ j) :
    IsCoreArithmeticLePred338 j i (IsCoreArithmeticLePred338 j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [IsCoreArithmeticLePred338, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [IsCoreArithmeticLePred338, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [IsCoreArithmeticLePred338, ha, hj]

private def coreArithmeticDef_2658 (j : ℕ) (i : Fin d) : Perm (CoreArithmeticStruct442 d j) :=
  Function.Involutive.toPerm (fun l => ⟨IsCoreArithmeticLePred338 j i l.1, core_arithmetic_le_lem_5660 i l.2⟩)
    fun l => Subtype.ext (core_arithmetic_eq_lem_21728 i l.2)

private def coreArithmeticDef_1820 (d j : ℕ) : Order.CoreArithmeticNs212 d →* Perm (CoreArithmeticStruct442 d j) :=
  PresentedGroup.toGroup (f := coreArithmeticDef_2658 j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [coreArithmeticDef_2658]
    exact Subtype.ext (core_arithmetic_eq_lem_21728 i l.2))

private lemma core_arithmetic_eq_lem_22330 (j : ℕ) (i : Fin d) : coreArithmeticDef_1820 d j (gen i) = coreArithmeticDef_2658 j i :=
  PresentedGroup.toGroup.of _

private lemma matrix_linear_prop_lem_332 (a : Fin d) (w : List (Fin d)) : abs_sum_exists_of_deg_lem (a :: w) = gen a * abs_sum_exists_of_deg_lem w := by
  simp [abs_sum_exists_of_deg_lem]

private def IsAbsLePred16 (d j : ℕ) : CoreArithmeticStruct442 d j := ⟨[], by simp [PolynomialRingsNs6], by simp⟩

private lemma core_arithmetic_lt_of_abs_lem_2 {j : ℕ} :
    ∀ w : List (Fin d), PolynomialRingsNs6 w → w.length ≤ j → (coreArithmeticDef_1820 d j (abs_sum_exists_of_deg_lem w) (IsAbsLePred16 d j)).1 = w
  | [], _, _ => by simp [abs_sum_exists_of_deg_lem, IsAbsLePred16]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := core_arithmetic_lt_of_abs_lem_2 w hw.tail hlen.le
    rw [matrix_linear_prop_lem_332, map_mul, Perm.mul_apply, core_arithmetic_eq_lem_22330]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [coreArithmeticDef_2658, Function.Involutive.coe_toPerm, IsCoreArithmeticLePred338, ih]
    simp [hhead, hlen]

private lemma core_arithmetic_eq_lem_24522 (submodule_le_lem_172 : DyadicSignedPlaquetteExpansion) {x : Order.CoreArithmeticNs212 d}
    (hx : ∀ j, coreArithmeticDef_1820 d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := submodule_le_lem_172 d x
  have h := core_arithmetic_lt_of_abs_lem_2 w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end h_step_hyp_20136

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def IsAbsMemPred34 (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.CoreArithmeticNs212 d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (combinatoricsGraphDef_16 ε v g) h) ∧ ∀ v g h, derivDef_8 ε v g = derivDef_8 ε v h → c v g = c v h}

private lemma core_arithmetic_mem_lem_226 [Fintype V] (carry : IsPrimeEqPred8) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hψ : CoreArithmeticNs3616 ψ ε ε) {c : V → Order.CoreArithmeticNs212 (d + 2) → Perm L} (hc : c ∈ IsAbsMemPred34 ε L) :
    (fun v g => c v (ψ g)) ∈ IsAbsMemPred34 ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma core_arithmetic_eq_lem_2524 [Fintype V] (val_fld_4346 : IsCombinatoricsGraphMemPred) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.CoreArithmeticNs212 (d + 2) → Perm L} (hc : c ∈ IsAbsMemPred34 ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (val_fld_4346 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma core_arithmetic_eq_of_abs_lem_24 [Fintype V] (val_fld_4346 : IsCombinatoricsGraphMemPred) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.CoreArithmeticNs212 (d + 2) → Perm L} (hc : c ∈ IsAbsMemPred34 ε L) (hc' : c' ∈ IsAbsMemPred34 ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (abs_sum_exists_of_deg_lem l) = c' v (abs_sum_exists_of_deg_lem l)
  | [], v => by
    rw [show abs_sum_exists_of_deg_lem ([] : List (Fin (d + 2))) = 1 by simp [abs_sum_exists_of_deg_lem], core_arithmetic_eq_lem_2524 val_fld_4346 hc, core_arithmetic_eq_lem_2524 val_fld_4346 hc']
  | i :: l, v => by rw [matrix_linear_prop_lem_332, hc.1, hc'.1, h, core_arithmetic_eq_of_abs_lem_24 val_fld_4346 hc hc' h l]

private lemma core_arithmetic_finite_lem_6 [Fintype V] (submodule_le_lem_172 : DyadicSignedPlaquetteExpansion) (val_fld_4346 : IsCombinatoricsGraphMemPred) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (IsAbsMemPred34 ε L) := by
  refine Finite.of_injective (fun c : IsAbsMemPred34 ε L => fun v i => c.1 v (gen i)) fun c c' h_step_hyp_39990 => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := submodule_le_lem_172 (d + 2) g
  exact core_arithmetic_eq_of_abs_lem_24 val_fld_4346 c.2 c'.2 (fun v i => congrFun (congrFun h_step_hyp_39990 v) i) l v

private def coreArithmeticDef_332 [Fintype V] (carry : IsPrimeEqPred8) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.CoreArithmeticNs212 (d + 2)))) (hH : ∀ φ ∈ H, CoreArithmeticNs3616 φ ε ε) (L : Type) :
    H →* Perm (IsAbsMemPred34 ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), core_arithmetic_mem_lem_226 carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), core_arithmetic_mem_lem_226 carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem core_arithmetic_eq_lem_11842 : IsCoreArithmeticEqPred1460 := by
  intro submodule_le_lem_172 val_fld_4346 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (coreArithmeticDef_332 carry ε H hH (CoreArithmeticStruct442 (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := core_arithmetic_eq_lem_15740 (d + 2) j
    have := core_arithmetic_finite_lem_6 submodule_le_lem_172 val_fld_4346 ε (CoreArithmeticStruct442 (d + 2) j)
    exact ⟨(coreArithmeticDef_332 carry ε H hH (CoreArithmeticStruct442 (d + 2) j)).normal_ker,
      inferInstanceAs (coreArithmeticDef_332 carry ε H hH (CoreArithmeticStruct442 (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have h_card_exists_hyp : ∀ j, (fun v g => coreArithmeticDef_1820 (d + 2) j (derivDef_8 ε v g)) ∈ IsAbsMemPred34 ε (CoreArithmeticStruct442 (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((val_fld_4346 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, coreArithmeticDef_1820 (d + 2) j (derivDef_8 ε v g) = coreArithmeticDef_1820 (d + 2) j (derivDef_8 ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : IsAbsMemPred34 ε (CoreArithmeticStruct442 (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, h_card_exists_hyp j⟩)
      simpa [coreArithmeticDef_332, MulAut.inv_apply_self] using this
    have h1 := core_arithmetic_eq_lem_24522 submodule_le_lem_172 (x := (derivDef_8 ε v (φ.1 g))⁻¹ * derivDef_8 ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end Arithmetic2.MilnorWood.CoreArithmeticNs52
