import Proofs.WittVector.WittZmodFilter

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2604

variable {p : ℕ}

def auxDef_8029 : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem aux_eq_zero_lem_1161 : auxDef_8029 false = 0 := rfl

@[simp] theorem aux_eq_lem_5827 : auxDef_8029 true = 1 := rfl

theorem aux_eq_lem_200 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • aux_sym_253 (auxDef_8029 k) : aux_sym_7019 p m) = aux_sym_253 (auxDef_8029 l) := by
  cases l <;> simp

theorem sum_lem_78 {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => aux_sym_4243 ι (aux_sym_253 (auxDef_8029 k) : aux_sym_7019 p m)) l
      (aux_sym_4243 ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • aux_sym_253 (auxDef_8029 k) : aux_sym_7019 p m)) =
      zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [zmodDef_166, Function.update]

theorem aux_lem_24697 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) := by
  have h := (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) 2).comp
    (aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodDef_166, aux_sym_1256.aux_sym_53, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem eq_of_nnreal_lem_246 (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : aux_sym_7019 p m}
    (hu : auxDef_11798 u) : S.aux_sym_10683 γ lam ι (aux_sym_251 u) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι u) := by
  rw [show aux_sym_251 u = aux_decl_292 u (m + 1) from (aux_eq_lem_2083 u).symm, S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 hγ hu le_rfl]

end AuxNs2604

open AuxNs2604 in
theorem aux_lem_17958 : AuxNs2604 := by
  intro h_step_29546 hz p _ _ W _ D S U lam m hU hI ok o ho ξ aux_sym_444 ι aux_sym_10208 hξ h_step_26704 h_step_23599 h_step_32633 hunif
  classical
  have aux_sym_8036 : ∀ a b, aux_sym_6593 p a ι 1 ≠ aux_sym_6593 p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)
  have h_step_37252 : aux_sym_1256.AuxNs2909 aux_sym_10208 := by
    have := (aux_sym_1256.aux_iff_lem_1763.1 hunif).1 false
    convert this using 1
    funext ω
    simp [zmodDef_166]
  obtain ⟨I, hI1, h_step_6395⟩ := h_step_32633
  obtain ⟨h, h_step_55918, hh⟩ := aux_sym_1256.conj (Z := aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) (Z' := aux_sym_10208) (I := insert (aux_sym_6593 p m ι 0) I)
    (of_finset_lem_47 (Finset.mem_insert_self _ _)) (h_step_6395.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (aux_sym_1256.aux_sym_1069.aux_lem_22646 (aux_lem_10788 aux_lem_29658) h_step_37252)
  have aux_sym_1538 : Disjoint ({aux_sym_6593 p m ι 1} : Finset aux_sym_247) (insert (aux_sym_6593 p m ι 0) I) := by
    simp [hI1, aux_sym_8036]
  have hX : aux_sym_1256.aux_decl_574 h X = X :=
    aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 aux_sym_1538.symm (of_finset_lem_47 (Finset.mem_singleton_self _))
  obtain ⟨N, hN, aux_sym_10764, hdn⟩ := hξ.1.2 ι auxDef_8029 true (fun k => if k = true then 1 else 0) (by simp)
  rw [sum_lem_78] at hN
  have hM := h_step_29546 p W (m + 1) (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ _ true N h (aux_lem_24697 ι)
    (fun a => (S.aux_sym_9699 ok.pf ok.le).aux_sym_2144 _ a h (aux_lem_24697 ι)) (fun w a hw => hξ.2.aux_sym_2144 _ w a h (aux_lem_24697 ι) hw) hN
  have heq : (fun α => aux_sym_1256.aux_decl_574 h (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p m)) X 0 α)) = zmodDef_166 aux_sym_10208 X 0 := by
    funext b ω
    cases b
    · simpa [zmodDef_166] using congrFun hh ω
    · simpa [zmodDef_166] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨AuxNs5727.map (W.fld_1840 h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [aux_sym_10764, aux_eq_lem_200, aux_eq_lem_5827, eq_of_nnreal_lem_246 S ok.pf lam ι aux_lem_29658,
      (S.aux_sym_10068 ok.pf le_rfl).eqv h _ (aux_lem_10788 aux_lem_29658)]
    exact congrArg _ hX
  · change h • N.aux_sym_9054 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_step_55918 aux_sym_1538
  have h_step_43590 : aux_sym_1256.AuxNs2909 fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (X ω) := by
    have := (aux_sym_1256.aux_iff_lem_1763.1 (of_zmod_lem_24 hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [zmodDef_166] using this
  obtain ⟨h', h_step_5036, hh'⟩ := aux_sym_1256.conj (Z := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) (Z' := fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (X ω))
    (I := {aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1}) (of_finset_lem_47 (by simp))
    (fun x y hxy => congrArg (aux_sym_1256.aux_sym_27 p (o + 1)) (of_finset_lem_47 (I := {aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1}) (by simp) hxy))
    (aux_sym_1256.aux_sym_1069.aux_lem_22646 (aux_lem_10788 aux_lem_29658) h_step_43590)
  have aux_sym_5488 : Disjoint ({aux_sym_6593 p o ι 0} : Finset aux_sym_247) {aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1} := by
    simp [fun a b => (aux_sym_8036 a b).symm]
  have h_step_4308 : aux_sym_1256.aux_decl_574 h' (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) :=
    aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_5036 aux_sym_5488.symm (of_finset_lem_47 (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_step_46294, h_step_40595⟩ := h_step_26704.1.2 ι auxDef_8029 false (fun k => if k = false then 1 else 0) (by simp)
  rw [sum_lem_78] at hN'
  have hM' := h_step_29546 p W (o + 1) (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) aux_sym_444 _ false N' h' (aux_lem_24697 ι)
    (fun a => (S.aux_sym_9699 ok.pf ok.le).aux_sym_2144 _ a h' (aux_lem_24697 ι))
    (fun w a hw => h_step_26704.2.aux_sym_2144 _ w a h' (aux_lem_24697 ι) hw) hN'
  have heq' : (fun α => aux_sym_1256.aux_decl_574 h' (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 α)) =
      fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 X 0 b ω) := by
    funext b ω
    cases b
    · simpa [zmodDef_166] using (congrFun h_step_4308 ω).trans (congrFun h_step_23599 ω).symm
    · simpa [zmodDef_166] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨AuxNs5727.map (W.fld_1840 h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_step_46294, aux_eq_lem_200, aux_eq_zero_lem_1161, eq_of_nnreal_lem_246 S ok.pf lam ι aux_lem_29658,
      (S.aux_sym_10068 ok.pf le_rfl).eqv h' _ (aux_lem_10788 aux_lem_29658), h_step_4308]
  · change h' • N'.aux_sym_9054 = _
    rw [h_step_40595]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_step_5036 aux_sym_5488

end aux_sym_5167.aux_sym_10058.AuxNs4129
