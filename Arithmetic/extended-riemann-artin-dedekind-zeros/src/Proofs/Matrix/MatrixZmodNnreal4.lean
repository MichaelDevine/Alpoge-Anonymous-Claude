module

public import Proofs.ZMod.ZmodNnreal11

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs3105

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

section Blocks

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  [DecidableEq h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ)


variable {w : aux_sym_9833.AuxNs1686}

def zmodDef_284 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, AuxStruct302 w (ZMod (Q α))) : ∀ β, AuxStruct302 w (aux_sym_788 e Q β)
  | .inl π => AuxStruct302.aux_decl_151 fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem finset_eq_lem_16 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) :
    (aux_decl_1011 F).Y X = aux_sym_4518 Finset.univ fun i => (F i).Y X := by
  unfold aux_decl_1011 aux_sym_4518
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq h_step_43816] in
theorem sum_lem_23 {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ h_step_43816, Sum.elim (fun π => ∑ α₂ : aux_sym_476, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem eq_of_zmod_lem_254 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, AuxStruct302 w (ZMod (Q α))) (X : aux_sym_1797 → Box Q)
    (hX : AuxNs2909 X) : (AuxStruct302.aux_decl_151 F).Y X = (AuxStruct302.aux_decl_151 (zmodDef_284 e F)).Y fun o => aux_sym_175 e Q (X o) := by
  have hU := (aux_iff_lem_1763 (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨aux_lem_17726 ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have aux_sym_6589 : ∀ β, (zmodDef_284 e F β).Y (fun o => aux_sym_175 e Q (X o) β) =
      Sum.elim (fun π => aux_sym_4518 Finset.univ fun α₂ : aux_sym_476 => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show aux_sym_4518 Finset.univ (fun α => (F α).Y fun o => X o α) =
    aux_sym_4518 Finset.univ fun β => (zmodDef_284 e F β).Y fun o => aux_sym_175 e Q (X o) β
  rw [funext aux_sym_6589]
  refine hK.eq_of_finset_sum_lem_3 (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact aux_sym_9833.mem_of_finset_lem_69 hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [sum_lem_23 e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (aux_sym_4366.sum_eq_lem_800 hK hz fun α₂ _ => hmem _).symm
    · rfl

def aux_sym_3353 (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) : ZMod (e.aux_sym_4055 a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.aux_sym_4055 a Q (e.up π)))

def zmodDef_277 {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem aux_lem_5656 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : AuxNs234 f) (g : Δ ≃ Δ') : AuxNs234 (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem aux_lem_11237 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.aux_sym_4055 a Q α)] (π : Pl) :
    AuxNs234 (aux_sym_3353 e a Q π) := by
  have h : aux_sym_3353 e a Q π = zmodDef_277 (aux_lem_30062 e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact aux_lem_5656 (aux_lem_12811 _) _

def zmodDef_96 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q)
    (J' : ∀ α, AuxStruct302 w (ZMod (e.aux_sym_4055 a Q α))) (h_step_42737 : ∀ π, AuxStruct302 w (ZMod (Q (e.lo π)))) : ∀ β, AuxStruct302 w (zmodDef_230 e a Q β)
  | .inl π => add (aux_sym_254 (aux_sym_3353 e a Q π) (aux_lem_11237 e a Q π) (J' (e.up π)))
      (aux_sym_254 (e₂.zmodDef_274 a) (e₂.aux_lem_32640 (aux_lem_10690 e ha π)) (h_step_42737 π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] [DecidableEq h_step_43816] in
theorem zmod_eq_lem_201 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] [DecidableEq h_step_43816] in
theorem zmod_eq_lem_21 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem aux_eq_lem_15138 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (π : Pl) (x : Box (e.aux_sym_4055 a Q)) :
    aux_sym_3353 e a Q π (zmodDef_241 e a Q x (.inl π)) = x (e.up π) :=
  zmod_eq_lem_201 (aux_lem_30062 e Q a π (.inl ((), 0))) (x (e.up π))

theorem aux_eq_lem_16053 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (π : Pl)
    (x : Box (e.aux_sym_4055 a Q)) :
    e₂.zmodDef_274 a (zmodDef_241 e a Q x (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) = zmodDef_76 e a π x := by
  have h1 : ((zmodDef_241 e a Q x (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    zmod_eq_lem_21 (aux_lem_30062 e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((zmodDef_241 e a Q x (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    zmod_eq_lem_21 (aux_lem_30062 e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.auxDef_2378 a (zmodDef_241 e a Q x (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) () = e.auxDef_2378 a x π := by
    simp only [aux_sym_6449.auxDef_2378, h1, h2]
  show ((e₂.auxDef_2378 a (zmodDef_241 e a Q x (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem eq_of_zmod_lem_112 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q)
    (J' : ∀ α, AuxStruct302 w (ZMod (e.aux_sym_4055 a Q α))) (h_step_42737 : ∀ π, AuxStruct302 w (ZMod (Q (e.lo π)))) (X' : aux_sym_1797 → Box (e.aux_sym_4055 a Q))
    (hX' : AuxNs2909 X') : (aux_sym_7421 e ha J' h_step_42737).Y X' = (AuxStruct302.aux_decl_151 (zmodDef_96 e ha J' h_step_42737)).Y fun o => zmodDef_241 e a Q (X' o) := by
  have hW : AuxNs2909 fun o => zmodDef_241 e a Q (X' o) := aux_lem_24513 (aux_sym_1256.aux_lem_18682 (zmodDef_122 e a Q)) X' hX'
  have hU := (aux_iff_lem_1763 (E := fun β o => zmodDef_241 e a Q (X' o) β)).mp hW
  set x : Pl ⊕ h_step_43816 → w.A.M.F := fun β => (zmodDef_96 e ha J' h_step_42737 β).Y fun o => zmodDef_241 e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hU.2 (x := x)
    fun β => ⟨aux_lem_17726 ((zmodDef_96 e ha J' h_step_42737 β).mean _ (hU.1 β)), (zmodDef_96 e ha J' h_step_42737 β).fix _ (hU.1 β)⟩
  have aux_sym_7039 : ∀ π, (add (aux_sym_254 (proj (e.up π)) (aux_lem_12811 _) (J' (e.up π)))
      (aux_sym_254 (zmodDef_76 e a π) (aux_lem_18844 e ha π) (h_step_42737 π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (h_step_42737 π).Y (fun o => zmodDef_76 e a π (X' o)) =
      (J' (e.up π)).Y (fun o => aux_sym_3353 e a Q π (zmodDef_241 e a Q (X' o) (.inl π))) ⊞₂
        (h_step_42737 π).Y (fun o => e₂.zmodDef_274 a (zmodDef_241 e a Q (X' o) (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))))
    simp only [aux_eq_lem_15138, aux_eq_lem_16053]
  have hA : aux_sym_4518 Finset.univ (fun π => x (.inl π)) ∈ K := aux_sym_9833.mem_of_finset_lem_69 hK _ fun π _ => hmem _
  have hB : aux_sym_4518 Finset.univ (fun i => x (.inr i)) ∈ K := aux_sym_9833.mem_of_finset_lem_69 hK _ fun i _ => hmem _
  have h2 := aux_sym_1256.finset_eq_lem_70 ![aux_sym_4518 Finset.univ (fun π => x (.inl π)), aux_sym_4518 Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (aux_sym_7421 e ha J' h_step_42737).Y X'
      = aux_sym_4518 Finset.univ (fun π => x (.inl π)) ⊞₂ aux_sym_4518 Finset.univ (fun i => x (.inr i)) := by
        show (aux_decl_1011 _).Y X' ⊞₂ (aux_decl_1011 _).Y X' = _
        rw [finset_eq_lem_16, finset_eq_lem_16]
        congr 1
        · congr 1
          funext π
          exact aux_sym_7039 π
    _ = aux_sym_4518 Finset.univ x := by
        rw [← h2]
        refine hK.eq_of_finset_sum_lem_3 ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [aux_sym_4366.sum_eq_lem_800 hK hz fun π _ => hmem _, aux_sym_4366.sum_eq_lem_800 hK hz fun i _ => hmem _]


end Blocks

end aux_sym_10207.AuxNs3105
