module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Metric.DistNnrealFinsetEq5
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs3105

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

abbrev aux_sym_476 : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : aux_sym_6449 Unit Empty aux_sym_476 := Equiv.refl _

section Blocks

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816]
  [DecidableEq h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ)

def inj (π : Pl) (α : aux_sym_476) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ h_step_43816)) (fun x : Empty => x.elim) α)

abbrev aux_sym_4014 (Q : σ → ℕ) (π : Pl) : aux_sym_476 → ℕ := fun α => Q (inj e π α)

theorem aux_lem_30062 (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : aux_sym_476) :
    e.aux_sym_4055 a Q (inj e π α) = e₂.aux_sym_4055 a (aux_sym_4014 e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [aux_sym_6449.aux_sym_4055, inj, e₂, aux_sym_4014]
  · exact x.elim

instance h_step_2883 (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.aux_sym_4055 a Q α)] (π : Pl) (α : aux_sym_476) :
    NeZero (e₂.aux_sym_4055 a (aux_sym_4014 e Q π) α) :=
  ⟨by rw [← aux_lem_30062]; exact NeZero.ne _⟩

def aux_sym_788 (Q : σ → ℕ) : Pl ⊕ h_step_43816 → Type :=
  Sum.elim (fun π => Box (aux_sym_4014 e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def zmodDef_230 (a : ℕ) (Q : σ → ℕ) : Pl ⊕ h_step_43816 → Type :=
  Sum.elim (fun π => Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) (fun i => ZMod (e.aux_sym_4055 a Q (e (Sum.inr i))))

instance h_step_224 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (aux_sym_788 e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance h_step_5692 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.aux_sym_4055 a Q α)] : ∀ β, Fintype (zmodDef_230 e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def aux_sym_175 (Q : σ → ℕ) (X : Box Q) : ∀ β, aux_sym_788 e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def zmodDef_90 (Q : σ → ℕ) (Z : ∀ β, aux_sym_788 e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (aux_sym_4014 e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def zmodDef_12 (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, aux_sym_788 e Q β where
  toFun := aux_sym_175 e Q
  invFun := zmodDef_90 e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [zmodDef_90, aux_sym_175, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [zmodDef_90, aux_sym_175, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [zmodDef_90, aux_sym_175, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [zmodDef_90, aux_sym_175, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem zmod_eq_lem_250 {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def zmodDef_241 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.aux_sym_4055 a Q)) : ∀ β, zmodDef_230 e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.aux_sym_4055 a (aux_sym_4014 e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def zmodDef_84 (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, zmodDef_230 e a Q β) : Box (e.aux_sym_4055 a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) (.inl ((), i))).val : ZMod (e.aux_sym_4055 a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.aux_sym_4055 a Q (e (Sum.inr i)))).val : ZMod (e.aux_sym_4055 a Q α))

def zmodDef_122 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.aux_sym_4055 a Q α)] : Box (e.aux_sym_4055 a Q) ≃ ∀ β, zmodDef_230 e a Q β where
  toFun := zmodDef_241 e a Q
  invFun := zmodDef_84 e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [zmodDef_84, zmodDef_241, Equiv.symm_apply_apply]
      rw [zmod_eq_lem_250 (aux_lem_30062 e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [zmodDef_84, zmodDef_241, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := zmod_eq_lem_250 (aux_lem_30062 e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.aux_sym_4055 a (aux_sym_4014 e Q π) (Sum.inl ((), i))))
        show ((zmodDef_84 e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.aux_sym_4055 a (aux_sym_4014 e Q π) (Sum.inl ((), i)))) = _
        simp only [zmodDef_84, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [zmodDef_84, zmodDef_241, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.aux_sym_4055 a Q (e (Sum.inr i))))

theorem aux_lem_10690 {Q : σ → ℕ} {a : ℕ} (ha : e.AuxNs1035 a Q) (π : Pl) : e₂.AuxNs1035 a (aux_sym_4014 e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem aux_eq_lem_10787 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    aux_sym_175 e Q (e.aux_sym_4519 v X) (.inl π) = e₂.aux_sym_4519 v (aux_sym_175 e Q X (.inl π) : Box (aux_sym_4014 e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.zmodDef_7 v X (e (Sum.inl (π, i))) = e₂.zmodDef_7 v (aux_sym_175 e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [aux_sym_6449.zmodDef_7, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem aux_eq_lem_1173 (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : h_step_43816) :
    aux_sym_175 e Q (e.aux_sym_4519 v X) (.inr i) = aux_sym_175 e Q X (.inr i) := by
  show e.zmodDef_7 v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [aux_sym_6449.zmodDef_7, Equiv.symm_apply_apply]

theorem aux_eq_lem_1012 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.aux_sym_4055 a Q)) (π : Pl) (α : aux_sym_476) :
    ((zmodDef_241 e a Q X' (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) α).val = (X' (inj e π α)).val :=
  zmod_eq_lem_250 (aux_lem_30062 e Q a π α) _

theorem aux_eq_lem_13475 (a : ℕ) (Q : σ → ℕ) (X' : Box (e.aux_sym_4055 a Q)) (π : Pl) :
    e₂.auxDef_2378 a (zmodDef_241 e a Q X' (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) () = e.auxDef_2378 a X' π := by
  unfold aux_sym_6449.auxDef_2378
  rw [aux_eq_lem_1012, aux_eq_lem_1012]
  rfl

theorem aux_eq_lem_16597 (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.aux_sym_4055 a Q)) (π : Pl) :
    e₂.auxDef_11200 a wi (zmodDef_241 e a Q X' (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) () = e.auxDef_11200 a wi X' π := by
  unfold aux_sym_6449.auxDef_11200
  rw [aux_eq_lem_13475, aux_eq_lem_1012, aux_eq_lem_1012]
  rfl

theorem aux_eq_lem_12604 (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.aux_sym_4055 a Q)) (π : Pl) :
    aux_sym_175 e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (zmodDef_241 e a Q X' (.inl π) : Box (e₂.aux_sym_4055 a (aux_sym_4014 e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (zmodDef_241 e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [aux_sym_6449.ex, Equiv.symm_apply_apply, hs]
    rw [aux_eq_lem_16597, aux_eq_lem_13475]
    rfl
  · exact x.elim

theorem zmod_lem_104 (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.aux_sym_4055 a Q)) (i : h_step_43816) :
    aux_sym_175 e Q (e.ex a wi X') (.inr i) =
      (((zmodDef_241 e a Q X' (.inr i) : ZMod (e.aux_sym_4055 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [aux_sym_6449.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end aux_sym_10207.AuxNs3105
