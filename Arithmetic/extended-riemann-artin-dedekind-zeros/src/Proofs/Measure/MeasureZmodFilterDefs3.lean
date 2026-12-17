module

public import Proofs.Measure.MeasureZmodFilter37
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

structure aux_sym_6649 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) : Prop where
  aux_sym_7415 : AuxNs1240 c sc g
  aux_sym_7269 : (g.β * sc.T) ^ c ≤ sc.G
  fld_1990 : sc.G ^ c ≤ sc.ω.Λ
  aux_sym_4140 : aux_sym_7357.auxDef_12108 sc

def finsetDef_78 {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (AuxStruct196 κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev aux_sym_2880 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : AuxStruct196 κ m, ZMod (Q α.2)

def AuxNs3837 {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def aux_decl_229 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : aux_sym_2880 (κ := κ) Q) : aux_sym_2880 (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem aux_bijective_lem_53 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (aux_decl_229 (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : aux_sym_2880 (κ := κ) Q) (α : AuxStruct196 κ m), (∀ β : AuxStruct196 κ m, α.2 < β.2 → B β = B' β) →
      aux_decl_229 a B α - B α = aux_decl_229 a B' α - B' α := by
    intro B B' α h
    simp only [aux_decl_229, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (aux_decl_229 (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : AuxStruct196 κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (aux_decl_229 (κ := κ) (Q := Q) a) := by
    intro C
    let T : aux_sym_2880 (κ := κ) Q → aux_sym_2880 (κ := κ) Q := fun B α => C α - (aux_decl_229 a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : AuxStruct196 κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : aux_sym_2880 (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (aux_decl_229 a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def zmodDef_267 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : aux_sym_2880 (κ := κ) Q) : ∀ α : AuxStruct196 κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem aux_bijective_lem_32 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (zmodDef_267 (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : AuxStruct196 κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem aux_lem_11283 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    AuxNs234 f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : aux_sym_9833.AuxNs1686}

def nnrealDef_22 {sc : AuxStruct286} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.AuxNs3805 sc (Q i) a) : AuxNs269 → AuxStruct302 w (aux_sym_2880 (κ := κ) Q)
  | some b => AuxNs207.aux_sym_254 (aux_decl_229 b) (aux_lem_11283 (aux_bijective_lem_53 b))
      (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => AuxStruct302.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).toAuxStruct96.toAuxStruct302)
  | none => AuxNs207.aux_sym_254 zmodDef_267 (aux_lem_11283 aux_bijective_lem_32)
      (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => AuxStruct302.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).toAuxStruct96.toAuxStruct302)

def zmodFinsetDef_12 {κ m N : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : aux_sym_2880 (κ := κ) Q)
    (x : aux_sym_8954 𝓔 N) : aux_sym_2880 (κ := κ) Q :=
  fun α => B α + ((c * finsetDef_400 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem of_finset_lem_362 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    AuxNs234 fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2 := by
  intro c
  have e : {p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N // zmodFinsetDef_12 1 p.1 p.2 = c} ≃ aux_sym_8954 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * finsetDef_400 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N // zmodFinsetDef_12 1 p.1 p.2 = c} = Fintype.card (aux_sym_8954 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (aux_sym_2880 (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (aux_sym_2880 (κ := κ) Q) (aux_sym_8954 𝓔 N)).symm)

def aux_sym_5996 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q α.2))) : AuxStruct302 w (aux_sym_8954 𝓔 N) :=
  AuxStruct302.proj (AuxNs207.nnreal_aux 1 Prod.fst
    (AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362 (AuxStruct302.aux_decl_151 J)))

structure AuxNs6858 (C c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ) :
    Prop where
  ε_pos : 0 < ε
  aux_sym_4997 : ε ≤ 1 / 10
  fld_1681 : g.η ≤ 1 / 10
  fld_690 : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  fld_1701 : 1 ≤ m
  fld_1062 : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  fld_2473 : (κ : ℝ) ≤ Θ
  fld_1960 : ε⁻¹ ≤ Θ
  log_fld_49 : Real.log sc.Y ≤ Θ
  aux_sym_1209 : 100 ≤ Θ
  aux_sym_7420 : (C : ℝ) ≤ Θ
  fld_748 : Θ ^ c ≤ sc.T
  aux_sym_6709 : kl ≤ i₀
  fld_750 : i₀ + aux_sym_2565 ≤ g.K
  exp_fld_16 : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  log_fld_28 : aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊
  aux_sym_9750 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  aux_sym_3267 : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  log_fld_41 : Real.log N ≤ Θ

end aux_sym_10207.Filter
