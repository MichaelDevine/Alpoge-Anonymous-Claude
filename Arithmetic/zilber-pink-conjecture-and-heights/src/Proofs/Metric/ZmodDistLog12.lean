module
public import Proofs.ZMod.Zmod5
public import Proofs.ZMod.ZmodFinsetCardLe17
public import Proofs.ZMod.ZmodFinsetCard35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069

def zmodDef_106 {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance h_step_47553 {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (zmodDef_106 P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def zmodDef_287 {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, aux_sym_1797 → ZMod (q α))
    (aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P) : ∀ i, aux_sym_1797 → zmodDef_106 P n v i
  | .inl (k, α) => fun ω => aux_sym_4713 P (aux_sym_1850 (X α)) ω + aux_sym_7418 ω k α
  | .inr α => zmodDef_211 (Ω α) (v α) (X α)

theorem of_zmod_lem_274 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    AuxNs2909 (zmodDef_211 Ω v X) := by
  show AuxNs2909 ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (zmod_lem_10 hq)

theorem of_zmod_lem_18 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω) :
    AuxNs2909 fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω := by
  show AuxNs2909 ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (aux_lem_5835 (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => zmod_lem_10 (hq α))

theorem zmod_le_lem_32 {q P : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {aux_sym_9454 : aux_sym_1797 → ℤ}
    (hW : ∀ ω, 0 ≤ aux_sym_9454 ω ∧ aux_sym_9454 ω < P) :
    aux_sym_297 (fun ω => aux_sym_4713 P (aux_sym_1850 (aux_sym_76 X aux_sym_9454)) ω ≠ aux_sym_4713 P (aux_sym_1850 X) ω + (aux_sym_9454 ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → aux_sym_4713 P (aux_sym_1850 (aux_sym_76 X aux_sym_9454)) ω = aux_sym_4713 P (aux_sym_1850 X) ω + (aux_sym_9454 ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have aux_sym_1515 : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [aux_sym_4713, aux_sym_1850, aux_sym_76, hw, aux_sym_1515]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc aux_sym_297 (fun ω => aux_sym_4713 P (aux_sym_1850 (aux_sym_76 X aux_sym_9454)) ω ≠ aux_sym_4713 P (aux_sym_1850 X) ω + (aux_sym_9454 ω : ZMod P))
      ≤ aux_sym_297 (fun ω => q < (X ω).val + P) := AuxNs325.aux_le_lem_3747 fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), aux_sym_297 (fun ω => X ω = c) := by
        convert aux_eq_lem_12531 hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem eq_of_zmod_lem_179 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω) {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) aux_sym_7418) (k : Fin n) :
    ∃ g : auxDef_4947, (∀ α, aux_decl_574 g (X α) = aux_sym_76 (X α) fun ω => ((aux_sym_7418 ω k α).val : ℤ)) ∧ aux_decl_574 g aux_sym_7418 = aux_sym_7418 := by
  obtain ⟨g, hg1, hg2⟩ := aux_lem_23983 hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem of_zmod_lem_73 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, aux_sym_1797 → ZMod (q α)} {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P}
    (h : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) : AuxNs2970 fun α => aux_sym_352 (X α) fun ω k => aux_sym_7418 ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : AuxNs2909 fun ω α => (X α ω, fun k => aux_sym_7418 ω k α) := aux_lem_17925 h e
  exact (aux_iff_lem_1763.mp hu).2

theorem of_zmod_lem_129 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun ω α => X α ω) :
    AuxNs2970 fun α => aux_sym_352 (aux_sym_4713 P (aux_sym_1850 (X α))) (zmodDef_211 (Ω α) (v α) (X α)) := by
  exact aux_lem_30452 (aux_iff_lem_1763.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem of_zmod_lem_265 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {aux_sym_7418 : aux_sym_1797 → Fin n → σ → ZMod P} (h : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) aux_sym_7418)) :
    AuxNs2970 (zmodDef_287 P n Ω v X aux_sym_7418) ∧ (∀ k α, AuxNs2909 (zmodDef_287 P n Ω v X aux_sym_7418 (.inl (k, α)))) ∧
      ∀ α, AuxNs2909 (zmodDef_287 P n Ω v X aux_sym_7418 (.inr α)) := by
  have h_step_45997 : AuxNs2909 fun ω α => X α ω := aux_sym_9113 h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : AuxNs2909 (aux_sym_352 (fun ω α => X α ω) fun ω k α => aux_sym_4713 P (aux_sym_1850 (X α)) ω + aux_sym_7418 ω k α) := aux_lem_17925 h S
  obtain ⟨-, hU, h_step_23585⟩ := aux_sym_3104.mp h1
  have hD := of_zmod_lem_18 hq h_step_45997
  have h_step_48437 : Indep (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)
      (fun ω k α => aux_sym_4713 P (aux_sym_1850 (X α)) ω + aux_sym_7418 ω k α) :=
    h_step_23585.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [zmodDef_211, hα]) (aux_lem_22342 _)
  have h2 := aux_sym_3104.mpr ⟨hD, hU, h_step_48437⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, zmodDef_106 P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := aux_lem_17925 h2 R
  have e : (fun ω i => zmodDef_287 P n Ω v X aux_sym_7418 i ω) = fun ω => R (aux_sym_352 (fun ω α => zmodDef_211 (Ω α) (v α) (X α) ω)
      (fun ω k α => aux_sym_4713 P (aux_sym_1850 (X α)) ω + aux_sym_7418 ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : AuxNs2909 fun ω i => zmodDef_287 P n Ω v X aux_sym_7418 i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := aux_iff_lem_1763.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem AuxNs2970.aux_lem_11121 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} {Y : ∀ α, aux_sym_1797 → Δ α}
    (h : AuxNs2970 Z) (hY : ∀ α, auxDef_10189 (Y α) (Z α)) : AuxNs2970 Y := by
  obtain ⟨g, I, hd, hI⟩ := h.aux_lem_24768
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).aux_decl_1006 (hY α)
  have h1 : AuxNs2970 fun α => aux_decl_574 g (Y α) := by
    refine of_finset_lem_367 (I := I) (fun α => ?_) hd
    exact aux_lem_12682 (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have aux_sym_398 : Loc fun ω => ∀ α, Y α ω = c α := (Loc.aux_decl_151 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, aux_decl_574 g (Y α) ω = c α) = aux_decl_574 g (fun ω => ∀ α, Y α ω = c α) from rfl,
    aux_eq_lem_7317 g aux_sym_398] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => aux_decl_574 g (Y α) ω = c α) = aux_decl_574 g (fun ω => Y α ω = c α) from rfl]
  exact aux_eq_lem_7317 g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem log_card_le_lem_38 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [eq_of_finset_lem_220 hI]
  exact aux_sym_10343.log_card_le_lem_38 _

theorem log_le_of_zmod_lem_3 {K : Type} [Field K] (W : AuxStruct53 K) {P n : ℕ} [NeZero P] {aux_sym_7815 : aux_sym_1797 → Fin n → ZMod P}
    (hW : AuxNs2909 aux_sym_7815) {E : aux_sym_1797 → ZMod P} (hE : Loc E) (hi : Indep aux_sym_7815 E) :
    ((n : ℝ) - 2) * Real.log P ≤ aux_sym_6129 (aux_sym_9505 W aux_sym_7815) (aux_sym_9505 W fun ω k => E ω + aux_sym_7815 ω k) := by
  have h_step_660 : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have h_step_21911 : AuxNs2909 fun ω k => E ω + aux_sym_7815 ω k := (Indep.aux_sym_4519 hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have aux_sym_7648 : Loc aux_sym_7815 := hW.1
  have h_step_22339 : Loc fun ω k => E ω + aux_sym_7815 ω k := h_step_21911.1
  have h_step_29359 : H aux_sym_7815 = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have h_step_6141 : H (fun ω k => E ω + aux_sym_7815 ω k) = n * Real.log P := by rw [h_step_21911.H]; simp [Real.log_pow]
  have h_step_45991 : H E ≤ Real.log P := by simpa [ZMod.card] using log_card_le_lem_38 hE
  have hHp : H (aux_sym_352 aux_sym_7815 fun ω k => E ω + aux_sym_7815 ω k) ≤ n * Real.log P + Real.log P := by
    calc H (aux_sym_352 aux_sym_7815 fun ω k => E ω + aux_sym_7815 ω k) ≤ H (aux_sym_352 aux_sym_7815 E) :=
          aux_le_lem_9674 (aux_sym_7648.aux_sym_352 hE) (fun ω ω' hω => by
            simp only [aux_sym_352, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H aux_sym_7815 + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [h_step_29359]; linarith
  have hd := dist_le_lem_249 (W := W) aux_sym_7648 h_step_22339
  have aux_sym_5488 : dist (aux_sym_9505 W aux_sym_7815) (aux_sym_9505 W fun ω k => E ω + aux_sym_7815 ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (aux_sym_352 aux_sym_7815 fun ω k => E ω + aux_sym_7815 ω k) - H (fun ω k => E ω + aux_sym_7815 ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (aux_sym_352 aux_sym_7815 fun ω k => E ω + aux_sym_7815 ω k) - H aux_sym_7815 ≤ Real.log P by linarith)
    linarith
  have hsq : dist (aux_sym_9505 W aux_sym_7815) (aux_sym_9505 W fun ω k => E ω + aux_sym_7815 ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg aux_sym_5488 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt h_step_660]; ring
  have hip : aux_sym_6129 (aux_sym_9505 W aux_sym_7815) (aux_sym_9505 W fun ω k => E ω + aux_sym_7815 ω k) = (aux_sym_2804 (aux_sym_9505 W aux_sym_7815) ^ 2 +
      aux_sym_2804 (aux_sym_9505 W fun ω k => E ω + aux_sym_7815 ω k) ^ 2 - dist (aux_sym_9505 W aux_sym_7815) (aux_sym_9505 W fun ω k => E ω + aux_sym_7815 ω k) ^ 2) / 2 := rfl
  rw [hip, aux_eq_lem_12804 aux_sym_7648, aux_eq_lem_12804 h_step_22339, h_step_29359, h_step_6141]
  linarith

end aux_sym_9833
