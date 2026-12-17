module

public import Proofs.Finset.FinsetCardOption11
public import Proofs.Finset.FinsetCardOption40
public import Proofs.Finset.FinsetCardOption9

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209

namespace AuxNs5827
variable {𝓛 : aux_sym_4874} {aux_sym_5128 aux_sym_3127 aux_sym_6157 ι κ : Type}

def aux_sym_7433 (z : Option 𝓛.AuxStruct196) : Option 𝓛.AuxStruct224 → F := z.elim 0 fun n k => k.elim 1 (𝓛.aux_sym_293 n)
def auxDef_12181 (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (aux_sym_7789 𝓛.b c)

lemma aux_lem_21362 : (𝓛.aux_sym_293).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma aux_injective_lem_160 : (aux_sym_7433 (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (aux_lem_21362 (funext fun k => congrFun h (some k)))

def aux_sym_8459 (ν : aux_sym_5128 ≃ AuxStruct101 𝓛) : Option aux_sym_5128 ↪ (Bool ⊕ 𝓛.AuxStruct224 → F) where
  toFun o k := k.elim (fun b => cond b (aux_sym_7433 (o.map fun o => aux_sym_3123 (ν o)) none) (aux_sym_2738 ν o))
    fun k => aux_sym_7433 (o.map fun o => aux_sym_3123 (ν o)) (some k)
  inj' o o' h := Option.map_injective (aux_injective_lem_257.comp ν.injective) (aux_injective_lem_160 (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma aux_sym_8952 (ν : aux_sym_5128 ≃ AuxStruct101 𝓛) : aux_sym_8459 ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [aux_sym_7818 (by simp), rfl, rfl]

lemma option_eq_zero_of_card_lem_2 [Fintype aux_sym_3127] [Fintype aux_sym_6157] (h : card aux_sym_3127 ≤ 2 ^ card aux_sym_6157) :
    ∃ aux_sym_4323 : Option aux_sym_3127 ↪ (Option aux_sym_6157 → F), aux_sym_4323 none = 0 ∧ ∀ t, aux_sym_4323 (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (aux_sym_3127 ↪ (aux_sym_6157 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def aux_sym_8924 {aux_sym_3296 : Type} (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F) (z : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) :
    aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit → F :=
  Sum.elim (aux_sym_9065 (z.bind Sum.getLeft?)) (Sum.elim (aux_sym_4323 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    aux_sym_294 ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma injective_of_option_lem {aux_sym_3296 : Type} (aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F)) (aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)) :
    (aux_sym_8924 aux_sym_9065 aux_sym_4323).Injective := fun z z' h => by
  have h1 := aux_sym_9065.injective (funext fun k => congrFun h (.inl k))
  have h2 := aux_sym_4323.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [aux_sym_8924, Sum.elim_inr, aux_iff_lem_858, aux_sym_9302] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def optionDef_93 (tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (i : AuxNs11 𝓛) : Option aux_sym_3127 :=
  (aux_decl_87 (fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma of_option_lem_30 [Fintype aux_sym_3127] {aux_sym_2767 : 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
    {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} (hw : optionSumProdDef_2 E aux_sym_2767 tg v)
    (h : #{s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T) :
    OptionStruct tg (optionDef_93 tg) := by
  let S := fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, optionDef_93 tg i = some t ↔
      ∃ s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, tg s.1 s.2 = some (.inr (t, true)) ∧ aux_sym_332 S s = Fintype.equivFin _ i := fun i t => by
    simp only [optionDef_93, Option.bind_eq_some_iff (f := fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => Option.map _ _), aux_iff_lem_756]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (aux_eq_lem_379 hw b b').1 (aux_eq_lem_379 hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : aux_sym_332 S (j, s) < card (AuxNs11 𝓛) := by
      refine (aux_lt_lem_1161 (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype aux_sym_3127] [Fintype aux_sym_6157] {ν : aux_sym_5128 ≃ AuxStruct101 𝓛} {aux_sym_4323 : Option aux_sym_3127 ↪ (Option aux_sym_6157 → F)} {AuxStruct77 : (ι → F) → Prop}
  {aux_sym_2767 : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
  {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (ι → F) → (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {aux_sym_2516 : (ι → F) → AuxNs11 𝓛 → Option aux_sym_3127}

lemma card_option_lem_2 (h : AuxNs4318 AuxStruct77 s a) (c0 : aux_sym_4323 none = 0) (rk : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 → (Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit → κ)
    (hk : ∀ x, AuxStruct77 x → ∀ p k, a x (rk p k) = aux_sym_8924 (aux_sym_8459 ν) aux_sym_4323 (tg x p.1 p.2) k)
    (h1 : card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + card (AuxNs11 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card aux_sym_6157 + σ + 10 ^ 5 ≤ q) :
    AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157 =>
      aux_sym_4323 (optionDef_93 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.aux_lem_28680 (aux_sym_6047.aux_decl_384 (J := 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option aux_sym_6157) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, aux_sym_8924, Sum.elim_inr, Sum.elim_inl, aux_eq_lem_2435, aux_eq_lem_4085, optionDef_93, Equiv.apply_symm_apply]
    cases aux_decl_87 (J := 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, AuxStruct77 x → optionSumProdDef_2 E (aux_sym_2767 x) (tg x) (v x)) (ho : ∀ x, AuxStruct77 x → OptionStruct (tg x) (aux_sym_2516 x))
  (c0 : aux_sym_4323 none = 0) (c1 : ∀ t, aux_sym_4323 (some t) none = 1) (aux_sym_8154 : AuxNs11 𝓛 → Option aux_sym_6157 → κ)
  (hr : ∀ x, AuxStruct77 x → ∀ i k, a x (aux_sym_8154 i k) = aux_sym_4323 (aux_sym_2516 x i) k)
include hw ho c0 c1 hr

lemma option_of_card_lem (h : AuxNs4318 AuxStruct77 s a) (k₀ : κ)
    (rk : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 → (Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit → κ)
    (hk : ∀ x, AuxStruct77 x → ∀ p k, a x (rk p k) = aux_sym_8924 (aux_sym_8459 ν) aux_sym_4323 (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + card (AuxNs11 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card aux_sym_6157 + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224 =>
      aux_sym_7433 ((optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.aux_sym_5799 (D := 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 ⊕ AuxNs11 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (aux_sym_8154 i.1 k)) fun _ => y (aux_sym_8154 i.1 none) * aux_sym_294 (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (aux_sym_8154 i.1 none) * aux_sym_7433 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .aux_sym_353 _) ?_ ?_ (injective_of_option_lem (aux_sym_8459 ν) aux_sym_4323) (fun x z => aux_sym_7433 (z.bind (aux_sym_6703 ν (aux_sym_2516 x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (aux_sym_2516 x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.aux_sym_353 _, .const _, .const _, .const _, .aux_sym_353 _, (aux_sym_9419.aux_sym_353 _).map (· * _)]
  · rintro (p | i) k
    exacts [.aux_sym_353 _, (aux_sym_9419.aux_sym_353 _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, aux_sym_8924]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (aux_sym_8952 ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, aux_sym_8926 (ho x hx)]; cases k <;> rfl
    · rcases e : aux_sym_2516 x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, aux_sym_7433]⟩
        rintro (k | k | k) <;> simp [c0, aux_sym_8952]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, aux_sym_8952]
        · rw [Option.map_some, Option.bind_some, aux_eq_lem_14598 (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (aux_iff_lem_424 (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma option_of_card_lem_2 (h : AuxNs4318 AuxStruct77 s a) (k₀ : κ) (aux_sym_4713 : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 → Option 𝓛.AuxStruct224 → κ)
    (hs : ∀ x, AuxStruct77 x → ∀ p k, a x (aux_sym_4713 p k) = aux_sym_7433 ((optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.AuxStruct196 + card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.AuxStruct196 × Option (Fin 𝓛.b) =>
      auxDef_12181 ((optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).aux_sym_935 p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.aux_sym_5799 (D := Option (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.AuxStruct196) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (aux_sym_8154 (n.1, r.1) none)) fun _ => 1) *
      aux_sym_7433 (some n) k)
    (fun y d => d.elim 0 fun p k => y (aux_sym_4713 p k)) (fun y d => d.elim 0 fun p k => y (aux_sym_4713 p none) * auxDef_12181 (some p.1.2.1) k)
    ?_ ?_ ?_ aux_injective_lem_160 (fun x z => auxDef_12181 (z.bind (optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).aux_sym_935))
    (fun x n => (aux_sym_259 ν (aux_sym_2516 x) n).map fun _ => n)
    (fun x d => d.bind fun p => (optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (aux_sym_9419.aux_sym_353 _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .aux_sym_353 _]
  · rintro (_ | p) k
    exacts [.const _, (aux_sym_9419.aux_sym_353 _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [aux_sym_259, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases aux_sym_2516 x (g, r.1) <;> simp [c0, c1, aux_sym_7433]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1 p.2 with _ | n
    · simp [aux_sym_7433, auxDef_12181]
    · simp [aux_sym_7433, aux_eq_lem_8206 (ho x hx) (hw x hx) e]
  · rcases e : aux_sym_259 ν (aux_sym_2516 x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := aux_eq_lem_1866 (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (aux_iff_lem_1225 (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : aux_sym_259 ν (aux_sym_2516 x) p.1 with _ | z
    · rw [(aux_iff_lem_80 (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho aux_sym_8154 hr in
theorem control (hF : aux_sym_6047 s fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x))
    (hc : ∀ x, AuxStruct77 x → #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T)
    (h1 : AuxNs5324 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card aux_sym_6157 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    AuxNs4318 AuxStruct77 (s + N * q ^ 100) fun x (y : zmodDef 𝓛.T × Option _) =>
      y.2.elim 1 ((optionDef_127 ν (optionDef_93 (tg x)) (aux_sym_2767 x) (tg x)).aux_decl_451 y.1) := by
  have ho := fun x hx => of_option_lem_30 (hw x hx) (hc x hx)
  have n1 := h1.aux_sym_69
  have aux_sym_6544 := h1.aux_decl_51
  have aux_sym_6713 := (hF.on (AuxStruct77 := AuxStruct77)).aux_lem_28680 (g := fun _ (_ : Unit) => 1) (aux_sym_6047.card_lem_14 Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := card_option_lem_2 (tg := tg) (ν := ν) (N := 3 * N) (q := q) aux_sym_6713 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := option_of_card_lem (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have aux_sym_8244 := option_of_card_lem_2 (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (aux_sym_8244.proj fun y : zmodDef 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.aux_sym_134 (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [aux_sym_3711.aux_decl_451, aux_sym_7433, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases aux_sym_3711.src _ _ _ <;> rfl
  · simp only [aux_sym_3711.aux_decl_451, auxDef_12181, Option.elim_some, Sum.elim_inr]
    cases aux_sym_3711.aux_sym_935 _ _ <;> rfl

end AuxNs5827
end
end aux_sym_4249.AuxNs385
