module
public import Proofs.Finset.FinsetCardOption59
public import Proofs.Finset.FinsetCardOption90
public import Proofs.Finset.FinsetCardOption57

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

private lemma option_injective_lem_6 {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma aux_lem_21362 : (𝓛.aux_sym_293).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma aux_injective_lem_160 : (aux_sym_7433 (𝓛 := 𝓛)).Injective := option_injective_lem_6 aux_lem_21362

def aux_sym_8459 (ν : aux_sym_5128 ≃ AuxStruct101 𝓛) : Option aux_sym_5128 ↪ (Bool ⊕ 𝓛.AuxStruct224 → F) where
  toFun o k := k.elim (fun b => cond b (aux_sym_7433 (o.map fun o => aux_sym_3123 (ν o)) none) (aux_sym_2738 ν o))
    fun k => aux_sym_7433 (o.map fun o => aux_sym_3123 (ν o)) (some k)
  inj' o o' h := Option.map_injective (aux_injective_lem_257.comp ν.injective) (aux_injective_lem_160 (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma aux_sym_8952 (ν : aux_sym_5128 ≃ AuxStruct101 𝓛) : aux_sym_8459 ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [aux_sym_8459, aux_sym_7433, aux_sym_2738]

lemma option_eq_zero_of_card_lem_2 [Fintype aux_sym_3127] [Fintype aux_sym_6157] (h : card aux_sym_3127 ≤ 2 ^ card aux_sym_6157) :
    ∃ aux_sym_4323 : Option aux_sym_3127 ↪ (Option aux_sym_6157 → F), aux_sym_4323 none = 0 ∧ ∀ t, aux_sym_4323 (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := aux_sym_3127) (β := aux_sym_6157 → F) (by simpa using h)
  exact ⟨⟨_, option_injective_lem_6 e.injective⟩, rfl, fun _ => rfl⟩

def aux_sym_8924 {aux_sym_3296 : Type} (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F) (z : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) :
    aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit → F :=
  Sum.elim (aux_sym_9065 (z.bind Sum.getLeft?)) (Sum.elim (aux_sym_4323 ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    aux_sym_294 ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma injective_of_option_lem {aux_sym_3296 : Type} (aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F)) (aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)) :
    (aux_sym_8924 aux_sym_9065 aux_sym_4323).Injective := by
  intro z z' h
  have h1 := aux_sym_9065.injective (funext fun k => congrFun h (.inl k))
  have h2 := aux_sym_4323.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [aux_sym_8924, aux_sym_1225]
  cases b <;> cases b' <;> simp_all

def optionDef_93 (tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (i : AuxNs11 𝓛) : Option aux_sym_3127 :=
  (aux_decl_87 (fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma of_option_lem_30 [Fintype aux_sym_3127] {aux_sym_2767 : 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
    {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} (hw : optionSumProdDef_2 E aux_sym_2767 tg v)
    (h : #{s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T) :
    OptionStruct tg (optionDef_93 tg) := by
  have key : ∀ i t, optionDef_93 tg i = some t ↔ ∃ p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, tg p.1 p.2 = some (.inr (t, true)) ∧
      aux_sym_332 (fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [optionDef_93, Option.bind_eq_some_iff, aux_iff_lem_756]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := aux_eq_lem_379 hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (AuxNs11 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [AuxNs11, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (aux_lt_lem_1161 (S := fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype aux_sym_3127] [Fintype aux_sym_6157] {ν : aux_sym_5128 ≃ AuxStruct101 𝓛} {aux_sym_4323 : Option aux_sym_3127 ↪ (Option aux_sym_6157 → F)} {AuxStruct77 : (ι → F) → Prop}
  {aux_sym_2767 : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
  {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (ι → F) → (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {aux_sym_2516 : (ι → F) → AuxNs11 𝓛 → Option aux_sym_3127}

lemma card_option_lem_2 (h : AuxNs4318 AuxStruct77 s a) (c0 : aux_sym_4323 none = 0) (rk : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 → (Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit → κ)
    (hk : ∀ x, AuxStruct77 x → ∀ p k, a x (rk p k) = aux_sym_8924 (aux_sym_8459 ν) aux_sym_4323 (tg x p.1 p.2) k)
    (h1 : card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + card (AuxNs11 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card aux_sym_6157 + σ + 10 ^ 5 ≤ q) :
    AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157 =>
      aux_sym_4323 (optionDef_93 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.aux_lem_28680 ((aux_sym_6047.aux_decl_384 (n := card (AuxNs11 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact aux_eq_lem_2435 _
  rw [hS, aux_eq_lem_4085]
  simp only [optionDef_93, Equiv.apply_symm_apply, hk x hx]
  cases aux_decl_87 (fun s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [aux_sym_8924, c0]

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
  refine h.aux_sym_5799 (D := 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 ⊕ AuxNs11 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (aux_sym_8154 i.1 w)) fun _ => cond i.2 (y (aux_sym_8154 i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (aux_sym_8154 i.1 none) * aux_sym_7433 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => aux_sym_9419.aux_sym_353 _) ?_ ?_ (injective_of_option_lem (aux_sym_8459 ν) aux_sym_4323) (fun x z k => aux_sym_7433 (z.bind (aux_sym_6703 ν (aux_sym_2516 x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (aux_sym_2516 x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const _ | exact (aux_sym_9419.aux_sym_353 (aux_sym_8154 i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [aux_sym_9419.aux_sym_353 _, (aux_sym_9419.aux_sym_353 _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [aux_sym_8924, hk x hx, e, c0, aux_sym_8459, aux_sym_7433, aux_sym_8926 (ho x hx)]
    · rcases e : aux_sym_2516 x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [aux_sym_8924, hr x hx, e, c0, aux_sym_7433, aux_sym_8952]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [aux_sym_8924, hr x hx, e, c1, aux_sym_8952, aux_eq_lem_14598 (ho x hx) e, aux_sym_1225]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (aux_iff_lem_424 (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma option_of_card_lem_2 (h : AuxNs4318 AuxStruct77 s a) (k₀ : κ) (aux_sym_4713 : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 → Option 𝓛.AuxStruct224 → κ)
    (hs : ∀ x, AuxStruct77 x → ∀ p k, a x (aux_sym_4713 p k) = aux_sym_7433 ((optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.AuxStruct196 + card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : AuxNs4318 AuxStruct77 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.AuxStruct196 × Option (Fin 𝓛.b) =>
      auxDef_12181 ((optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).aux_sym_935 p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.aux_sym_5799 (Q := 𝓛.AuxStruct196) (D := Option (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (aux_sym_8154 (n.1, r.1) none)) fun _ => 1) * aux_sym_7433 (some n) k)
    (fun y d k => d.elim 0 fun p => y (aux_sym_4713 p k)) (fun y d k => d.elim 0 fun p => y (aux_sym_4713 p none) * auxDef_12181 (some p.1.2.1) k)
    ?_ ?_ ?_ aux_injective_lem_160 (fun x z k => auxDef_12181 (z.bind (optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).aux_sym_935) k)
    (fun x n => if aux_sym_259 ν (aux_sym_2516 x) n = none then none else some n)
    (fun x d => d.bind fun p => (optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact aux_sym_9419.const _ | exact (aux_sym_9419.aux_sym_353 (aux_sym_8154 (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _]
  · rintro (_ | p) k
    exacts [aux_sym_9419.const _, (aux_sym_9419.aux_sym_353 (aux_sym_4713 p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [aux_sym_259]
    · funext k
      rcases e : aux_sym_2516 x (g, r) with _ | t <;> simp [aux_sym_259, hr x hx, e, c0, c1, aux_sym_7433]
    · simp [aux_sym_259]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [aux_sym_7433, auxDef_12181]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (optionDef_127 ν (aux_sym_2516 x) (aux_sym_2767 x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, aux_sym_7433, auxDef_12181]
      · simp [hs x hx, e, aux_sym_7433, auxDef_12181, aux_eq_lem_8206 (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : aux_sym_259 ν (aux_sym_2516 x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := aux_eq_lem_1866 (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (aux_iff_lem_1225 (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : aux_sym_259 ν (aux_sym_2516 x) n = none
      · simp [hn, (aux_iff_lem_80 (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho aux_sym_8154 hr in
theorem control (hF : aux_sym_6047 s fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x))
    (hc : ∀ x, AuxStruct77 x → #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T)
    (h1 : AuxNs5324 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card aux_sym_6157 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    AuxNs4318 AuxStruct77 (s + N * q ^ 100) fun x (y : zmodDef 𝓛.T × Option _) =>
      y.2.elim 1 ((optionDef_127 ν (optionDef_93 (tg x)) (aux_sym_2767 x) (tg x)).aux_decl_451 y.1) := by
  have hs := h1.aux_sym_69
  have hn := h1.aux_decl_51
  have ho : ∀ x, AuxStruct77 x → OptionStruct (tg x) (optionDef_93 (tg x)) := fun x hx => of_option_lem_30 (hw x hx) (hc x hx)
  have h0 := hF.on.aux_lem_28680 (AuxStruct77 := AuxStruct77) (aux_sym_6047.card_lem_14 (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := card_option_lem_2 (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := option_of_card_lem (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := option_of_card_lem_2 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.aux_sym_134 (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, aux_sym_3011⟩⟩ | ⟨u, aux_sym_1352⟩ <;> try rfl
  · rcases e : (optionDef_127 ν (optionDef_93 (tg x)) (aux_sym_2767 x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [aux_sym_3711.aux_decl_451, aux_sym_7433, e]
  · rcases e : (optionDef_127 ν (optionDef_93 (tg x)) (aux_sym_2767 x) (tg x)).aux_sym_935 (g, u) with _ | n <;> simp [aux_sym_3711.aux_decl_451, auxDef_12181, e]

end AuxNs5827
end
end aux_sym_4249.AuxNs385
