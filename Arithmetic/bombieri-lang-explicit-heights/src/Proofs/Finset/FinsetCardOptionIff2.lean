module

public import Proofs.Finset.FinsetCardOptionDefs2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma iff_of_option_lem_7 {J N T V : Type} (nm : J → Option N) (aux_sym_4565 : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {aux_sym_8154 : J → F} {tg : J → T} {aux_sym_2124 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → aux_sym_8154 i = aux_sym_294 (aux_sym_4565 i))
    (aux_sym_1552 : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (aux_sym_4565 i ↔ aux_sym_4565 k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (aux_sym_4565 k ↔ ¬ aux_sym_4565 i))
    (aux_sym_1515 : ∀ i n, nm i = some n → ¬ aux_sym_4565 i → aux_sym_2124 i = val n) :
    auxDef_5885 ac aux_sym_8154 tg aux_sym_2124 ↔ ∀ i n, nm i = some n → aux_sym_4565 i → aux_sym_2124 i = val n := by
  have aux_sym_1626 : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [aux_sym_1552 i n hi, aux_sym_1552 k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, aux_sym_10368, e, r, v, -⟩ := h i (act i n hi)
    have hj := aux_sym_1626 i j n hi aux_sym_10368 e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (aux_sym_1515 j n hj fun aux_sym_6083 => r (aux_eq_lem_4920 (iff_of_true li aux_sym_6083)))
  · intro h i aux_sym_5436
    have all : ∀ k n, nm k = some n → aux_sym_2124 k = val n := fun k n hk => by
      by_cases aux_sym_3262 : aux_sym_4565 k
      exacts [h k n hk aux_sym_3262, aux_sym_1515 k n hk aux_sym_3262]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 aux_sym_5436)
    obtain ⟨j, hj, aux_sym_6083⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [aux_sym_1552 i n hi, aux_sym_1552 j n hj], ?_, by rw [all i n hi, all j n hj], fun k aux_sym_1197 e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : aux_sym_4565 i <;> simp [aux_sym_6083, li]
    · have hk := aux_sym_1626 i k n hi aux_sym_1197 e
      by_cases aux_sym_3262 : aux_sym_4565 k ↔ aux_sym_4565 i
      · exact .inl (huniq k i n hk hi aux_sym_3262)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma aux_eq_lem_6067 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    aux_sym_864 (fun _ => 1) ν v (ν j) = v j := by
  simp only [aux_sym_864, true_and, hν.eq_iff, sum_eq_lem_921]

lemma aux_sym_4874.aux_injective_lem_237 (𝓛 : aux_sym_4874) : 𝓛.aux_sym_293.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} {p : aux_sym_3711 𝓛}

lemma aux_iff_lem_1899 (hp : p.AuxNs149) {n : 𝓛.AuxStruct196} {c : Fin (𝓛.H + 1)} :
    p.aux_sym_935 n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold aux_sym_935
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma aux_iff_lem_594 (hp : p.AuxNs149) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) (c : Fin (𝓛.H + 1)) :
    aux_sym_8261 (p.aux_sym_110 o) = c ↔ p.aux_sym_935 (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [aux_sym_110, hd, Option.elim_some, aux_sym_845 (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure AuxNs835 (p : aux_sym_3711 𝓛) : Prop where
  inj : (𝓛.ψ p.aux_sym_110).Injective
  cell : ∀ o g q, 𝓛.ψ p.aux_sym_110 o = (g, .inl q) → p.aux_sym_935 (o.1, .inl o.2) = some q.1

lemma aux_decl_837 (hp : p.AuxNs149) (hψ : 𝓛.aux_decl_714) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.AuxNs835 := by
  obtain ⟨h1, h2⟩ := hψ p.aux_sym_110 (fun c => by simpa only [aux_iff_lem_594 hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(aux_iff_lem_594 hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (aux_iff_lem_594 hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : zmodDef 𝓛.T} {n : 𝓛.AuxStruct196}

lemma aux_eq_lem_4143 {s : 𝓛.aux_sym_5425 × 𝓛.aux_sym_9112} : p.aux_sym_259 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma aux_iff_lem_1818 (hψ : p.AuxNs835) {q : Fin 𝓛.π} : p.aux_sym_259 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [aux_sym_259, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma aux_iff_lem_233 (hψ : p.AuxNs835) {r : Fin 𝓛.aux_sym_4644} : p.aux_sym_259 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, .inr r) ∧ p.aux_sym_935 (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [aux_sym_259, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma aux_iff_lem_1118 {u : Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055} : p.aux_sym_259 c g (.inr (.inr (.inr u))) = some n ↔
    p.aux_sym_935 (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [aux_sym_259, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def auxDef_7965 (p : aux_sym_3711 𝓛) (n : 𝓛.AuxStruct196) : zmodDef 𝓛.T × 𝓛.aux_sym_8743 :=
  n.2.elim (fun q => ((𝓛.ψ p.aux_sym_110 (n.1, q)).1, .inr ((𝓛.ψ p.aux_sym_110 (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma aux_lem_8444 : ¬ (p.auxDef_7965 n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [auxDef_7965]

lemma aux_iff_lem_1425 (hψ : p.AuxNs835) {i : zmodDef 𝓛.T × 𝓛.aux_sym_8743} (hi : ¬ i.2.isLeft) :
    p.aux_sym_259 c i.1 i.2 = some n ↔ i = p.auxDef_7965 n ∧ p.aux_sym_935 n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (aux_iff_lem_1818 hψ).1 h
      exact ⟨by simp [auxDef_7965, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (aux_iff_lem_233 hψ).1 h
      exact ⟨by simp [auxDef_7965, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := aux_iff_lem_1118.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.aux_sym_110 (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [auxDef_7965, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (aux_iff_lem_1818 hψ).2 ⟨_, ho, rfl⟩
      · exact (aux_iff_lem_233 hψ).2 ⟨_, ho, hc, rfl⟩
    · exact aux_iff_lem_1118.2 ⟨hc, rfl⟩

lemma aux_eq_lem_15312 (hp : p.AuxNs149) (hψ : p.AuxNs835) (i k : zmodDef 𝓛.T × 𝓛.aux_sym_8743) (hi : p.aux_sym_259 c i.1 i.2 = some n)
    (hk : p.aux_sym_259 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((aux_iff_lem_1425 hψ li).1 hi).1.trans ((aux_iff_lem_1425 hψ (mt e.2 li)).1 hk).1.symm

lemma aux_iff_lem_1039 (hp : p.AuxNs149) (hψ : p.AuxNs835) (i : zmodDef 𝓛.T × 𝓛.aux_sym_8743) (hi : p.aux_sym_259 c i.1 i.2 = some n) :
    ∃ k : zmodDef 𝓛.T × 𝓛.aux_sym_8743, p.aux_sym_259 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.auxDef_7965 n, (aux_iff_lem_1425 hψ aux_lem_8444).2 ⟨rfl, (aux_iff_lem_1899 hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false aux_lem_8444 (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (aux_iff_lem_1899 hp).1 ((aux_iff_lem_1425 hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
