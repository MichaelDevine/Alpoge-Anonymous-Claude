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
  have h_step_53054 : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [aux_sym_1552 i n hi, aux_sym_1552 k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, aux_sym_6589, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (h_step_53054 i j n m hi hm).1 ht
    rw [aux_sym_6589, aux_sym_1515 j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, aux_eq_lem_2840 hl, aux_eq_lem_2840 hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have aux_sym_6589 : ∀ k, nm k = some n → aux_sym_2124 k = val n := fun k hk => by
      by_cases hl : aux_sym_4565 k
      · exact h k n hk hl
      · exact aux_sym_1515 k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (h_step_53054 i j n n hn hj).2 rfl, ?_, by rw [aux_sym_6589 i hn, aux_sym_6589 j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : aux_sym_4565 i
      · rw [aux_eq_lem_2840 hl, aux_sym_7818 (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [aux_sym_7818 hl, aux_eq_lem_2840 (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (h_step_53054 i k n m hn hm).1 ht
      by_cases e : aux_sym_4565 k ↔ aux_sym_4565 i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma aux_eq_lem_6067 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    aux_sym_864 (fun _ => 1) ν v (ν j) = v j := by
  simp [aux_sym_864, hν.eq_iff, sum_eq_lem_921]

lemma aux_sym_4874.aux_injective_lem_237 (𝓛 : aux_sym_4874) : 𝓛.aux_sym_293.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} {p : aux_sym_3711 𝓛}

lemma aux_iff_lem_1899 (hp : p.AuxNs149) {n : 𝓛.AuxStruct196} {c : Fin (𝓛.H + 1)} :
    p.aux_sym_935 n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold aux_sym_935
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma aux_iff_lem_594 (hp : p.AuxNs149) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) (c : Fin (𝓛.H + 1)) :
    aux_sym_8261 (p.aux_sym_110 o) = c ↔ p.aux_sym_935 (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [aux_sym_110, hd, Option.elim]
  rw [aux_sym_845 (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure AuxNs835 (p : aux_sym_3711 𝓛) : Prop where
  inj : (𝓛.ψ p.aux_sym_110).Injective
  cell : ∀ o g q, 𝓛.ψ p.aux_sym_110 o = (g, .inl q) → p.aux_sym_935 (o.1, .inl o.2) = some q.1

lemma aux_decl_837 (hp : p.AuxNs149) (hψ : 𝓛.aux_decl_714) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.AuxNs835 := by
  have h := hψ p.aux_sym_110 (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [aux_iff_lem_594 hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(aux_iff_lem_594 hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (aux_iff_lem_594 hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : zmodDef 𝓛.T} {n : 𝓛.AuxStruct196}

lemma aux_eq_lem_4143 {s : 𝓛.aux_sym_5425 × 𝓛.aux_sym_9112} : p.aux_sym_259 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma aux_iff_lem_1818 (hψ : p.AuxNs835) {q : Fin 𝓛.π} : p.aux_sym_259 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [aux_sym_259, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma aux_iff_lem_233 (hψ : p.AuxNs835) {r : Fin 𝓛.aux_sym_4644} : p.aux_sym_259 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, .inr r) ∧ p.aux_sym_935 (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [aux_sym_259, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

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
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [aux_iff_lem_1818 hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [auxDef_7965, ho], hψ.cell o g (c, q) ho⟩
    · rw [aux_iff_lem_233 hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [auxDef_7965, ho], hc⟩
    · rw [aux_iff_lem_1118]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.aux_sym_110 (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [auxDef_7965, Sum.elim_inl, hk, Sum.map_inl]
        exact (aux_iff_lem_1818 hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [auxDef_7965, Sum.elim_inl, hk, Sum.map_inr]
        exact (aux_iff_lem_233 hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact aux_iff_lem_1118.2 ⟨hc, rfl⟩

lemma aux_eq_lem_15312 (hp : p.AuxNs149) (hψ : p.AuxNs835) (i k : zmodDef 𝓛.T × 𝓛.aux_sym_8743) (hi : p.aux_sym_259 c i.1 i.2 = some n)
    (hk : p.aux_sym_259 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((aux_iff_lem_1425 hψ h).1 hi).1, ((aux_iff_lem_1425 hψ ((not_congr e).1 h)).1 hk).1]

lemma aux_iff_lem_1039 (hp : p.AuxNs149) (hψ : p.AuxNs835) (i : zmodDef 𝓛.T × 𝓛.aux_sym_8743) (hi : p.aux_sym_259 c i.1 i.2 = some n) :
    ∃ k : zmodDef 𝓛.T × 𝓛.aux_sym_8743, p.aux_sym_259 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (aux_iff_lem_1899 hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.auxDef_7965 n, (aux_iff_lem_1425 hψ aux_lem_8444).2 ⟨rfl, hc⟩, by simp [aux_lem_8444]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (aux_iff_lem_1899 hp).1 ((aux_iff_lem_1425 hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
