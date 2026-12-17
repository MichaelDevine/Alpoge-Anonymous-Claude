module
public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.ZMod.ZmodFinsetCardLe13
public import Proofs.Finset.FinsetCardOptionIff6

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section

lemma aux_eq_zero_lem_2096 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    aux_sym_864 (fun _ => 1) ν v p = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [aux_sym_7818 fun hj => h ⟨j, hj.2⟩, zero_mul]

namespace aux_sym_4874
variable (𝓛 : aux_sym_4874)
abbrev AuxStruct65 := 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055
abbrev auxDef_232 := (Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕ 𝓛.AuxStruct65 × Option (Fin 𝓛.b)
abbrev AuxNs3567 := Option (Fin 𝓛.b) ⊕ 𝓛.AuxStruct224
abbrev AuxNs1051 := (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) × 𝓛.AuxNs3567

def auxDef_3805 (rw : 𝓛.auxDef_232 → F) (ad : zmodDef 𝓛.T) (u : 𝓛.AuxStruct65) : 𝓛.AuxNs3567 → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.aux_sym_293 (ad, u))
def auxDef_4495 (c : Fin (𝓛.H + 1)) (rw : 𝓛.auxDef_232 → F) (s : 𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) : 𝓛.AuxNs3567 → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (aux_sym_7789 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def auxDef_3822 (c : Fin (𝓛.H + 1)) (rw : 𝓛.auxDef_232 → F) (ad : zmodDef 𝓛.T) (ar : 𝓛.AuxNs1051 → F) : 𝓛.aux_sym_8743 → 𝓛.AuxNs3567 → F :=
  Sum.elim (𝓛.auxDef_4495 c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.auxDef_3805 rw ad (.inr u)))
def AuxStruct247 (c : Fin (𝓛.H + 1)) (d : 𝓛.AuxNs3567 → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = aux_sym_7789 𝓛.b c
def aux_sym_9908 (c : Fin (𝓛.H + 1)) (d : 𝓛.AuxNs3567 → F) (n : Option 𝓛.AuxStruct196) : Prop :=
  (𝓛.AuxStruct247 c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.aux_sym_293 m k
def auxDef_119 (c : Fin (𝓛.H + 1)) (rw : 𝓛.auxDef_232 → F) (d : 𝓛.aux_sym_8743 → 𝓛.AuxNs3567 → F) (y : 𝓛.aux_sym_2428 → F) : 𝓛.aux_sym_2428 → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (aux_sym_294 (𝓛.AuxStruct247 c (d k.1))) (aux_sym_294 k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end aux_sym_4874

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} (p : aux_sym_3711 𝓛)

def aux_decl_423 (g : zmodDef 𝓛.T) (k : 𝓛.AuxNs1051) : F :=
  aux_sym_864 (fun _ => 1) (𝓛.ψ p.aux_sym_110) (fun o => 𝓛.auxDef_3805 (p.aux_decl_451 o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma aux_iff_lem_461 {c : Fin (𝓛.H + 1)} {g : zmodDef 𝓛.T} {d : 𝓛.aux_sym_8743 → 𝓛.AuxNs3567 → F}
    (h : ∀ i, 𝓛.aux_sym_9908 c (d i) (p.aux_sym_259 c g i)) (y : 𝓛.aux_sym_2428 → F) :
    (∀ k, y k = 𝓛.auxDef_119 c (p.aux_decl_451 g) d y k) ↔ ∀ k, y k = p.aux_sym_6388 c g k := by
  have key : ∀ y : 𝓛.aux_sym_2428 → F, (∀ i, y (.inr (i, .inl true)) = p.aux_sym_6388 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.auxDef_119 c (p.aux_decl_451 g) d y k = p.aux_sym_6388 c g k := by
    intro y hy k
    rcases k with k | ⟨i, a | t⟩
    · rfl
    · have e := hy i
      simp only [aux_sym_3711.aux_sym_6388, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      cases a
      · simp only [aux_sym_4874.auxDef_119, aux_sym_3711.aux_sym_6388, Sum.elim_inr, Sum.elim_inl, Bool.cond_false, e, aux_eq_lem_2442]
        exact aux_eq_lem_4920 (by simp [and_comm])
      · simp only [aux_sym_4874.auxDef_119, aux_sym_3711.aux_sym_6388, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
        exact aux_eq_lem_4920 (by simpa using (h i).1)
    · have e := hy i
      simp only [aux_sym_3711.aux_sym_6388, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      simp only [aux_sym_4874.auxDef_119, aux_sym_3711.aux_sym_6388, Sum.elim_inr, e]
      rcases hi : p.aux_sym_259 c g i with _ | m
      · simp [aux_sym_7818]
      · simp [aux_eq_lem_2840, (h i).2 m hi]
  constructor
  · intro hy
    have hy' : ∀ i, y (.inr (i, .inl true)) = p.aux_sym_6388 c g (.inr (i, .inl true)) := fun i => by
      rw [hy]
      simp only [aux_sym_4874.auxDef_119, aux_sym_3711.aux_sym_6388, Sum.elim_inr, Sum.elim_inl, Bool.cond_true, true_or, and_true]
      exact aux_eq_lem_4920 (h i).1
    exact fun k => (hy k).trans (key y hy' k)
  · intro hy k
    rw [key y (fun i => hy _) k, hy]

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma aux_eq_lem_8877 (c : Fin (𝓛.H + 1)) : aux_sym_8261 (aux_sym_7789 𝓛.b c) = c :=
  aux_sym_845 (c.2.trans_le hb)

lemma aux_iff_lem_1161 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) (u : 𝓛.AuxStruct65) :
    𝓛.AuxStruct247 c (𝓛.auxDef_3805 (p.aux_decl_451 g) g u) ↔ p.aux_sym_935 (g, u) = some c := by
  unfold aux_sym_4874.AuxStruct247 aux_sym_4874.auxDef_3805
  rcases e : p.aux_sym_935 (g, u) with _ | c'
  · simp [aux_sym_3711.aux_decl_451, e]
  · simp only [aux_sym_3711.aux_decl_451, e, Sum.elim_inr, Sum.elim_inl, Option.elim, true_and, Option.some.injEq]
    constructor
    · intro h
      have := congrArg aux_sym_8261 h
      rw [aux_eq_lem_8877 hb, aux_eq_lem_8877 hb] at this
      exact Fin.ext this
    · rintro rfl
      rfl

variable {p} (ok : p.AuxNs149)
include ok

omit hb in
lemma aux_eq_lem_13659 (g : zmodDef 𝓛.T) (q : 𝓛.aux_sym_4462) (t : Fin 𝓛.b) : p.aux_decl_451 g (.inr (.inl q, some t)) = p.aux_sym_110 (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [aux_sym_3711.aux_decl_451, aux_sym_3711.aux_sym_110, hc]

lemma aux_le_lem_10488 (c : Fin (𝓛.H + 1)) : #{o | aux_sym_8261 (p.aux_sym_110 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [aux_iff_lem_594 ok hb] using ok.2.2.2.2 c
lemma aux_lt_lem_584 (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) : aux_sym_8261 (p.aux_sym_110 o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  rw [(aux_iff_lem_594 ok hb o c).2 hc]
  exact c.2

variable (hψ : 𝓛.aux_decl_714)
include hψ

lemma aux_exists_lem_306 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) (a : 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) {S : zmodDef 𝓛.T × 𝓛.aux_sym_4462 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.aux_sym_110 o = (g, a) ∧ p.aux_sym_935 (o.1, .inl o.2) = some c) :
    𝓛.aux_sym_9908 c (fun k => p.aux_decl_423 g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (aux_decl_837 ok hψ hb).inj
  have hrec : ∀ o, 𝓛.ψ p.aux_sym_110 o = (g, a) →
      (fun k => p.aux_decl_423 g (a, k)) = 𝓛.auxDef_3805 (p.aux_decl_451 o.1) o.1 (.inl o.2) := fun o ho => by
    funext k
    simp only [aux_sym_3711.aux_decl_423, ← ho, aux_eq_lem_6067 inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (aux_iff_lem_1161 p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA => ?_, fun h => absurd rfl h⟩, fun m h => nomatch h⟩
    by_cases aux_sym_6565 : ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, a)
    · obtain ⟨o, ho⟩ := aux_sym_6565
      rw [hrec o ho, aux_iff_lem_1161 p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · have := hA.1
      simp only [aux_sym_3711.aux_decl_423, aux_eq_zero_lem_2096 _ aux_sym_6565] at this
      exact (zero_ne_one this).elim

lemma aux_lem_14057 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) (i : 𝓛.aux_sym_8743) :
    𝓛.aux_sym_9908 c (𝓛.auxDef_3822 c (p.aux_decl_451 g) g (p.aux_decl_423 g) i) (p.aux_sym_259 c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n
    · simp [aux_sym_4874.aux_sym_9908, aux_sym_4874.AuxStruct247, aux_sym_4874.auxDef_3822, aux_sym_4874.auxDef_4495, aux_sym_3711.aux_decl_451, aux_sym_3711.aux_sym_259, hs]
    · simp [aux_sym_4874.aux_sym_9908, aux_sym_4874.AuxStruct247, aux_sym_4874.auxDef_3822, aux_sym_4874.auxDef_4495, aux_sym_3711.aux_decl_451, aux_sym_3711.aux_sym_259, hs]
  · exact aux_exists_lem_306 hb ok hψ c g (.inl (c, q)) (S := fun o => 𝓛.ψ p.aux_sym_110 o = (g, .inl (c, q)))
      fun o => ⟨fun h => ⟨h, (aux_decl_837 ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact aux_exists_lem_306 hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [aux_sym_4874.aux_sym_9908, aux_sym_4874.auxDef_3822, aux_sym_3711.aux_sym_259, Sum.elim_inr]
    split_ifs with h
    · refine ⟨by simpa using (aux_iff_lem_1161 p hb c g (.inr u)).2 h, ?_⟩
      rintro m ⟨⟩ k
      rfl
    · exact ⟨by simpa using h ∘ (aux_iff_lem_1161 p hb c g (.inr u)).1, fun m h => nomatch h⟩
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
