module

public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.Finset.FinsetCardSumLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section

lemma aux_eq_lem_3776 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    aux_sym_864 (fun _ => 1) ν v p = v j := by
  subst h
  simp only [aux_sym_864, true_and, hν.eq_iff]
  exact sum_eq_lem_921 j v
lemma aux_eq_zero_lem_2096 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    aux_sym_864 (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [aux_sym_7818 fun e => h ⟨j, e.2⟩, zero_mul]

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
  have act : ∀ i, (aux_sym_294 (𝓛.AuxStruct247 c (d i)) : F) = p.aux_sym_6388 c g (.inr (i, .inl true)) := fun i =>
    aux_eq_lem_4920 (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.aux_sym_6388 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.auxDef_119 c (p.aux_decl_451 g) d y k = p.aux_sym_6388 c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [aux_sym_4874.auxDef_119, e, aux_sym_6388, aux_eq_lem_2442, and_comm]
    · exact act i
    · simp only [aux_sym_4874.auxDef_119, e, aux_sym_6388, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.aux_sym_259 c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma aux_eq_lem_8877 (c : Fin (𝓛.H + 1)) : aux_sym_8261 (aux_sym_7789 𝓛.b c) = c := aux_sym_845 (c.2.trans_le hb)

lemma aux_iff_lem_1161 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) (u : 𝓛.AuxStruct65) :
    𝓛.AuxStruct247 c (𝓛.auxDef_3805 (p.aux_decl_451 g) g u) ↔ p.aux_sym_935 (g, u) = some c := by
  simp only [aux_sym_4874.AuxStruct247, aux_sym_4874.auxDef_3805, aux_decl_451, Sum.elim_inl, Sum.elim_inr]
  rcases p.aux_sym_935 (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← aux_eq_lem_8877 hb c, ← aux_eq_lem_8877 hb c']; exact congrArg aux_sym_8261 e

variable {p} (ok : p.AuxNs149)
include ok

omit hb in
lemma aux_eq_lem_13659 (g : zmodDef 𝓛.T) (q : 𝓛.aux_sym_4462) (t : Fin 𝓛.b) : p.aux_decl_451 g (.inr (.inl q, some t)) = p.aux_sym_110 (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [aux_decl_451, aux_sym_110, e]

lemma aux_lem_18842 (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) (c : Fin (𝓛.H + 1)) : aux_sym_8261 (p.aux_sym_110 o) = c ↔ p.aux_sym_935 (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [aux_sym_110, e, aux_eq_lem_8877 hb, Fin.ext_iff]
lemma aux_le_lem_10488 (c : Fin (𝓛.H + 1)) : #{o | aux_sym_8261 (p.aux_sym_110 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [aux_lem_18842 hb ok] using ok.2.2.2.2 c
lemma aux_lt_lem_584 (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) : aux_sym_8261 (p.aux_sym_110 o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(aux_lem_18842 hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.aux_decl_714)
include hψ

lemma aux_exists_lem_306 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) (a : 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) {S : zmodDef 𝓛.T × 𝓛.aux_sym_4462 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.aux_sym_110 o = (g, a) ∧ p.aux_sym_935 (o.1, .inl o.2) = some c) :
    𝓛.aux_sym_9908 c (fun k => p.aux_decl_423 g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.aux_sym_110 (aux_le_lem_10488 hb ok) (aux_lt_lem_584 hb ok)).1
  have aux_sym_6565 : ∀ o, 𝓛.ψ p.aux_sym_110 o = (g, a) → (fun k => p.aux_decl_423 g (a, k)) = 𝓛.auxDef_3805 (p.aux_decl_451 o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => aux_eq_lem_3776 inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [aux_sym_6565 _ e]
    refine ⟨by simpa using (p.aux_iff_lem_1161 hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.aux_sym_110 o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [aux_sym_6565 o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.aux_iff_lem_1161 hb ..).1 a'⟩⟩ h
    · exact absurd ((aux_eq_zero_lem_2096 _ h').symm.trans a'.1) zero_ne_one

lemma aux_lem_14057 (c : Fin (𝓛.H + 1)) (g : zmodDef 𝓛.T) (i : 𝓛.aux_sym_8743) :
    𝓛.aux_sym_9908 c (𝓛.auxDef_3822 c (p.aux_decl_451 g) g (p.aux_decl_423 g) i) (p.aux_sym_259 c g i) := by
  rcases i with s | q | r | u
  · simp only [aux_sym_4874.aux_sym_9908, aux_sym_4874.AuxStruct247, aux_sym_4874.auxDef_3822, aux_sym_4874.auxDef_4495, aux_decl_451, aux_sym_259, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [aux_sym_4874.auxDef_3822, aux_sym_259, Sum.elim_inr, Sum.elim_inl]
    exact aux_exists_lem_306 hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (aux_lem_18842 hb ok o c).1
      ((hψ p.aux_sym_110 (aux_le_lem_10488 hb ok) (aux_lt_lem_584 hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [aux_sym_4874.auxDef_3822, aux_sym_259, Sum.elim_inr, Sum.elim_inl]
    exact aux_exists_lem_306 hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [aux_sym_4874.aux_sym_9908, aux_sym_4874.auxDef_3822, aux_sym_259, Sum.elim_inr, p.aux_iff_lem_1161 hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end aux_sym_3711

end
end aux_sym_4249.AuxNs385
