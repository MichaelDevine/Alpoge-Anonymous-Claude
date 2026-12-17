module
public import Proofs.Finset.FinsetCardProd10

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_4546
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {Q J B J' AuxStruct224 Kv : Type} {j : ℕ}

def aux_sym_6938 (t : Fin j → F) : AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F ⊕ AuxStruct297 AuxStruct224 Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma prod_eq_lem_36 [Fintype Q] [Fintype B] (aux_sym_8121 : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', aux_sym_8121 q = aux_sym_8121 q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × AuxStruct297 AuxStruct224 Kv → F) (z' : B × J' × AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F)
    (hz : ∀ q i c, z' (aux_sym_8121 q, pl q i, c) = (aux_sym_6938 (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', aux_sym_47) = 1 → ∃ q i, aux_sym_8121 q = b ∧ pl q i = i') :
    ∏ b, aux_sym_7730 (fun p => z' (b, p)) = ∏ q, aux_sym_7730 fun p => z (q, p) := by
  have hs : ∀ q i s, z' (aux_sym_8121 q, pl q i, .inl (.inr (.inl s))) = tg q s := fun q i s => by rw [hz]; rfl
  have hk : ∀ q i k, z' (aux_sym_8121 q, pl q i, .inl (.inr (.inr k))) = z (q, i, .inl (.inr k)) := fun q i k => by
    rw [hz]; rfl
  rw [← Fintype.prod_fiberwise aux_sym_8121 fun q => aux_sym_7730 fun p => z (q, p)]
  refine Finset.prod_congr rfl fun b _ => (prod_eq_lem_110 (K := {q // aux_sym_8121 q = b}) (I := fun _ => J)
    (fun q p => z (q.1, p)) (fun p => z' (b, p)) (fun q i => pl q.1 i) ?_ ?_)
  · intro i' h
    obtain ⟨q, i, rfl, rfl⟩ := h0 b i' h
    exact ⟨⟨q, rfl⟩, i, (hz q i aux_sym_47).symm.trans h, rfl⟩
  rintro ⟨q, rfl⟩ i -
  refine ⟨fun _ => hz q i _, fun _ => hz q i _, ?_, fun i' _ => ⟨fun h => h2 q h, ?_⟩⟩
  · rintro ⟨q', hq'⟩ i' ⟨-, -, hm⟩
    refine Subtype.ext (h1 q q' hq'.symm (funext fun s => ?_))
    have := hm (.inl s)
    dsimp only at this
    rwa [hs, ← hq', hs] at this
  · refine ⟨fun h k => ?_, fun h k => ?_⟩
    · simpa only [hk] using h (.inr k)
    · rcases k with s | k
      · simp only [hs]
      · simp only [hk, h k]

lemma card_prod_le_lem_5 [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × AuxStruct297 (Fin j ⊕ AuxStruct224) Kv → F ⊕ Q × J × AuxStruct297 AuxStruct224 Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × AuxStruct297 AuxStruct224 Kv → F, ∏ b, aux_sym_7730 (fun p => (ρ (b, p)).elim id z) = ∏ q, aux_sym_7730 fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = κ + i := ⟨j - κ, by omega⟩
  rw [Nat.add_sub_cancel_left] at hN
  have hpos : 0 < 2 ^ i := by positivity
  let e := Fintype.equivFin Q
  let aux_sym_8121 : Q → Fin (card Q / 2 ^ i + 1) := fun q =>
    ⟨e q / 2 ^ i, Nat.lt_succ_of_le (Nat.div_le_div_right (e q).2.le)⟩
  let r : Q → ℕ := fun q => e q % 2 ^ i
  have hr : ∀ q, r q < 2 ^ i := fun q => Nat.mod_lt _ hpos
  let E : Fin (2 ^ i) × J → Fin N := fun x => Fin.castLE hN (finProdFinEquiv (x.1, Fintype.equivFin J x.2))
  have hE : E.Injective := fun x y h => by
    have := finProdFinEquiv.injective (Fin.castLE_injective hN h)
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  let pl : Q → J → Fin N := fun q a => E (⟨r q, hr q⟩, a)
  have hq : ∀ q q', aux_sym_8121 q = aux_sym_8121 q' → r q = r q' → q = q' := fun q q' h1 h2 => by
    refine e.injective (Fin.ext ?_)
    rw [← Nat.div_add_mod (e q : ℕ) (2 ^ i), ← Nat.div_add_mod (e q' : ℕ) (2 ^ i)]
    simp only [aux_sym_8121, Fin.mk.injEq] at h1
    rw [h1]; exact congrArg _ h2
  let f : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun y => (aux_sym_8121 y.1, pl y.1 y.2)
  have hf : f.Injective := fun x y h => by
    simp only [f, Prod.mk.injEq] at h
    have h' := Prod.ext_iff.1 (hE h.2)
    have := hq _ _ h.1 (by simpa using h'.1)
    exact Prod.ext this (by simpa using h'.2)
  let tg : Q → Fin (κ + i) → F := fun q => aux_sym_7789 (κ + i) (r q)
  let g : Q × J → AuxStruct297 (Fin (κ + i) ⊕ AuxStruct224) Kv → F ⊕ Q × J × AuxStruct297 AuxStruct224 Kv := fun y c =>
    (aux_sym_6938 (tg y.1) c).map id fun c => (y.1, y.2, c)
  refine ⟨card Q / 2 ^ i + 1, fun x => Function.extend f g (fun _ _ => .inl 0) (x.1, x.2.1) x.2.2, ?_, fun z => ?_⟩
  · rw [mul_add, mul_one, pow_add, mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
  refine prod_eq_lem_36 aux_sym_8121 tg pl (fun q q' h1 h2 => hq q q' h1 ?_) (fun q a b h => ?_) z
    (fun x => (Function.extend f g (fun _ _ => .inl 0) (x.1, x.2.1) x.2.2).elim id z) (fun q a c => ?_) (fun b a h => ?_)
  · have := congrArg aux_sym_8261 h2
    have hj : 2 ^ i ≤ 2 ^ (κ + i) := Nat.pow_le_pow_right two_pos (by omega)
    rwa [aux_sym_845 ((hr q).trans_le hj), aux_sym_845 ((hr q').trans_le hj)] at this
  · simpa using (Prod.ext_iff.1 (hE h)).2
  · show (Function.extend f g _ (f (q, a)) c).elim id z = _
    rw [hf.extend_apply]
    simp only [g, Sum.elim_map]; rfl
  · by_contra aux_sym_8036
    rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => aux_sym_8036 ⟨y.1, y.2, congrArg Prod.fst hy, congrArg Prod.snd hy⟩] at h
    exact zero_ne_one h

end
end aux_sym_4249.AuxNs385.aux_sym_4546
