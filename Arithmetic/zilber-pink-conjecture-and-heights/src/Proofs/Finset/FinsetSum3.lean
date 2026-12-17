import Proofs.Finset.ExpFinsetCardEq2
import Proofs.General.AuxLemmas588

set_option autoImplicit false

namespace aux_sym_3620.G
open aux_sym_9078.N aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs110

theorem aux_lem_9932 {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.aux_sym_224 (Nat.div_le_self _ _) h

def aux_sym_6157 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → f n ≤ aux_sym_8248 c R

theorem aux_sym_6157.aux_decl_214 {c : ℕ} {f : ℕ → ℕ} (h : aux_sym_6157 c f) (k : ℕ) : aux_sym_6157 (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← aux_eq_lem_8616]
    exact h _ _ (hR.aux_sym_8248 _) ih

theorem aux_sym_6157.up {c : ℕ} {f : ℕ → ℕ} (h : aux_sym_6157 c f) {n k R : ℕ} (hR : aux_sym_6058 R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (aux_le_lem_2757 hc _)

theorem aux_lem_13365 : aux_sym_6157 99 AuxNs4386.aux_sym_363 := fun n R hR hn => by
  have e : ∀ x, aux_sym_4157.aux_sym_8097 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [AuxNs4386.aux_sym_363, e]
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_lem_17254 : aux_sym_6157 (99 * (99 * (99 * 99))) AuxNs4386.size := by
  rw [AuxNs4386.size]
  exact ((aux_lem_13365.aux_decl_214 99).aux_decl_214 99).aux_decl_214 99

theorem aux_sym_6157.aux_sym_302 {c : ℕ} {f : ℕ → ℕ} (h : aux_sym_6157 c f) : aux_sym_6157 (99 + c) (AuxNs6749.aux_sym_302 f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (aux_le_lem_8309 c R)
  rw [← aux_eq_lem_8616]
  refine (?_ : Le 99 (aux_sym_8248 c R) _) (hR.aux_sym_8248 c)
  rw [AuxNs6749.aux_sym_302]
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

variable {R g M n : ℕ}

theorem aux_lem_17724 (hR : aux_sym_6058 R) (hg : g ≤ R) : 8 * aux_sym_27 g ≤ E 1 R := aux_sym_10407 hR (by
  unfold aux_sym_27
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373)

theorem aux_le_lem_6310 (hR : aux_sym_6058 R) (hg : g ≤ R) (hr : aux_sym_27 g ≤ R) (hn : n ≤ R) : aux_sym_649 g n * auxDef_13846 g ≤ E 1 R := aux_sym_10407 hR (by
  unfold aux_sym_649 auxDef_13846 aux_decl_875 auxDef_3279 aux_sym_4895 auxDef_7779 auxDef_1896
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373)

theorem aux_le_lem_8520 (hR : aux_sym_6058 R) (hg : g ≤ R) (hn : n ≤ R) : aux_decl_456 g n ≤ E 1 R := aux_sym_10407 hR (by
  unfold aux_decl_456
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373)

theorem aux_le_lem_5724 (hR : aux_sym_6058 R) (hg : g ≤ R) : auxDef_2185 g ≤ E 1 R := aux_sym_10407 hR (by
  unfold auxDef_2185 aux_sym_10477 auxDef_565 auxDef_8532 auxDef_8725 auxDef_13946
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373)

theorem aux_lem_621 {k H e C δ : ℕ} (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : auxDef_2130 g M k H e C δ ≤ E 2 R := by
  have h0 : auxDef_13695 g ≤ E 1 R := aux_sym_10407 hR (by
    unfold auxDef_13695
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373)
  have h1 : auxDef_5889 g M (auxDef_13695 g + 2) k C ≤ E 1 R := aux_sym_10407 hR (by
    unfold auxDef_5889 auxDef_13584 auxDef_13695
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373)
  have h2 := aux_sym_8093 1 hk
  have h3 := aux_sym_8093 1 hH
  have h4 := aux_sym_8093 1 he
  have h5 := aux_sym_8093 1 hC
  have aux_sym_10106 := aux_sym_8093 1 hδ
  refine aux_sym_302 (k := 1) hR ?_
  unfold auxDef_2130 aux_decl_846 auxDef_12927 auxDef_3127
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_sym_7796 (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      auxDef_2130 g M k H e C δ ≤ E 3 R := fun a b c d e f => aux_eq_lem_9873 2 1 R ▸ aux_lem_621 (hR.E 1) (aux_sym_10407 hR a) (aux_sym_8093 1 hM)
        (aux_sym_10407 hR b) (aux_sym_10407 hR c) (aux_sym_10407 hR d) (aux_sym_10407 hR e) (aux_sym_10407 hR f)
  have h1 : auxDef_2130 g M 1 (2 ^ g) 0 (max 1 (aux_sym_4217 g M)) 1 ≤ E 3 R := by
    unfold aux_sym_4217 auxDef_8725
    apply k
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373
  have h2 : auxDef_2130 g M (auxDef_1891 g) (auxDef_6591 g) (auxDef_4773 g) (max 1 (aux_sym_4217 g M)) (M ^ (2 * auxDef_13695 g)) ≤
      E 3 R := by
    unfold aux_sym_4217 auxDef_8725 auxDef_6591 auxDef_4773 auxDef_1891 auxDef_13695
    apply k
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373
  have h3 : auxDef_2130 g M (g + 2) (auxDef_7509 g) (auxDef_9154 g) (max 1 (aux_sym_4217 g M)) (M ^ g) ≤ E 3 R := by
    unfold aux_sym_4217 auxDef_8725 auxDef_7509 auxDef_9154 auxDef_13695
    apply k
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373
  have h4 : auxDef_2130 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (aux_sym_4217 (g + 1) M)) 1 ≤ E 3 R := by
    unfold aux_sym_4217 auxDef_8725
    apply k
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373
  have h5 := aux_sym_8093 3 hM
  refine aux_sym_302 (k := 3) hR ?_
  unfold rel auxDef_6511
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

section
open AuxNs4304
variable {c : ℕ} {G : ℕ → ℕ}

theorem aux_le_lem_597 (hR : aux_sym_6058 R) (hg : g ≤ R) : aux_sym_5756 g ≤ E 1 R ∧ auxDef_10764 g (aux_sym_5756 g) ≤ E 1 R := by
  refine ⟨aux_sym_10407 hR ?_, aux_sym_10407 hR ?_⟩
  · unfold aux_sym_5756
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373
  · unfold auxDef_10764 auxDef_1742 aux_sym_5756
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_le_lem_6393 (h : aux_sym_6157 c G) (hR : aux_sym_6058 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : aux_decl_72 G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := aux_le_lem_597 hR hg
  have h3 := aux_sym_8093 1 hg
  refine (h.aux_sym_302.aux_decl_214 _).up (k := 2) hR (aux_sym_302 (k := 1) hR ?_) (aux_sym_302 (k := 1) hR ?_) <;>
    unfold AuxNs4304.size aux_sym_5050 aux_decl_430
  all_goals repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_le_lem_9424 (h : aux_sym_6157 c G) (hR : aux_sym_6058 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : auxDef_6235 G g ≤ E 4 R := by
  have h1 := up (k := 3) (aux_le_lem_597 hR hg).1
  have h2 := up (k := 3) (aux_le_lem_597 hR hg).2
  have h3 := aux_sym_8093 3 hg
  have h4 := aux_le_lem_6393 h hR hg hc
  refine aux_sym_302 (k := 3) hR ?_
  unfold auxDef_6235 aux_sym_327
  rw [← aux_decl_72]
  unfold aux_sym_5050 aux_decl_430
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_lem_27392 (h : aux_sym_6157 c G) (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    finsetSumDef_77 G g M ≤ E 6 R ∧ finsetSumDef_97 G g ≤ E 6 R := by
  have h0 := aux_le_lem_6393 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (aux_decl_72 G g), G n ≤ E 5 R := aux_sym_302 (k := 4) hR (Le.aux_sym_39
    (Le.aux_decl_256 (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.aux_decl_256 (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : auxDef_3319 g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (aux_sym_10407 hR (by
    unfold auxDef_3319 aux_decl_630 auxDef_14034 aux_sym_4085 auxDef_8194 aux_sym_2368
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373))
  have h3 := up (k := 5) h0
  refine ⟨aux_sym_302 (k := 5) hR ?_, aux_sym_302 (k := 5) hR ?_⟩
  · unfold finsetSumDef_77 AuxNs2315.auxDef_629 AuxNs2315.aux_decl_676 AuxNs2315.auxDef_787 AuxNs2315.aux_decl_865
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373
  · unfold finsetSumDef_97
    repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

end

theorem aux_le_lem_107 (hR : aux_sym_6058 R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  aux_sym_10407 hR (Le.mul Le.aux_sym_373 (Le.mul Le.aux_sym_373 (Le.mul Le.aux_sym_373 Le.aux_sym_373)))

theorem aux_sym_7602 (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : M ≤ R) : aux_sym_8248 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show aux_sym_8248 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨aux_sym_10407 hR ?_, aux_sym_10407 hR ?_⟩
  all_goals repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

end aux_sym_3620.G
