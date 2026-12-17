module
public import Proofs.Matrix.MatrixNormLog4
import Proofs.Finset.FinsetCardSum82

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical AuxNs1523
open Fintype (card)
noncomputable section

structure aux_sym_788 (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev AuxStruct50 (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X aux_sym_9652 : Type} {J z : ℕ}
def aux_sym_788.aux_sym_102 (B : aux_sym_788 X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def aux_sym_788.term (B : aux_sym_788 X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : AuxStruct50 J z → aux_sym_7418 :=
  Sum.elim (fun j => (B.t j x : aux_sym_7418) * mono i (1, -B.h j)) fun o =>
    o.elim (aux_sym_294 (I x)) fun d => mono i (B.aux_sym_102 lo hi d.1 d.2 x)
def aux_sym_788.Spec (B : aux_sym_788 X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (aux_sym_294 (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma aux_le_lem_4207 {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem scheme_exists_lem_2 {I : X → Prop} {_ : DecidablePred I} {aux_sym_8606 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : AuxNs40 (fun x => if I x then 1 else 0) aux_sym_8606 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : aux_sym_788 X J z, (∀ j, aux_sym_8606 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose aux_sym_6275 h_step_9963 using fun x => aux_lem_16472 (aux_le_lem_4207 (h2 x).2.1 hz)
  choose aux_sym_5989 h_step_29461 using fun x => aux_lem_16472 (h2 x).2.2
  have aux_sym_4639 : ∀ x, ∑ k : Fin (z + 1), ((aux_sym_6275 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [h_step_9963 x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((aux_sym_5989 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [h_step_29461 x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (aux_sym_5989 x k) (aux_sym_6275 x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, aux_sym_4639, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [aux_sym_294, hx]

def aux_sym_115 [Fintype aux_sym_9652] (st : aux_sym_9652 → AuxStruct50 J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def aux_sym_9047 [Fintype aux_sym_9652] (κ : ℕ) (s : optionDef_97) (st : aux_sym_9652 → AuxStruct50 J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ aux_sym_115 st 2 = 0 ∧ aux_sym_115 st 0 ≤ κ ∧ aux_sym_115 st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ aux_sym_115 st 2 = 0 ∧ aux_sym_115 st 0 ≤ κ ∧ κ < aux_sym_115 st 1)
      ((∀ b j, st b ≠ .inl j) ∧ aux_sym_115 st 1 = 0 ∧ κ < aux_sym_115 st 0)
def aux_sym_788.aux_sym_133 [Fintype aux_sym_9652] (B : aux_sym_788 X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : aux_sym_9652 → X) (s : optionDef_97) : aux_sym_7418 :=
  ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 (aux_sym_9047 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def auxDef_9769 (c : Fin 3) (s : AuxStruct50 J z) : Prop := ∃ k, s = .inr (some (c, k))
private def auxDef_5306 (s : AuxStruct50 J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ auxDef_9769 1 s
private def auxDef_7223 (s : AuxStruct50 J z) : Prop := s ≠ .inr none ∧ ¬ auxDef_9769 2 s

section values
variable {B : aux_sym_788 X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def aux_sym_788.aux_decl_302 (B : aux_sym_788 X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma aux_eq_lem_5455 (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [aux_sym_788.term, aux_sym_3137, aux_lem_9123, aux_eq_lem_15197, mul_comm]
private lemma aux_eq_lem_1180 (x : X) : ev (B.term lo hi i I x (.inr none)) = aux_sym_294 (I x) := by
  simp [aux_sym_788.term, aux_eq_lem_2944]
private lemma aux_eq_lem_562 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [aux_sym_788.term, aux_sym_788.aux_sym_102, aux_lem_9123]
private lemma aux_eq_lem_6421 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [aux_sym_788.term, aux_sym_788.aux_sym_102, aux_lem_9123, ← zpow_natCast]
private lemma aux_eq_lem_9319 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [aux_sym_788.term, aux_sym_788.aux_sym_102, aux_lem_9123]

private lemma sum_eq_lem_79 (f : AuxStruct50 J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_eq_lem_755 (x : X) (v : Bool) :
    ∑ s, aux_sym_294 (v = decide (auxDef_9769 0 s)) * (aux_sym_294 (auxDef_5306 s) * ev (B.term lo hi i I x s)) =
      cond v (B.aux_decl_302 lo x) (aux_sym_294 (I x) - B.aux_decl_302 lo x) := by
  rw [sum_eq_lem_79]
  simp only [aux_eq_lem_5455, aux_eq_lem_1180, aux_eq_lem_562, aux_eq_lem_6421, aux_eq_lem_9319]
  cases v <;> simp [auxDef_9769, auxDef_5306, aux_sym_788.aux_decl_302, aux_sym_294]
  ring

private lemma sum_eq_of_scheme_lem_2 (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, aux_sym_294 (v = decide (auxDef_9769 0 s)) * (aux_sym_294 (auxDef_7223 s) * ev (B.term lo hi i I x s)) =
      cond v (B.aux_decl_302 lo x) (aux_sym_294 (I x) - B.aux_decl_302 lo x) := by
  rw [sum_eq_lem_79]
  simp only [aux_eq_lem_5455, aux_eq_lem_1180, aux_eq_lem_562, aux_eq_lem_6421, aux_eq_lem_9319]
  cases v
  · have e := (h.2 x).1
    simp only [aux_sym_294] at e
    simp at e
    simp [auxDef_9769, auxDef_7223, aux_sym_788.aux_decl_302, aux_sym_294]
    linarith
  · simp [auxDef_9769, auxDef_7223, aux_sym_788.aux_decl_302, aux_sym_294]

private lemma aux_lem_20059 (x : X) {s : AuxStruct50 J z} (hs : auxDef_9769 1 s) : auxDef_2583 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [aux_eq_lem_6421]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma of_scheme_lem_91 (h : B.Spec lo hi acc I) (x : X) (s : AuxStruct50 J z) :
    auxDef_2583 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), auxDef_2583 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [aux_eq_lem_5455]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [aux_eq_lem_1180]; exact aux_lem_25278 (aux_lem_5929 _) (by simp)
  · fin_cases c
    · show auxDef_2583 _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (aux_eq_lem_562 x k).symm ▸ hE k
    · show auxDef_2583 _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact aux_lem_25278 (aux_lem_20059 x ⟨k, rfl⟩) (by omega)
    · show auxDef_2583 _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [aux_eq_lem_9319]
      have := aux_lem_24029 aux_lem_25686 (hE k)
      rwa [zero_sub] at this

private lemma aux_lem_4557 (x : X) (s : AuxStruct50 J z) : AuxNs6840 i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (AuxNs6840.aux_lem_279 _).mul (aux_lem_16100 _ le_rfl (Nat.lt_succ_self i))
  · exact (AuxNs5954.aux_sym_294 _).aux_sym_2
  · exact aux_lem_16100 _ le_rfl (Nat.lt_succ_self i)

variable [Fintype aux_sym_9652] {κ : ℕ}

private lemma sum_prod_lem_8 (x : aux_sym_9652 → X) (s : optionDef_97) : ev (B.aux_sym_133 lo hi i κ I x s) =
    ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 (aux_sym_9047 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [aux_sym_788.aux_sym_133, ev, sum_eq_of_finset_lem_5]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [aux_sym_3137, aux_eq_lem_2944, prod_eq_lem_50]

private lemma aux_eq_lem_6617 (st : aux_sym_9652 → AuxStruct50 J z) (c : Fin 3) : aux_sym_115 st c = #{b | auxDef_9769 c (st b)} := by
  unfold aux_sym_115 auxDef_9769; convert rfl

private lemma sum_prod_eq_lem_17 (w : ℕ → Prop) (L : AuxStruct50 J z → Prop) (g : aux_sym_9652 → AuxStruct50 J z → ℚ) :
    ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 ((∀ b, L (st b)) ∧ w (aux_sym_115 st 0)) * ∏ b, g b (st b) =
      ∑ S : aux_sym_9652 → Bool, aux_sym_294 (w #{b | S b = true}) *
        ∏ b, ∑ s, aux_sym_294 (S b = decide (auxDef_9769 0 s)) * (aux_sym_294 (L s) * g b s) := by
  simp_rw [← sum_prod_eq_lem_34, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, prod_eq_lem_128]
  have e : ∀ S : aux_sym_9652 → Bool, (∀ b, S b = decide (auxDef_9769 0 (st b))) ↔ S = fun b => decide (auxDef_9769 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [aux_eq_lem_4920 (e _), mul_left_comm _ (aux_sym_294 (_ = _)), sum_eq_lem_921, ← mul_assoc, aux_eq_lem_2442, aux_eq_lem_6617]
  simp [and_comm]

private lemma aux_iff_lem_452 {st : aux_sym_9652 → AuxStruct50 J z} {c : Fin 3} : aux_sym_115 st c = 0 ↔ ∀ b, ¬ auxDef_9769 c (st b) := by
  rw [aux_eq_lem_6617, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma sum_prod_lt_lem (x : aux_sym_9652 → X) : ev (B.aux_sym_133 lo hi i κ I x (some false)) =
    ∑ S : aux_sym_9652 → Bool, aux_sym_294 (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.aux_decl_302 lo (x b)) (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)) := by
  rw [sum_prod_lem_8]
  have e : ∀ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_9047 κ (some false) st ↔ (∀ b, auxDef_5306 (st b)) ∧ κ < aux_sym_115 st 0 := by
    intro st
    simp only [aux_sym_9047, Option.elim_some, Bool.cond_false, auxDef_5306, aux_iff_lem_452, forall_and, and_assoc]
  simp_rw [aux_eq_lem_4920 (e _)]
  rw [sum_prod_eq_lem_17 (κ < ·) auxDef_5306 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_eq_lem_755]

private lemma sum_prod_le_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) :
    ev (B.aux_sym_133 lo hi i κ I x none) + ev (B.aux_sym_133 lo hi i κ I x (some true)) =
    ∑ S : aux_sym_9652 → Bool, aux_sym_294 (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.aux_decl_302 lo (x b)) (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)) := by
  rw [sum_prod_lem_8, sum_prod_lem_8, ← Finset.sum_add_distrib]
  have e : ∀ st : aux_sym_9652 → AuxStruct50 J z, (aux_sym_294 (aux_sym_9047 κ none st) : ℚ) + aux_sym_294 (aux_sym_9047 κ (some true) st) =
      aux_sym_294 ((∀ b, auxDef_7223 (st b)) ∧ aux_sym_115 st 0 ≤ κ) := by
    intro st
    by_cases hc : aux_sym_115 st 1 ≤ κ
    · rw [aux_sym_7818 (p := aux_sym_9047 κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact aux_eq_lem_4920 (by simp [aux_sym_9047, auxDef_7223, hc, aux_iff_lem_452, forall_and, and_assoc])
    · rw [aux_sym_7818 (p := aux_sym_9047 κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact aux_eq_lem_4920 (by simp [aux_sym_9047, auxDef_7223, not_le.mp hc, aux_iff_lem_452, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [sum_prod_eq_lem_17 (· ≤ κ) auxDef_7223 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_eq_of_scheme_lem_2 h]

private lemma sum_eq_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) :
    ∑ s, ev (B.aux_sym_133 lo hi i κ I x s) = aux_sym_294 (∀ b, I (x b)) := by
  rw [sum_eq_lem_23, ← add_assoc, sum_prod_le_of_scheme_lem h, sum_prod_lt_lem, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (aux_sym_294 (n ≤ κ) : ℚ) + aux_sym_294 (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [aux_sym_294, hn, hn.not_gt]
    · simp [aux_sym_294, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sum_prod_eq_lem_34 (fun b v => cond v (B.aux_decl_302 lo (x b)) (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)))]
  simp [prod_eq_lem_128]

private lemma card_le_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) :
    |ev (B.aux_sym_133 lo hi i κ I x (some false))| ≤ 2 ^ (2 * card aux_sym_9652) / 2 ^ (acc * κ) := by
  set g : aux_sym_9652 → optionDef_97 → ℚ := fun b t => t.elim (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)) fun c => cond c 0 (B.aux_decl_302 lo (x b))
  have hs : ∀ b, ∑ t, g b t = aux_sym_294 (I (x b)) := fun b => by simp [g]
  have e := sum_prod_eq_lem_14 (fun S : aux_sym_9652 → Bool => (aux_sym_294 (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [sum_prod_lt_lem]
  refine (congrArg abs e).symm.le.trans (card_sum_le_lem_70 g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold aux_sym_294; split_ifs <;> simp

private lemma card_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) (s : optionDef_97) {n : ℕ}
    (hn : ∀ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_9047 κ s st → n ≤ aux_sym_115 st 1) :
    auxDef_2583 (hi * n - lo * card aux_sym_9652) (ev (B.aux_sym_133 lo hi i κ I x s)) := by
  rw [sum_prod_lem_8]
  refine sum_mem_of_finset_lem_16 fun st _ => ?_
  by_cases ha : aux_sym_9047 κ s st
  · rw [aux_eq_lem_2840 ha, one_mul]
    have hk : ∀ b, auxDef_2583 ((if auxDef_9769 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact aux_lem_25278 (aux_lem_20059 _ hb) (by omega)
      · rw [zero_sub]; exact of_scheme_lem_91 h _ _
    refine aux_lem_25278 (sum_prod_mem_of_finset_lem_14 _ hk) ?_
    have hn' := hn st ha
    rw [aux_eq_lem_6617] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | auxDef_9769 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [aux_sym_7818 ha, zero_mul]; exact aux_lem_25686
end values

theorem of_scheme_card_lem [Fintype aux_sym_9652] {B : aux_sym_788 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : AuxNs841} (h1 : p.e + 2 * card aux_sym_9652 ≤ acc * κ) (h2 : lo * card aux_sym_9652 ≤ p.b) (h3 : p.ζ + lo * card aux_sym_9652 ≤ hi * κ)
    (x : aux_sym_9652 → X) (h4 : ∀ s, aux_sym_2804 D (B.aux_sym_133 lo hi i κ I x s) ≤ 2 ^ p.m) :
    AuxNs2322 D i p (∀ b, I (x b)) (B.aux_sym_133 lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card aux_sym_9652 ≤ p.b := by exact_mod_cast h2
  have h_step_54981 : (p.ζ : ℤ) + lo * card aux_sym_9652 ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => AuxNs6840.aux_sym_39 fun st _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun b _ => aux_lem_4557 _ _),
    by rw [sum_eq_of_scheme_lem h x]; rfl, (card_le_of_scheme_lem h x).trans ?_,
    aux_lem_25278 (card_of_scheme_lem h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    aux_lem_25278 (card_of_scheme_lem h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end aux_sym_4249.AuxNs385
