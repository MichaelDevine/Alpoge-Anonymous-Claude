module

public import Proofs.Matrix.MatrixNormLog
import Proofs.Finset.FinsetCardSum43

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
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem scheme_exists_lem_2 {I : X → Prop} {_ : DecidablePred I} {aux_sym_8606 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : AuxNs40 (fun x => if I x then 1 else 0) aux_sym_8606 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : aux_sym_788 X J z, (∀ j, aux_sym_8606 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose aux_sym_6275 hE using fun x => aux_lem_16472 (aux_le_lem_4207 (hx x).2.1 hz)
  choose aux_sym_5989 aux_sym_5944 using fun x => aux_lem_16472 (hx x).2.2
  have h_step_42058 : ∀ x, ∑ k, ((aux_sym_6275 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((aux_sym_5989 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [aux_sym_5944 x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (aux_sym_5989 x k) (aux_sym_6275 x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, h_step_42058, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, aux_sym_1225]
  split_ifs with hI <;> simp [hI]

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
private lemma aux_eq_lem_1180 (x : X) : ev (B.term lo hi i I x (.inr none)) = aux_sym_294 (I x) := aux_eq_lem_2944 _
private lemma aux_eq_lem_562 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [aux_sym_788.term, aux_sym_788.aux_sym_102, aux_lem_9123]
private lemma aux_eq_lem_6421 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact aux_lem_9123 _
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
  cases v <;> simp [auxDef_9769, auxDef_5306, aux_sym_788.aux_decl_302, sub_eq_add_neg]

private lemma sum_eq_of_scheme_lem_2 (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, aux_sym_294 (v = decide (auxDef_9769 0 s)) * (aux_sym_294 (auxDef_7223 s) * ev (B.term lo hi i I x s)) =
      cond v (B.aux_decl_302 lo x) (aux_sym_294 (I x) - B.aux_decl_302 lo x) := by
  rw [sum_eq_lem_79, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [aux_eq_lem_5455, aux_eq_lem_1180, aux_eq_lem_562, aux_eq_lem_6421, aux_eq_lem_9319]
  cases v <;> simp [auxDef_9769, auxDef_7223, aux_sym_788.aux_decl_302]

private lemma aux_lem_20059 (x : X) {s : AuxStruct50 J z} (hs : auxDef_9769 1 s) : auxDef_2583 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [aux_eq_lem_6421, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma of_scheme_lem_91 (h : B.Spec lo hi acc I) (x : X) (s : AuxStruct50 J z) :
    auxDef_2583 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), auxDef_2583 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    aux_lem_25278 ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact aux_lem_25278 ⟨_, aux_eq_lem_5455 x j⟩ (h.1 j).1
  · exact aux_eq_lem_1180 (B := B) x ▸ aux_lem_25278 (aux_lem_5929 _) (by omega)
  · fin_cases c
    · exact aux_eq_lem_562 (B := B) x k ▸ hE k
    · exact aux_lem_25278 (aux_lem_20059 x ⟨k, rfl⟩) (by omega)
    · simpa [aux_eq_lem_9319] using aux_lem_24029 aux_lem_25686 (hE k)

private lemma aux_lem_4557 (x : X) (s : AuxStruct50 J z) : AuxNs6840 i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (AuxNs6840.aux_lem_279 _).mul (aux_lem_16100 _ le_rfl i.lt_succ_self)
  · exact (AuxNs5954.aux_sym_294 _).aux_sym_2
  · exact aux_lem_16100 _ le_rfl i.lt_succ_self

variable [Fintype aux_sym_9652] {κ : ℕ}

private lemma sum_prod_lem_8 (x : aux_sym_9652 → X) (s : optionDef_97) : ev (B.aux_sym_133 lo hi i κ I x s) =
    ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 (aux_sym_9047 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (sum_eq_of_finset_lem_5 _ _).trans (sum_congr rfl fun st _ => by rw [← ev, aux_sym_3137, aux_eq_lem_2944, prod_eq_lem_50])

private lemma aux_eq_lem_6617 (st : aux_sym_9652 → AuxStruct50 J z) (c : Fin 3) : aux_sym_115 st c = #{b | auxDef_9769 c (st b)} := by
  unfold aux_sym_115 auxDef_9769
  congr

private lemma sum_prod_eq_lem_17 (w : ℕ → Prop) (L : AuxStruct50 J z → Prop) (g : aux_sym_9652 → AuxStruct50 J z → ℚ) :
    ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 ((∀ b, L (st b)) ∧ w (aux_sym_115 st 0)) * ∏ b, g b (st b) =
      ∑ S : aux_sym_9652 → Bool, aux_sym_294 (w #{b | S b = true}) *
        ∏ b, ∑ s, aux_sym_294 (S b = decide (auxDef_9769 0 s)) * (aux_sym_294 (L s) * g b s) := by
  simp only [← sum_prod_eq_lem_34, prod_mul_distrib, prod_eq_lem_128, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (aux_sym_294 (w _) : ℚ), sum_eq_lem_921, decide_eq_true_eq]
  rw [← aux_eq_lem_2442, mul_assoc, aux_eq_lem_6617]

private lemma aux_iff_lem_452 {st : aux_sym_9652 → AuxStruct50 J z} {c : Fin 3} : aux_sym_115 st c = 0 ↔ ∀ b, ¬ auxDef_9769 c (st b) := by
  simp [aux_sym_115, auxDef_9769]

private lemma sum_prod_lt_lem (x : aux_sym_9652 → X) : ev (B.aux_sym_133 lo hi i κ I x (some false)) =
    ∑ S : aux_sym_9652 → Bool, aux_sym_294 (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.aux_decl_302 lo (x b)) (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)) := by
  simp only [← sum_eq_lem_755 (hi := hi) (i := i)]
  rw [sum_prod_lem_8, ← sum_prod_eq_lem_17 (κ < ·) auxDef_5306 fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (aux_eq_lem_4920 ?_)
  simp only [aux_sym_9047, Option.elim, Bool.cond_false, aux_iff_lem_452, auxDef_5306, forall_and, and_assoc]

private lemma sum_prod_le_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) :
    ev (B.aux_sym_133 lo hi i κ I x none) + ev (B.aux_sym_133 lo hi i κ I x (some true)) =
    ∑ S : aux_sym_9652 → Bool, aux_sym_294 (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.aux_decl_302 lo (x b)) (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)) := by
  simp only [← sum_eq_of_scheme_lem_2 (i := i) h]
  rw [sum_prod_lem_8, sum_prod_lem_8, ← sum_prod_eq_lem_17 (· ≤ κ) auxDef_7223 fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [aux_sym_9047, Option.elim, Bool.cond_true, aux_iff_lem_452, auxDef_7223, forall_and, and_assoc, ← not_le]
  by_cases h1 : aux_sym_115 st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sum_eq_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) :
    ∑ s, ev (B.aux_sym_133 lo hi i κ I x s) = aux_sym_294 (∀ b, I (x b)) := by
  rw [sum_eq_lem_23, ← add_assoc, sum_prod_le_of_scheme_lem h, sum_prod_lt_lem, ← sum_add_distrib]
  have aux_sym_3753 : ∀ n : ℕ, (aux_sym_294 (n ≤ κ) + aux_sym_294 (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, aux_sym_3753, one_mul]
  rw [sum_prod_eq_lem_34 fun b v => cond v (B.aux_decl_302 lo (x b)) (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)), ← prod_eq_lem_128]
  simp

private lemma card_le_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) :
    |ev (B.aux_sym_133 lo hi i κ I x (some false))| ≤ 2 ^ (2 * card aux_sym_9652) / 2 ^ (acc * κ) := by
  let g : aux_sym_9652 → optionDef_97 → ℚ := fun b s => s.elim (aux_sym_294 (I (x b)) - B.aux_decl_302 lo (x b)) fun c => cond c 0 (B.aux_decl_302 lo (x b))
  have hg : ∀ b, ∑ t, g b t = aux_sym_294 (I (x b)) := fun b => by simp [g]
  have hS := sum_prod_eq_lem_14 (fun S => aux_sym_294 (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [sum_prod_lt_lem]
  refine (hS.symm ▸ card_sum_le_lem_70 g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma card_of_scheme_lem (h : B.Spec lo hi acc I) (x : aux_sym_9652 → X) (s : optionDef_97) {n : ℕ}
    (hn : ∀ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_9047 κ s st → n ≤ aux_sym_115 st 1) :
    auxDef_2583 (hi * n - lo * card aux_sym_9652) (ev (B.aux_sym_133 lo hi i κ I x s)) := by
  rw [sum_prod_lem_8]
  refine sum_mem_of_finset_lem_16 fun st _ => ?_
  by_cases hst : aux_sym_9047 κ s st
  swap
  · rw [aux_sym_7818 hst, zero_mul]
    exact aux_lem_25686
  have hfac : ∀ b, auxDef_2583 ((if auxDef_9769 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact aux_lem_25278 (aux_lem_20059 _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ of_scheme_lem_91 h _ _
  rw [aux_eq_lem_2840 hst, one_mul]
  refine aux_lem_25278 (sum_prod_mem_of_finset_lem_14 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact aux_eq_lem_6617 st 1 ▸ hn st hst
end values

theorem of_scheme_card_lem [Fintype aux_sym_9652] {B : aux_sym_788 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : AuxNs841} (h1 : p.e + 2 * card aux_sym_9652 ≤ acc * κ) (h2 : lo * card aux_sym_9652 ≤ p.b) (h3 : p.ζ + lo * card aux_sym_9652 ≤ hi * κ)
    (x : aux_sym_9652 → X) (h4 : ∀ s, aux_sym_2804 D (B.aux_sym_133 lo hi i κ I x s) ≤ 2 ^ p.m) :
    AuxNs2322 D i p (∀ b, I (x b)) (B.aux_sym_133 lo hi i κ I x) where
  aux_sym_2 _ := AuxNs6840.aux_sym_39 fun _ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun _ _ => aux_lem_4557 _ _)
  sum := sum_eq_of_scheme_lem h x
  small := (card_le_of_scheme_lem h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card aux_sym_9652 ≤ p.b := by exact_mod_cast h2
    exact aux_lem_25278 (card_of_scheme_lem h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card aux_sym_9652 ≤ hi * κ := by exact_mod_cast h3
    exact aux_lem_25278 (card_of_scheme_lem h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end aux_sym_4249.AuxNs385
