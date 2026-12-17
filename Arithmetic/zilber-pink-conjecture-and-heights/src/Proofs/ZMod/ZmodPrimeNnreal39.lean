module

public import Proofs.ZMod.ZmodPrimeNnrealLe10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4970
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020

section AuxNs1888

variable {ι : Type} {n : ℕ}

def aux_decl_195 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem aux_lem_19248 (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    aux_decl_195 (A + B) l m = aux_decl_195 A l m + aux_decl_195 B l m := by
  simp only [aux_decl_195, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem le_of_nnreal_lem_58 (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ aux_decl_195 A l m := by
  simpa [h, aux_decl_195] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem eq_zero_of_nnreal_lem_14 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : aux_decl_195 A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem le_of_nnreal_lem_12 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    aux_decl_195 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [aux_decl_195, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem of_nnreal_lem_295 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, aux_decl_195 A l (m + i) ≤ aux_decl_195 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((aux_lem_19248 _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (le_of_nnreal_lem_58 A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (eq_zero_of_nnreal_lem_14 (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, aux_sym_10768, h_step_21119⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, aux_sym_1795, h_step_48761⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (h_step_21119 e hk) aux_sym_1795
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt aux_sym_10768 (h_step_48761 e hB)
  have hm := h l' m
  rw [eA, eB, aux_lem_19248, aux_lem_19248, le_of_nnreal_lem_12, le_of_nnreal_lem_12] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [eq_zero_of_nnreal_lem_14 fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end AuxNs1888

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def AuxStruct242 (κ : ZMod (p ^ n)) (x y : aux_sym_6687 W n) : Prop :=
  ∀ E E', AuxNs2909 (aux_sym_352 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem aux_lem_15142 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : AuxNs2909 (aux_sym_352 (fun ω => β * E ω + κ * E' ω) E') :=
  hE.aux_sym_4519 fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem of_zmod_lem_22 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) (κ : ZMod (p ^ n)) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + κ * E' ω) E') :=
  hE.aux_lem_5600 fun c => κ * c

theorem AuxStruct242.smul {κ : ZMod (p ^ n)} {x y : aux_sym_6687 W n} (h : AuxStruct242 κ x y) (t : ℝ≥0) :
    AuxStruct242 κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← aux_sym_7451, ← aux_sym_7451, h E E' hE]

theorem AuxStruct242.mul {κ : ZMod (p ^ n)} {x y : aux_sym_6687 W n} (h : AuxStruct242 κ x y) (χ : ZMod (p ^ n)) :
    AuxStruct242 (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, AuxStruct242 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (of_zmod_lem_22 hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem AuxStruct242.congr {κ : ZMod (p ^ n)} {x y x' y' : aux_sym_6687 W n} (h : AuxStruct242 κ x y)
    (hx : ∀ E, AuxNs2909 E → x' E = x E) (hy : ∀ E, AuxNs2909 E → y' E = y E) :
    AuxStruct242 κ x' y' := fun E E' hE => by
  rw [hx _ (of_zmod_lem_22 hE κ).aux_decl_90, hx _ hE.aux_decl_90, hy _ hE.snd]; exact h E E' hE

theorem aux_iff_lem_1824 {x y : aux_sym_6687 W n} : AuxStruct242 1 x y ↔ Le x y := by simp only [AuxStruct242, Le, one_mul]

theorem zmod_lem_85 {l : ℝ} (T : AuxNs218 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with h_step_34372 | h_step_34372
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (aux_iff_lem_1824.2 (T.aux_sym_5971 j j' h_step_34372 hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact AuxStruct242.mul (fun L L' hL => T.aux_sym_3470 j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, AuxNs218 D n η l) (h : AuxNs5211 p η Λ)

include h

omit T in
theorem aux_eq_lem_11881 {T : ∀ l : Λ, AuxNs218 D n η l} {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E'))
    {x x' y y' : W.M.F} (hx : x ∈ aux_decl_194 T E) (hx' : x' ∈ aux_decl_194 T E) (hy : y ∈ aux_decl_194 T E')
    (hy' : y' ∈ aux_decl_194 T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : aux_sym_1797 → ZMod (p ^ n)} (h₀ : AuxNs2909 E₀) {z} (hz : z ∈ aux_decl_194 T E₀) => aux_lem_25958 h₀ h hz
  exact (dist_eq_lem_155 hE.aux_lem_150 (c hE.aux_decl_90 hx).1 (c hE.aux_decl_90 hx').1
    (c hE.aux_decl_90 ((aux_lem_1612 T hE.aux_decl_90 h).box _ hx _ hx')).1
    (c hE.aux_decl_90 hx).2 (c hE.aux_decl_90 hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem zmod_of_nnreal_lem_25 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, aux_decl_195 A l (m + i) ≤ aux_decl_195 B l m) :
    AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (nnrealFinsetDef_7 T A) (nnrealFinsetDef_7 T B) := by
  refine of_nnreal_lem_295 (i : ℕ)
    (P := fun A B => AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (nnrealFinsetDef_7 T A) (nnrealFinsetDef_7 T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := of_zmod_lem_22 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [aux_sym_10549 T h1.aux_decl_90 h, aux_sym_10549 T hE.snd h, aux_sym_10549 T hE.aux_decl_90 h,
      aux_eq_lem_11881 h h1 (aux_mem_lem_47 T _ A) (aux_mem_lem_47 T _ A') (aux_mem_lem_47 T _ B) (aux_mem_lem_47 T _ B'),
      hA E E' hE, hA' E E' hE,
      ← aux_eq_lem_11881 h hE (aux_mem_lem_47 T _ A) (aux_mem_lem_47 T _ A') (aux_mem_lem_47 T _ B) (aux_mem_lem_47 T _ B')]
  · intro B E E' _; rw [aux_sym_6338, aux_sym_6338]
  · intro l j t hj E E' _
    rw [eq_of_zmod_nnreal_lem_37 T _ (E' := E) fun l' j' aux_sym_8036 ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact aux_sym_8036 (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((zmod_lem_85 (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [aux_lem_3686 T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [aux_lem_3686 T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem of_nnreal_lem_223 (a : Λ × Fin n → ℝ≥0) : Le (nnrealFinsetDef_7 T a) (nnrealFinsetDef_7 T a) :=
  aux_iff_lem_1824.1 (by simpa using zmod_of_nnreal_lem_25 T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def nnrealFinsetDef_3 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem of_nnreal_sum_lem (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (nnrealFinsetDef_7 T a) fun E => ϱ • aux_sym_9505 W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, aux_sym_6338]
  have hL : Le (nnrealFinsetDef_7 T a) (nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ (k + 1) ϱ)) := aux_iff_lem_1824.1 (by
    simpa using zmod_of_nnreal_lem_25 T h 0 1 (A := a) (B := nnrealFinsetDef_3 Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [nnrealFinsetDef_3] using le_of_nnreal_lem_58 (nnrealFinsetDef_3 Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [eq_zero_of_nnreal_lem_14 fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have aux_sym_4735 : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := hE.aux_lem_5600 fun c => c
  have K := aux_lem_1612 T hE.snd h
  have hc : nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ (k + 1) ϱ) E' = aux_sym_4518 Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show aux_sym_4518 Finset.univ
      (fun q : Λ × Fin (k + 1) => nnrealFinsetDef_3 Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.finset_eq_lem_158 ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (aux_lem_31904 T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (aux_eq_lem_11186 fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [nnrealFinsetDef_3, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • aux_sym_9505 W E' = nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ (k + 1) ϱ) E' ⊞₂ ϱ • finsetSumDef_101 D (k + 1) η Λ E' := by
    rw [hc, ← finset_eq_lem_135 T hE.snd h, aux_sym_7451, aux_sym_670]
  have hr : ϱ • finsetSumDef_101 D (k + 1) η Λ E' ∈ aux_decl_194 T E' := K.smul _ _ ⟨_, .gen .aux_sym_5108⟩
  have aux_sym_8407 := aux_eq_lem_11881 h aux_sym_4735 (aux_mem_lem_47 T _ a) (aux_lem_1612 T aux_sym_4735.aux_decl_90 h).zero
    (aux_mem_lem_47 T E' (nnrealFinsetDef_3 Λ (k + 1) ϱ)) hr
  have aux_sym_6691 := aux_eq_lem_11881 h hE (aux_mem_lem_47 T _ a) (aux_lem_1612 T hE.aux_decl_90 h).zero
    (aux_mem_lem_47 T E' (nnrealFinsetDef_3 Λ (k + 1) ϱ)) hr
  simp only [aux_sym_4274, aux_sym_3680] at aux_sym_8407 aux_sym_6691
  beta_reduce; rw [hF, aux_sym_8407, hL E E' hE, ← aux_sym_6691]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4970
