module

public import Proofs.ZMod.ZmodPrimeNnrealLe2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4970
open aux_sym_10020

section AuxNs1888
variable {ι : Type} {n : ℕ}
def aux_decl_195 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem aux_lem_19248 (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : aux_decl_195 (A + B) l m = aux_decl_195 A l m + aux_decl_195 B l m := by
  simp only [aux_decl_195, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem le_of_nnreal_lem_58 (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ aux_decl_195 A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem eq_zero_of_nnreal_lem_14 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    aux_decl_195 A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem le_of_nnreal_lem_12 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    aux_decl_195 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [aux_decl_195, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem nnreal_ne_lem {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem aux_lem_23 {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem of_nnreal_lem_295 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, aux_decl_195 A l (m + i) ≤ aux_decl_195 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := nnreal_ne_lem A (l, j) le_rfl
    have lt := (aux_lem_23 h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, aux_lem_19248]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (le_of_nnreal_lem_58 A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (eq_zero_of_nnreal_lem_14 none)))
  obtain ⟨A', eA, a₁, a₂⟩ := nnreal_ne_lem A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := nnreal_ne_lem B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((aux_lem_23 a₁ a₂).2 hq (min_eq_left hle)) (aux_lem_23 b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (aux_lem_23 a₁ a₂).1 ((aux_lem_23 b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, aux_lem_19248, aux_lem_19248, le_of_nnreal_lem_12, le_of_nnreal_lem_12] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (eq_zero_of_nnreal_lem_14 fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end AuxNs1888

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def AuxStruct242 (κ : ZMod (p ^ n)) (x y : aux_sym_6687 W n) : Prop :=
  ∀ E E', AuxNs2909 (aux_sym_352 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem aux_lem_15142 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    AuxNs2909 (aux_sym_352 (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := aux_sym_3104.1 hE
  have := ind.aux_sym_4519 h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact aux_sym_3104.2 ⟨this.1, h', this.2⟩
theorem of_zmod_lem_22 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) (κ : ZMod (p ^ n)) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + κ * E' ω) E') := by simpa using aux_lem_15142 hE 1 κ

theorem AuxStruct242.smul {κ : ZMod (p ^ n)} {x y : aux_sym_6687 W n} (h : AuxStruct242 κ x y) (t : ℝ≥0) :
    AuxStruct242 κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← aux_sym_7451, h E E' hE, aux_sym_7451]
theorem AuxStruct242.mul {κ : ZMod (p ^ n)} {x y : aux_sym_6687 W n} (h : AuxStruct242 κ x y) (χ : ZMod (p ^ n)) : AuxStruct242 (κ * χ) x y := by
  have nat : ∀ m : ℕ, AuxStruct242 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (of_zmod_lem_22 hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem AuxStruct242.congr {κ : ZMod (p ^ n)} {x y x' y' : aux_sym_6687 W n} (h : AuxStruct242 κ x y) (hx : ∀ E, AuxNs2909 E → x' E = x E)
    (hy : ∀ E, AuxNs2909 E → y' E = y E) : AuxStruct242 κ x' y' := fun E E' hE => by
  rw [hx _ (aux_sym_3104.1 (of_zmod_lem_22 hE κ)).1, hx _ (aux_sym_3104.1 hE).1, hy _ (aux_sym_3104.1 hE).2.1,
    h E E' hE]
theorem aux_iff_lem_1824 {x y : aux_sym_6687 W n} : AuxStruct242 1 x y ↔ Le x y := by simp only [AuxStruct242, Le, one_mul]

theorem zmod_lem_85 {l : ℝ} (T : AuxNs218 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (aux_iff_lem_1824.2 (T.aux_sym_5971 j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using AuxStruct242.mul (κ := p) (T.aux_sym_3470 j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, AuxNs218 D n η l) (h : AuxNs5211 p η Λ)
include h
omit T in
theorem aux_eq_lem_11881 {T : ∀ l : Λ, AuxNs218 D n η l} {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) {x x' y y' : W.M.F}
    (hx : x ∈ aux_decl_194 T E) (hx' : x' ∈ aux_decl_194 T E) (hy : y ∈ aux_decl_194 T E') (hy' : y' ∈ aux_decl_194 T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  exact (dist_eq_lem_155 ind (aux_lem_25958 h₁ h hx).1 (aux_lem_25958 h₁ h hx').1
    (aux_lem_25958 h₁ h ((aux_lem_1612 T h₁ h).box _ hx _ hx')).1 (aux_lem_25958 h₁ h hx).2 (aux_lem_25958 h₁ h hx').2
    (aux_lem_25958 h₂ h hy).2 (aux_lem_25958 h₂ h hy').2).2.2.symm

open Classical in
theorem zmod_of_nnreal_lem_25 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, aux_decl_195 A l (m + i) ≤ aux_decl_195 B l m) :
    AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (nnrealFinsetDef_7 T A) (nnrealFinsetDef_7 T B) := by
  have single : ∀ l j t E, AuxNs2909 E → nnrealFinsetDef_7 T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [aux_lem_3686 T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine of_nnreal_lem_295 (P := fun A B => AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (nnrealFinsetDef_7 T A) (nnrealFinsetDef_7 T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [aux_sym_6338, aux_sym_6338]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have h_step_42058 := of_zmod_lem_22 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := aux_mem_lem_47 T
    rw [aux_sym_10549 T (aux_sym_3104.1 h_step_42058).1 h, aux_sym_10549 T (aux_sym_3104.1 hE).1 h,
      aux_sym_10549 T (aux_sym_3104.1 hE).2.1 h, aux_eq_lem_11881 h h_step_42058 (m _ _) (m _ _) (m _ _) (m _ _),
      aux_eq_lem_11881 h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((zmod_lem_85 (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [aux_sym_6338, (T l).aux_sym_478, aux_sym_10020.eq_zero_of_nnreal_lem]
  · exact ((zmod_lem_85 (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem of_nnreal_lem_223 (a : Λ × Fin n → ℝ≥0) : Le (nnrealFinsetDef_7 T a) (nnrealFinsetDef_7 T a) := by
  simpa [aux_iff_lem_1824] using zmod_of_nnreal_lem_25 T h 0 1 (A := a) fun _ _ => le_rfl

private def nnrealFinsetDef_3 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem finset_eq_of_zmod_nnreal_lem_2 (ϱ : ℝ≥0) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ n ϱ) E = ϱ • aux_sym_4518 Finset.univ fun l => (T l).G n E := by
  have flat := aux_lem_1612 T hE h
  rw [nnrealFinsetDef_7, flat.finset_eq_lem_2 fun q => flat.smul _ _ (aux_lem_31904 T E q.1 q.2.2), aux_sym_670]
  refine aux_eq_lem_11186 fun l _ => ?_
  cases n with
  | zero => rw [(T l).aux_sym_478, aux_sym_10020.eq_zero_of_nnreal_lem, Finset.univ_eq_empty, aux_sym_8059]
  | succ m =>
    rw [flat.aux_eq_lem_3505 (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (aux_lem_31904 T E l (Fin.last m).2))
      fun j _ e => by rw [nnrealFinsetDef_3, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), aux_sym_10020.nnreal_eq_zero_lem_2]]
    simp [nnrealFinsetDef_3]

theorem of_nnreal_sum_lem (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (nnrealFinsetDef_7 T a) fun E => ϱ • aux_sym_9505 W E := fun E E' hE => by
  have h₂ := (aux_sym_3104.1 hE).2.1
  have top : nnrealFinsetDef_7 T a (fun ω => E ω + E' ω) ⊞₂ nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ n ϱ) E' =
      nnrealFinsetDef_7 T a E ⊞₂ nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ n ϱ) E' := by
    refine aux_iff_lem_1824.1 ?_ E E' hE
    simpa using zmod_of_nnreal_lem_25 T h 0 1 (A := a) (B := nnrealFinsetDef_3 Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (eq_zero_of_nnreal_lem_14 fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := le_of_nnreal_lem_58 (nnrealFinsetDef_3 Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [nnrealFinsetDef_3, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, AuxNs2909 (aux_sym_352 L E') → nnrealFinsetDef_7 T a L ⊞₂ ϱ • aux_sym_9505 W E' =
      (nnrealFinsetDef_7 T a L ⊞₂ nnrealFinsetDef_7 T (nnrealFinsetDef_3 Λ n ϱ) E') ⊞₂ ϱ • finsetSumDef_101 D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := aux_sym_3104.1 hL
    have mem := aux_lem_25958 h₁ h (aux_mem_lem_47 T L a)
    rw [← finset_eq_lem_135 T h₂ h, aux_sym_7451, ← finset_eq_of_zmod_nnreal_lem_2 T h ϱ h₂]
    exact (dist_eq_lem_62 ind mem.1 mem.2 (aux_lem_25958 h₂ h (aux_mem_lem_47 T E' _)).2
      ((aux_lem_5172 E').1.smul ϱ _ (aux_lem_16044 h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using of_zmod_lem_22 hE 1), top]

end aux_sym_4249.aux_sym_1256.AuxNs4970
