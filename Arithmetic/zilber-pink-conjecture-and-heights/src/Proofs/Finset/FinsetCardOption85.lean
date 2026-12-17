module
public import Proofs.Finset.FinsetCardOption60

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

namespace aux_sym_3956

def aux_sym_9299 : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def aux_sym_8370 : Fin 4 → Bool := ![false, false, true, true]
lemma aux_eq_lem_5281 : ∀ s, auxDef_1111 (aux_sym_9299 s) (aux_sym_8370 s) = s := by
  decide
lemma aux_eq_lem_16427 : ∀ v b, aux_sym_8370 (auxDef_1111 v b) = b := by
  decide

section h_step_35381
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def auxDef_8468 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = aux_decl_384 (m none · = 1) d k) ∧ ∀ b j, u b j = aux_decl_384 (m (some b) · = 1) d (ε b j)

lemma sum_of_option_lem_5 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (aux_sym_294 (∀ v, auxDef_8468 ε m (d v) L fun b => u (auxDef_1111 v b)) : aux_sym_7418) =
      aux_sym_294 (auxDef_157 m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_eq_lem_771 (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, auxDef_8468 ε m (d v) p.1 fun b => p.2 (auxDef_1111 v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' aux_sym_6589
    · exact (aux_iff_lem_973 (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change auxDef_1111 v b = auxDef_1111 v' b at aux_sym_6589
      refine (aux_iff_lem_973 (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [aux_sym_6589] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => aux_decl_384 (m none · = 1) (d 0) k,
      fun s j => aux_decl_384 (m (some (aux_sym_8370 s)) · = 1) (d (aux_sym_9299 s)) (ε (aux_sym_8370 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (aux_iff_lem_973 (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := aux_eq_lem_5281 (auxDef_1111 v b)
      simp only [aux_eq_lem_16427] at hs ⊢
      exact (aux_iff_lem_973 (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (aux_sym_9299 s)).2 (aux_sym_8370 s) j
      simpa only [aux_eq_lem_5281] using this

lemma sum_prod_of_option_lem (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → aux_sym_7418) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, aux_sym_294 (auxDef_8468 ε m d L fun b => u (auxDef_1111 v b)) * T v d =
      ∑ d : Fin 4 → J → F, aux_sym_294 (auxDef_157 m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (aux_sym_294 (auxDef_8468 ε m d L fun b => u (auxDef_1111 v b)) : aux_sym_7418) * T v d =
        ∑ d : Fin 4 → J → F, aux_sym_294 (∀ v, auxDef_8468 ε m (d v) L fun b => u (auxDef_1111 v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← sum_prod_eq_lem_34]
    simp only [Finset.prod_mul_distrib, prod_eq_lem_128]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sum_of_option_lem_5 ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end h_step_35381

def aux_sym_195 (x w : ℕ) (b : Bool) : aux_sym_5109 x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma aux_eq_lem_1715 {x w : ℕ} (j : aux_sym_5109 x w) : (aux_sym_195 x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma aux_eq_lem_5982 {x w : ℕ} (j : aux_sym_5109 x w) : (aux_sym_195 x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def AuxNs2220 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma AuxNs2220.aux_lem_361 {w c c' P : ℕ} (h : AuxNs2220 w c P) (h' : AuxNs2220 w c' P) : c = c' := by
  have key : ∀ {a b}, AuxNs2220 w a P → AuxNs2220 w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma sum_eq_lem_259 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (aux_sym_294 (AuxNs2220 w c P) : aux_sym_7418) = 1 := by
  rw [sum_eq_lem_771 (p := True) (fun _ _ => trivial), aux_eq_lem_14101]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : AuxNs2220 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.aux_lem_361 hc)⟩

namespace aux_sym_10109
variable {E aux_sym_2821 Y aux_sym_9652 AuxStruct245 : Type} [Fintype E] [Fintype aux_sym_9652] [Fintype aux_sym_2821] [Fintype AuxStruct245] (S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y)
  {x w N : ℕ} (i : ℕ) (Q : aux_sym_2821 → ℕ → Prop) (q : aux_sym_9652 × AuxStruct245 ⊕ Fin N ↪ Fin w)

def aux_sym_8746 (c : ℕ) (v : Fin 4) (cd : aux_sym_9652 → AuxStruct245 → F) (L : Fin N → F) (y : aux_sym_9652 → Y → F) (u : Bool → aux_sym_5109 (x + 1) w → F) :
    aux_sym_7418 := aux_sym_294 (S.aux_sym_1701 Q cd ∧ AuxNs2220 w c (wt (S.aux_sym_1923 cd (some false)))) *
  ∑ d : aux_sym_9652 × E → F, aux_sym_294 (auxDef_8468 (aux_sym_195 (x + 1) w) (S.aux_sym_1923 cd) d L u) * S.aux_decl_19 i v cd y d

def ring (e : aux_sym_9652 × Y → aux_sym_5109 x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) : aux_sym_7418 :=
  aux_sym_294 (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.aux_sym_8746 i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : aux_sym_9652 × Y → aux_sym_5109 x w}
lemma aux_eq_lem_14706 {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → AuxNs2220 w c (wt (S.aux_sym_1923 (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).aux_lem_361 hc)

lemma aux_eq_zero_lem_1542 (hm : ∀ cd : aux_sym_9652 → AuxStruct245 → F, wt (S.aux_sym_1923 cd (some false)) + wt (S.aux_sym_1923 cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((aux_lem_23864 (left_ne_zero_of_mul hd)).2 b j).trans (aux_eq_zero_lem_1005 ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [aux_eq_lem_1715]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [aux_eq_lem_5982]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma sum_prod_lem_27 (hw : 0 < w)
    (hm : ∀ cd : aux_sym_9652 → AuxStruct245 → F, wt (S.aux_sym_1923 cd (some false)) + wt (S.aux_sym_1923 cd (some true)) ≤ x * w)
    (hN : ∀ cd : aux_sym_9652 → AuxStruct245 → F, S.aux_sym_1701 Q cd → wt (S.aux_sym_1923 cd none) ≤ N) (X : Fin 4 × aux_sym_5109 x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (auxDef_1111 v p.1) p.2)) =
    S.aux_sym_133 i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → aux_sym_5109 (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (auxDef_1111 v p.1) p.2)) =
        aux_sym_294 (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (aux_sym_294 (S.aux_sym_1701 Q (fun b k => θ (q (.inl (b, k)))) ∧
              AuxNs2220 w c (wt (S.aux_sym_1923 (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, aux_sym_294 (auxDef_8468 (aux_sym_195 (x + 1) w)
              (S.aux_sym_1923 fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (auxDef_1111 v b)) *
                S.aux_decl_19 i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [aux_sym_10109.ring, aux_sym_10109.aux_sym_8746, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, prod_eq_lem_128, forall_const]
  have key : ∀ cd : aux_sym_9652 → AuxStruct245 → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      aux_sym_294 (S.aux_sym_1701 Q cd ∧ AuxNs2220 w c (wt (S.aux_sym_1923 cd (some false)))) *
        ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v, ∑ d, aux_sym_294 (auxDef_8468 (aux_sym_195 (x + 1) w) (S.aux_sym_1923 cd) d L
          fun b => u (auxDef_1111 v b)) * S.aux_decl_19 i v cd (fun b r => X (v, e (b, r))) d =
      aux_sym_294 (S.aux_sym_1701 Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.aux_sym_1701 Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.aux_sym_1923 cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [aux_eq_lem_2840 hA, one_mul, sum_prod_lem_6, ← sum_prod_of_option_lem (aux_sym_195 (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [sum_eq_lem_259 hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, aux_eq_zero_lem_1899, zero_mul, Finset.sum_const_zero]
  rw [aux_sym_10109.aux_sym_133, ← (Equiv.curry aux_sym_9652 AuxStruct245 F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => sum_eq_lem_564 (K := aux_sym_7418) (0 : F) q q.injective fun a =>
    aux_sym_294 (S.aux_sym_1701 Q (fun b k => a (.inl (b, k))) ∧ AuxNs2220 w c (wt (S.aux_sym_1923 (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v, ∑ d, aux_sym_294 (auxDef_8468 (aux_sym_195 (x + 1) w) (S.aux_sym_1923 fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (auxDef_1111 v b)) *
          S.aux_decl_19 i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, sum_eq_lem_922]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma card_lem_169 [V : Val] (hS : S.AuxNs1374 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card aux_sym_9652 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (aux_sym_9652 × E) + (x + 1) * w ≤ Z) (h4 : card (aux_sym_9652 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    aux_sym_5976 (10 ^ 6 * (card aux_sym_2821 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), aux_sym_9419 fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := card_lem_107 (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w)
      aux_sym_8141 l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := aux_lem_26413
    (card_lem_32 hS (cd := fun (y : Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (card_lem_116 (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (card_lem_3 (a := fun (z : (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w) ⊕ aux_sym_9652 × E → F) p => z (.inr p))
        (fun p => lit _) (AuxNs2220 w c)))
  have aux_sym_838 := card_lem_116 (hS.mask none)
    (cd := fun (z : (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w) ⊕ aux_sym_9652 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (card_eq_lem_204 (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have aux_sym_2364 := card_lem_107 (J := Bool) fun b => card_lem_116 (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w) ⊕ aux_sym_9652 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (card_eq_lem_204 (aux_sym_195 (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have aux_sym_7726 := card_lem_162 hS
    (cd := fun (z : (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w) ⊕ aux_sym_9652 × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine aux_sym_5976.mono (p1.mul (p2.mul (card_sum_lem_7 ((aux_lem_26413 aux_sym_838 aux_sym_2364).mul aux_sym_7726)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have aux_sym_6438 := Nat.mul_le_mul_left (card aux_sym_2821 + 1) (h1.trans a3)
  have aux_sym_6135 : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have aux_sym_1912 := Nat.zero_le (card aux_sym_2821 * Z * T)
  linarith
end aux_sym_10109
end aux_sym_3956
end
end aux_sym_4249.AuxNs385
