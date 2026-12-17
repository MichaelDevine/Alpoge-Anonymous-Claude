module

public import Proofs.Finset.FinsetCardOption12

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
lemma aux_eq_lem_5281 : ∀ s, auxDef_1111 (aux_sym_9299 s) (aux_sym_8370 s) = s := by decide
lemma aux_eq_lem_16427 : ∀ v b, aux_sym_8370 (auxDef_1111 v b) = b := by decide

section h_step_35381
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def auxDef_8468 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = aux_decl_384 (m none · = 1) d k) ∧ ∀ b j, u b j = aux_decl_384 (m (some b) · = 1) d (ε b j)

lemma sum_of_option_lem_5 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (aux_sym_294 (∀ v, auxDef_8468 ε m (d v) L fun b => u (auxDef_1111 v b)) : aux_sym_7418) =
      aux_sym_294 (auxDef_157 m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_eq_lem_771 (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => aux_decl_384 (m none · = 1) (d 0) k,
    fun s j => aux_decl_384 (m (some (aux_sym_8370 s)) · = 1) (d (aux_sym_9299 s)) (ε (aux_sym_8370 s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (aux_iff_lem_973 (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (aux_iff_lem_973 (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : auxDef_1111 v b = auxDef_1111 v' b)).trans ((h v').2 b k)
  · exact (aux_iff_lem_973 (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [aux_eq_lem_16427]
    refine (aux_iff_lem_973 (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := aux_eq_lem_5281 (auxDef_1111 v b)
    rwa [aux_eq_lem_16427] at this
  · have := (ha (aux_sym_9299 s)).2 (aux_sym_8370 s) j
    simpa only [aux_eq_lem_5281] using this

lemma sum_prod_of_option_lem (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → aux_sym_7418) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, aux_sym_294 (auxDef_8468 ε m d L fun b => u (auxDef_1111 v b)) * T v d =
      ∑ d : Fin 4 → J → F, aux_sym_294 (auxDef_157 m d) * ∏ v, T v (d v) := by
  simp only [← sum_prod_eq_lem_34, prod_mul_distrib, prod_eq_lem_128, ← sum_of_option_lem_5 ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end h_step_35381

def aux_sym_195 (x w : ℕ) (b : Bool) : aux_sym_5109 x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma aux_eq_lem_1715 {x w : ℕ} (j : aux_sym_5109 x w) : (aux_sym_195 x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma aux_eq_lem_5982 {x w : ℕ} (j : aux_sym_5109 x w) : (aux_sym_195 x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def AuxNs2220 (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma AuxNs2220.aux_lem_361 {w c c' P : ℕ} (h : AuxNs2220 w c P) (h' : AuxNs2220 w c' P) : c = c' := by
  have k : ∀ {a b}, AuxNs2220 w a P → AuxNs2220 w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma sum_eq_lem_259 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (aux_sym_294 (AuxNs2220 w c P) : aux_sym_7418) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_eq_lem_771 (p := True) (fun _ _ => trivial) fun _ => ?_).trans aux_eq_lem_14101
  have hc : AuxNs2220 w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.aux_lem_361 hc)⟩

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
  have k := (aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.aux_lem_361 k')

lemma aux_eq_zero_lem_1542 (hm : ∀ cd : aux_sym_9652 → AuxStruct245 → F, wt (S.aux_sym_1923 cd (some false)) + wt (S.aux_sym_1923 cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((aux_lem_23864 (left_ne_zero_of_mul hd)).2 b j).trans (aux_eq_zero_lem_1005 ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [aux_eq_lem_1715, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [aux_eq_lem_5982]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma sum_prod_lem_27 (hw : 0 < w)
    (hm : ∀ cd : aux_sym_9652 → AuxStruct245 → F, wt (S.aux_sym_1923 cd (some false)) + wt (S.aux_sym_1923 cd (some true)) ≤ x * w)
    (hN : ∀ cd : aux_sym_9652 → AuxStruct245 → F, S.aux_sym_1701 Q cd → wt (S.aux_sym_1923 cd none) ≤ N) (X : Fin 4 × aux_sym_5109 x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (auxDef_1111 v p.1) p.2)) =
    S.aux_sym_133 i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (aux_sym_294 p : aux_sym_7418) = aux_sym_294 p := fun p => by rw [prod_eq_lem_128]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => sum_eq_lem_564 0 q q.injective fun a => ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v,
    S.aux_sym_8746 i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (auxDef_1111 v b) j, sum_comm, sum_eq_lem_922, aux_sym_133, ← sum_eq_lem_59]
  refine sum_congr rfl fun cd _ => ?_
  simp only [aux_sym_8746, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← aux_eq_lem_2442]
  by_cases hA : S.aux_sym_1701 Q fun b k => cd (b, k)
  swap
  · simp only [aux_sym_7818 hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [sum_eq_lem_259 hw (by omega), mul_one, sum_prod_lem_6, sum_prod_of_option_lem _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma card_lem_169 [V : Val] (hS : S.AuxNs1374 V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card aux_sym_9652 + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (aux_sym_9652 × E) + (x + 1) * w ≤ Z) (h4 : card (aux_sym_9652 × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    aux_sym_5976 (10 ^ 6 * (card aux_sym_2821 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w
  let cd : (ι → F) → aux_sym_9652 → AuxStruct245 → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, aux_sym_9419 (cd · b k) := fun _ _ => aux_sym_9419.aux_sym_353 _
  have h_step_23899 : ∀ b k, aux_sym_9419 fun y : ι ⊕ aux_sym_9652 × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).aux_sym_9758 Sum.inl
  have p1 := card_lem_107 fun k : Fin w => aux_sym_8141 (ι := ι) (aux_sym_9419.aux_sym_353 (.inl k)) (aux_sym_9419.aux_sym_353 (.inl k)) (aux_sym_9419.aux_sym_353 (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := aux_lem_26413 (card_lem_32 hS lc Q) (card_lem_116 (hS.mask (some false)) lc
    (card_lem_3 (a := fun y p => y (.inr p)) (fun _ => aux_sym_9419.aux_sym_353 _) (AuxNs2220 w c)))
  have aux_sym_838 := card_lem_116 (hS.mask none) h_step_23899 (card_eq_lem_204 (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _)
  have aux_sym_2364 := card_lem_107 fun b : Bool => card_lem_116 (hS.mask (some b)) h_step_23899 (card_eq_lem_204 (aux_sym_195 (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _)
  have aux_sym_7726 := card_lem_162 hS h_step_23899 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _
  refine aux_lem_18852 (p1.mul (p2.mul (card_sum_lem_7 ((aux_lem_26413 aux_sym_838 aux_sym_2364).mul aux_sym_7726)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have aux_sym_6438 : (card aux_sym_2821 + 1) * (card aux_sym_9652 + 1) ≤ (card aux_sym_2821 + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 aux_sym_6438 ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card aux_sym_2821) 1 U] at *
  omega
end aux_sym_10109
end aux_sym_3956
end
end aux_sym_4249.AuxNs385
