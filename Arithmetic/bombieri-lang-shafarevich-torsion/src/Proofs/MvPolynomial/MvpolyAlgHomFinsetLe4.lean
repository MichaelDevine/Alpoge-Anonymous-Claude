import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix37
import Proofs.MvPolynomial.MvpolyPolyFinrank7
import Proofs.MvPolynomial.MvpolyFinsetCardEqZero
import Proofs.NumberField.NumberFieldMvpolyMatrixEq11
import Proofs.NumberField.NumberFieldMvpolyMatrixEq6
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AuxNs6005.AuxNs1844
open MvPolynomial Sum AuxNs3482 AuxNs3482.C AuxNs3482.C.AuxNs1804 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_decl_372 aux_eq_lem_2850 aux_eq_lem_15969 aux_sym_10840 aux_le_lem_7207)
open Fintype (card)
attribute [local irreducible] AuxNs3482.aux_sym_8248
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem aux_sym_62 {P : AuxNs3009 (Option γ)} {c : γ → aux_sym_7787} (l : card γ ≤ g) (aux_sym_2935 : auxDef_1846 g P) (H1 : 1 ≤ H) (hc : ∀ j, aux_decl_372 ![1, c j] ≤ H) {a : aux_sym_7787}
    (h : P aux_sym_7787 fun o => o.elim a c) : ∃ b, aux_decl_372 ![1, b] ≤ (T 6 g : ℕ) * H ∧ P aux_sym_7787 fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra aux_sym_7787 Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap aux_sym_7787 Ω (c j)) → IsAlgebraic aux_sym_7787 a
  · obtain ⟨S, -, s1, s2⟩ := aux_sym_369 γ g P c H l aux_sym_2935 H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, aux_sym_1112, aux_sym_9946⟩ := gen aux_sym_2935 c tr
  obtain ⟨m, aux_sym_3185⟩ := aux_sym_9152.poly_aeval_ne_zero_lem_4 (L := aux_sym_7787) aux_sym_1112 (aux_sym_9152.mvpoly_le_lem_210.trans m1.1)
  have u : auxDef_6344 g g + 1 ≤ T 6 g := aux_decl_769 5 0 ((aux_lem_4710 (Le.aux_decl_256 (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (aux_le_lem_8309 0 _)))).add Le.aux_sym_373)
  exact ⟨_, (aux_le_lem_6080 m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (aux_sym_9946 aux_sym_7787 _ aux_sym_3185).2 p⟩
theorem le_of_card_lem_8 {P : AuxNs3009 (γ ⊕ ι)} {c : γ → aux_sym_7787} (l : card γ + card ι ≤ g) (aux_sym_2935 : auxDef_1846 g P) (H1 : 1 ≤ H) (hc : ∀ j, aux_decl_372 ![1, c j] ≤ H)
    {x : ι → aux_sym_7787} (aux_sym_3843 : P aux_sym_7787 (Sum.elim c x)) : ∃ y, P aux_sym_7787 (Sum.elim c y) ∧ ∀ i, aux_decl_372 ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := aux_decl_769 10 0 ((((Le.aux_decl_256 (j := 0) (aux_le_lem_4708 0 g)).add (.aux_decl_256 (aux_le_lem_4708 0 g))).T 6).pow (.aux_decl_256 (aux_le_lem_4708 0 g)))
  have aux_sym_8407 : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (aux_lem_30024 6 _)
  generalize hB : T 6 (g + g) = B at b aux_sym_8407
  have aux_sym_10729 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 aux_sym_8407
  have k : ∀ J : Finset ι, ∃ v u : ι → aux_sym_7787, (∀ j, aux_decl_372 ![1, v j] ≤ B ^ J.card * H) ∧
      P aux_sym_7787 (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (aux_le_lem_6080 0).trans (by simpa using H1), by simpa using aux_sym_3843⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ aux_sym_10729)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := aux_sym_62 (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (aux_sym_3724.mono (show g + card ι ≤ g + g by omega) (aux_sym_3724.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (aux_sym_3724.ex (aux_sym_3724.aux_sym_9758 (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) aux_sym_2935)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P aux_sym_7787 (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P aux_sym_7787 (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) aux_sym_10729)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right aux_sym_8407 (by rw [Finset.card_univ]; omega)).trans b
theorem aux_decl_721 {v : α → aux_sym_7787} (h : aux_decl_372 v ≤ H) : ∃ s : aux_sym_7787, s ≠ 0 ∧ ∀ i, aux_decl_372 ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, AuxNs2714.S] using AuxNs2714.S.aux_sym_256 (H := H)) ((aux_le_lem_7207 v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg aux_decl_372 (_root_.funext fun k => ?_)))
    ((AuxNs2714.aux_sym_60 ((v m)⁻¹ • v) ![m, i]).trans ((aux_eq_lem_2850 v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def aux_sym_9860 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ aux_sym_3254 ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (aux_sym_5432 a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem aux_lem_1473 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ aux_sym_3254 ι α β δ t → R) (k) :
    aeval z (aux_sym_9860 a₀ (X : _ → MvPolynomial _ ℤ) k) = aux_sym_9860 a₀ z k := by
  rcases k with k | k <;> simp only [aux_sym_9860, elim_inl, elim_inr, aux_sym_7743, aux_sym_8967, Function.comp_def, aeval_X]
theorem aux_sym_4323 (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem of_card_lem_9 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    aux_sym_388 (4 * (n ^ n + (n + 2) * (n + 2))) (aux_sym_9860 (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, aux_sym_388 g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ aux_sym_3254 ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [aux_lem_6453 g.zero_le mvpoly_lem_108, aux_sym_4556]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ aux_sym_3254 ι α β δ t) j, aux_sym_388 (n + 2) (aux_sym_10153 a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    aux_lem_6453 (by omega) (card_sum_of_mvpoly_lem_3 fun l => aux_lem_18098 (mvpoly_lem_228 _) (mvpoly_lem_228 _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ aux_sym_3254 ι α β δ t) v, d ≤ n → (∀ j, aux_sym_388 (n + 2) (v j)) →
      aux_sym_388 (n ^ n + (n + 2) * (n + 2)) (aux_sym_197 (fun ω => X (c ω)) v) := fun {d} c v l aux_sym_6589 =>
    aux_lem_6453 (by have := aux_sym_4323 h l n0; rw [Fintype.card_fin]; nlinarith) (card_sum_of_mvpoly_lem_3 fun ω => aux_lem_18098 (mvpoly_lem_228 _) (card_sum_of_mvpoly_lem_3 fun k => aux_sym_6589 _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact aux_lem_6453 (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (aux_lem_22836 (card_sum_of_mvpoly_lem_3 fun p => aux_lem_18098 (mvpoly_lem_228 _) (mvpoly_lem_228 _)).1 (i _ _))
  · exact aux_lem_6453 (by nlinarith) (aux_lem_22836 (card_sum_of_mvpoly_lem_3 fun p => aux_lem_18098 (mvpoly_lem_228 _) (mvpoly_lem_228 _)).1 (i _ _))
  · exact aux_lem_6453 (by nlinarith) (aux_lem_22836 (aux_lem_18098 (mvpoly_lem_228 _) (u _ _ _)) (aux_lem_18098 (mvpoly_lem_228 _) (u _ _ _)))
  · exact aux_lem_6453 (by nlinarith) (aux_lem_22836 (aux_lem_18098 (w _ _ hd (u _ _)) (u _ _ _)) (aux_lem_18098 (w _ _ hd (u _ _)) (u _ _ _)))
  · exact aux_lem_6453 (by nlinarith) (aux_lem_22836 (g := 3 * (N + (n + 2) * (n + 2))) (aux_lem_6453 (by nlinarith) (aux_lem_20122 (u _ _ _) _))
      (aux_lem_6453 (by nlinarith) (card_sum_of_mvpoly_lem_3 fun j => aux_lem_18098 (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem aux_decl_269 : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .aux_decl_256 ((Nat.add_le_add_left (by omega) n).trans (aux_le_lem_8309 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.aux_decl_256 (j := 0) (aux_le_lem_4708 0 n)).pow (.aux_decl_256 (aux_le_lem_4708 0 n))
  exact ⟨aux_decl_769 4 0 ((Le.aux_sym_373 (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    aux_decl_769 5 0 ((Le.aux_sym_373 (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem aux_sym_1247 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (aux_sym_3254 ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ aux_decl_269.2
  have a := aux_sym_4323 h hd n0
  have b := aux_sym_4323 h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem eq_zero_of_card_lem_6 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    auxDef_1846 (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ aux_sym_3254 ι α β δ t → Ω) => ∀ k, aux_sym_9860 a₀ z k = 0 := by
  classical
  refine aux_sym_3724.iff (fun Ω _ z => ?_) (aux_lem_29336 (R := Finset.univ.image (aux_sym_9860 a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, aux_lem_1473]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact aux_lem_6453 aux_decl_269.1 (of_card_lem_9 a₀ h ha hb hd ht n0 k)
theorem aux_iff_lem_1346 {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : aux_sym_3254 ι α β δ t → R) :
    (∀ k, aux_sym_9860 a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, aux_sym_5432 a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem aux_sym_8430 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → aux_sym_7787} {q q' : σ → β → aux_sym_7787} (hp : ∀ s, aux_decl_372 (p s) ≤ H) (hq : ∀ s, aux_decl_372 (q s) ≤ H) (hq' : ∀ s, aux_decl_372 (q' s) ≤ H)
    {y : aux_sym_3254 ι α β δ t → aux_sym_7787} (e0 : ∀ k, aux_sym_5432 a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : aux_sym_3254 ι α β δ t → aux_sym_7787,
      (∀ k, aux_sym_5432 a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, aux_decl_372 ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => aux_decl_721 (hp s)
  choose b aux_sym_3389 aux_sym_8407 using fun s => aux_decl_721 (hq s)
  choose c c0 c1 using fun s => aux_decl_721 (hq' s)
  have w := aux_iff_lem_1346 (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := le_of_card_lem_8 (aux_sym_1247 h ha hb hd ht hs n0) (eq_zero_of_card_lem_6 a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, aux_sym_8407 s i, c1 s i]) ((w y).2 ⟨e0, fun s k => aux_eq_zero_lem_1722 a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 aux_sym_7014).1, fun s k => ?_, fun i => (aux_sym_619 i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (aux_le_lem_10082 (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := aux_eq_zero_lem_1722 a₀ z (((w z).1 aux_sym_7014).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (aux_sym_3389 s), inv_smul_smul₀ (c0 s)] at this

theorem aux_decl_129 (u : ι → aux_sym_7787) : aux_decl_372 (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * aux_decl_372 u := by
  induction d with
  | zero => simpa using (aux_sym_10840 (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := AuxNs5729.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := AuxNs2714.aux_sym_60 u fun ω : Fin (d + 1) → ι => ω 0
    have b := AuxNs2714.aux_sym_60 (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem aux_sym_302 {y : aux_sym_3254 ι α β δ t → aux_sym_7787} {m : ℕ} (hy : ∀ i, aux_decl_372 ![1, y i] ≤ m * H) {u v : ι → aux_sym_7787}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, aux_sym_157 y u i j * v j) :
    δ * aux_decl_372 u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + aux_decl_372 v := by
  have a := AuxNs5729.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := AuxNs5729.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := AuxNs2714.aux_sym_60 (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := AuxNs2714.aux_sym_60 v (Prod.fst : ι × (Fin t → ι) → _)
  have f := aux_decl_129 (d := t) u
  have k := AuxNs2714.aux_sym_317 (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := aux_eq_lem_15969 u (t + δ)
  simp only [h, aux_sym_157, aux_sym_197, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem aux_sym_1032 {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end AuxNs6005.AuxNs1844
