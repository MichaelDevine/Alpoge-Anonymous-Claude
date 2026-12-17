module

public import Proofs.Finset.FinsetCardSumIff
public import Proofs.Finset.FinsetCardSum46

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs4452
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : AuxNs841} {ι : Type}

def auxDef_6893 (y : Bool → aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) : Fin 4 → aux_sym_5109 x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def sumDef_44 (S : AuxNs4330 D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : aux_sym_5109 x w → F)
    (f₁ : aux_sym_5109 c w → F) (t₁ : aux_sym_5109 (x + 1 - c) w → F) (t : Bool × aux_sym_5109 x w → F) : aux_sym_7418 :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def auxDef_11882 (S : AuxNs4330 D i p x w s) (h b : Bool) (z y : aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) : aux_sym_7418 :=
  cond b (aux_sym_294 (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : AuxNs4330 D i p x w s)

lemma aux_lem_7699 [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → aux_sym_5109 x w → F} {f₁ : (ι → F) → aux_sym_5109 c w → F} {t₁ : (ι → F) → aux_sym_5109 (x + 1 - c) w → F}
    {t : (ι → F) → Bool × aux_sym_5109 x w → F} (hθ : ∀ k, aux_sym_9419 (θ · k)) (hy : ∀ k, aux_sym_9419 (y · k)) (hf : ∀ k, aux_sym_9419 (f₁ · k))
    (ht₁ : ∀ k, aux_sym_9419 (t₁ · k)) (ht : ∀ k, aux_sym_9419 (t · k)) :
    aux_sym_9917 D i ((x + 4) * s) fun u => sumDef_44 S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.fld_673 c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ aux_sym_5109 c w) ⊕ aux_sym_5109 (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : aux_sym_5109 c w, aux_sym_9419 fun u : κ → F => u (.inl (.inr q)) := fun _ => .aux_sym_353 _
  have v1 : ∀ q : aux_sym_5109 (x + 1 - c) w, aux_sym_9419 fun u : κ → F => u (.inr q) := fun _ => .aux_sym_353 _
  refine (((S.fld_673 c 0 (fun k => (hθ ((), k)).aux_sym_9758 r) (fun k => (hy k).aux_sym_9758 r) v0 v1).mul
    (S.fld_673 c 1 (fun k => (hθ ((), k)).aux_sym_9758 r) (fun k => (ht (false, k)).aux_sym_9758 r) v0 fun k => (ht₁ k).aux_sym_9758 r)).mul
    (S.fld_673 c 3 (fun k => (hθ ((), k)).aux_sym_9758 r) (fun k => (ht (true, k)).aux_sym_9758 r) (fun k => (hf k).aux_sym_9758 r)
      v1)).aux_sym_39.aux_sym_39.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma aux_lem_7115 (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → aux_sym_5109 x w → F} {t : (ι → F) → Bool × aux_sym_5109 x w → F}
    (hz : ∀ k, aux_sym_9419 (z · k)) (hy : ∀ k, aux_sym_9419 (y · k)) (ht : ∀ k, aux_sym_9419 (t · k)) :
    aux_sym_9917 D i ((x + 4) * s) fun u => auxDef_11882 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.aux_lem_4620 h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (aux_sym_9917.aux_decl_8 (card_eq_lem_35 hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma sum_prod_eq_lem_35 (c : Fin (x + 1)) (y : Bool → aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, sumDef_44 S c b θ (y b) f₁ t₁ t = hat S.P c (auxDef_6893 y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, sumDef_44, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma sum_prod_eq_lem_45 (h : Bool) (y : Bool → aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) :
    ∑ z, ∏ b, auxDef_11882 S h b z (y b) t = S.G h (auxDef_6893 y t) := by
  simp only [Fintype.prod_bool, auxDef_11882, cond, sum_eq_lem_921]
  rfl

def aux_sym_205 (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def auxDef_6259 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := aux_sym_294 (aux_sym_205 c q.1 = q.2)
def aux_sym_8471 (m : Bool × Fin (x + 2) → F) (σ : AuxStruct242 x w → F) : Prop := ∀ q : AuxStruct242 x w, m (q.1, q.2.1) = 0 → σ q = 0
def aux_sym_7287 (c : Fin (x + 1)) (q : aux_sym_5109 c w) : AuxStruct242 x w := (true, ⟨aux_sym_205 c true, q⟩)
def aux_sym_5598 (c : Fin (x + 1)) (q : aux_sym_5109 (x + 1 - c) w) : AuxStruct242 x w := (false, ⟨aux_sym_205 c false, q⟩)

lemma sum_lem_109 (c : Fin (x + 1)) (H : (aux_sym_5109 c w → F) → (aux_sym_5109 (x + 1 - c) w → F) → aux_sym_7418) :
    ∑ σ : AuxStruct242 x w → F, aux_sym_294 (aux_sym_8471 (auxDef_6259 c) σ) * H (fun q => σ (aux_sym_7287 c q)) (fun q => σ (aux_sym_5598 c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (aux_sym_7287 c) (aux_sym_5598 c) : _ → AuxStruct242 x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := sum_eq_lem_564 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_eq_lem_922] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (aux_eq_lem_4920 (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (aux_sym_9533.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma sum_eq_lem_341 (r : aux_sym_7418) : ∑ σ : AuxStruct242 x w → F, aux_sym_294 (aux_sym_8471 0 σ) * r = r := by
  simp only [aux_sym_8471, Pi.zero_apply, forall_const, ← funext_iff, sum_eq_lem_921]
lemma card_le_lem_292 : card (AuxStruct242 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def aux_sym_8869 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (aux_sym_252 none fun _ : Unit => Fin.last x) (auxDef_6259 c))
    fun h => Sum.elim (aux_sym_252 (some h) Fin.castSucc) 0
lemma aux_eq_lem_6724 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma aux_sym_7597 : (aux_sym_8869 (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := aux_iff_lem_97.1 ((congrFun (aux_eq_lem_6724 k).2 (true, aux_sym_205 c true)).symm.trans (aux_eq_lem_2840 rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases aux_eq_lem_13642 (aux_eq_lem_6724 k).1
  · cases aux_eq_lem_13642 (aux_eq_lem_6724 k).1
  · cases aux_eq_lem_13642 (aux_eq_lem_6724 k).1; rfl

def aux_sym_10898 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : aux_sym_5109 x w → F) (σ : AuxStruct242 x w → F) (t : Bool × aux_sym_5109 x w → F) : aux_sym_7418 :=
  aux_sym_294 (auxDef_8048 (fun j => u (.inl j)) θ) * aux_sym_294 (aux_sym_8471 (fun j => u (.inr j)) σ) * aux_sym_357 aux_sym_8869 u
    (Sum.elim (fun c => sumDef_44 S c b (aux_sym_4525 (fun _ => Fin.last x) θ) y (fun q => σ (aux_sym_7287 c q)) (fun q => σ (aux_sym_5598 c q)) t)
      fun h => auxDef_11882 S h b (aux_sym_4525 Fin.castSucc θ) y t)

lemma aux_eq_lem_8507 {b u θ y σ t} (h : aux_sym_10898 S b u θ y σ t ≠ 0) :
    auxDef_8048 (fun j => u (.inl j)) θ ∧ aux_sym_8471 (fun j => u (.inr j)) σ ∧ ∃ m, u = aux_sym_8869 m :=
  ⟨aux_lem_23864 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), aux_lem_23864 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    aux_eq_lem_8407 (right_ne_zero_of_mul h)⟩

variable (y : Bool → aux_sym_5109 x w → F) (σ : Bool → AuxStruct242 x w → F) (t : Bool × aux_sym_5109 x w → F)
lemma sum_prod_lem_31 (c) : ∑ θ, ∏ b, aux_sym_10898 S b (aux_sym_8869 (.inl c)) θ (y b) (σ b) t =
    (∏ b, aux_sym_294 (aux_sym_8471 (auxDef_6259 c) (σ b))) *
      ∑ θ, ∏ b, sumDef_44 S c b θ (y b) (fun q => σ b (aux_sym_7287 c q)) (fun q => σ b (aux_sym_5598 c q)) t := by
  rw [← sum_eq_lem_608 (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [aux_sym_10898, aux_sym_1877 aux_sym_7597, prod_mul_distrib, prod_eq_lem_128 (X := Bool) fun _ => auxDef_8048 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_prod_lem_7 (h) : ∑ θ, ∏ b, aux_sym_10898 S b (aux_sym_8869 (.inr h)) θ (y b) (σ b) t =
    (∏ b, aux_sym_294 (aux_sym_8471 0 (σ b))) * S.G h (auxDef_6893 y t) := by
  rw [← sum_prod_eq_lem_45, ← sum_eq_lem_608 (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [aux_sym_10898, aux_sym_1877 aux_sym_7597, prod_mul_distrib, prod_eq_lem_128 (X := Bool) fun _ => auxDef_8048 _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma sum_prod_lem_25 (m) : ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b (aux_sym_8869 m) θ (y b) σ t =
    m.elim (hat S.P · (auxDef_6893 y t)) (S.G · (auxDef_6893 y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [sum_prod_lem_31 S y (fun _ => _), prod_eq_lem_128, forall_const]
    rw [sum_lem_109 c fun f₁ t₁ => ∑ θ, ∏ b, sumDef_44 S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← sum_prod_eq_lem_35]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_prod_lem_7 S y (fun _ => _), prod_eq_lem_128, forall_const, sum_eq_lem_341, Sum.elim_inr]

abbrev auxDef_6311 (x w : ℕ) (h : Bool) : Bool × (aux_sym_5109 x w ⊕ AuxStruct242 x w) ⊕ Bool × aux_sym_5109 x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma prod_lem_101 (h : Bool) (m : Bool × Fin (x + 2) → F) :
    AuxNs200 (auxDef_6311 x w h) 0 fun Y => ∏ b, aux_sym_294 (aux_sym_8471 m fun q => Y (.inl (b, .inr q))) :=
  ((AuxNs200.aux_decl_100 fun b => AuxNs200.aux_decl_100 fun q : AuxStruct242 x w => aux_lem_22859 (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => aux_sym_294 (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_eq_lem_128, aux_sym_8471]

lemma sum_prod_lem_19 (h : Bool) (c : Fin (x + 1)) : AuxNs200 (auxDef_6311 x w h) ((x + 1 - aux_sym_205 c h) * w + w) fun Y =>
    ∑ θ, ∏ b, sumDef_44 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (aux_sym_7287 c q))))
      (fun q => Y (.inl (b, .inr (aux_sym_5598 c q)))) fun q => Y (.inr q) := by
  refine (card_sum_lem_15 (b := (x + 1 - aux_sym_205 c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have aux_sym_5555 := aux_lem_17937 (sd := auxDef_6311 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (aux_sym_7287 c q)))
    (fun q => .inl (true, .inr (aux_sym_5598 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have aux_sym_5336 := fun f₀ => aux_lem_27114 (sd := auxDef_6311 x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (aux_sym_5598 c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have h_step_2715 := fun f₀ => aux_lem_17937 (sd := auxDef_6311 x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (aux_sym_7287 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((aux_sym_5555.mul (card_sum_lem_15 fun f₀ => (aux_sym_5336 f₀).mul (h_step_2715 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [aux_sym_205, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have aux_sym_3657 := fun t₀ => aux_lem_27114 (sd := auxDef_6311 x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (aux_sym_7287 c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have h_step_6830 := fun t₀ => aux_lem_17937 (sd := auxDef_6311 x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (aux_sym_5598 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((aux_sym_5555.mul (card_sum_lem_15 fun t₀ => (h_step_6830 t₀).mul (aux_sym_3657 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [aux_sym_205, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma aux_lem_2366 (h : Bool) (G : (Fin 4 → aux_sym_5109 x w → F) → aux_sym_7418) : AuxNs200 (auxDef_6311 x w h) (x * w) fun Y =>
    G (auxDef_6893 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (aux_sym_5109 x w → F) → (Bool × aux_sym_5109 x w → F) → (aux_sym_5109 x w → F) → aux_sym_7418) =>
    (card_lem_11 (sd := auxDef_6311 x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      aux_lem_27114 (fun q : Bool × aux_sym_5109 x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma aux_lem_22768 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → aux_sym_5109 x w → F} {σ : (ι → F) → AuxStruct242 x w → F}
    {t : (ι → F) → Bool × aux_sym_5109 x w → F} (hu : ∀ k, aux_sym_9419 (u · k)) (hθ : ∀ k, aux_sym_9419 (θ · k)) (hy : ∀ k, aux_sym_9419 (y · k))
    (hσ : ∀ k, aux_sym_9419 (σ · k)) (ht : ∀ k, aux_sym_9419 (t · k)) :
    aux_sym_9917 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => aux_sym_10898 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((card_lem_125 (fun j => hu (.inl j)) hθ).mul (aux_sym_9917.aux_decl_8 (card_lem_107 fun q : AuxStruct242 x w =>
    aux_sym_8141 (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (card_lem_147 (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [aux_lem_7699 S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      aux_lem_7115 S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_le_lem_292 (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (AuxStruct242 x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma aux_le_lem_4617 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => auxDef_6259 c (h, c')) ≤ 1 := by
  simp [wt, auxDef_6259, aux_iff_lem_97, filter_eq]

private lemma aux_eq_lem_14847 {c θ y f₁ t₁ t} :
    sumDef_44 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma aux_eq_lem_7497 {h z y t} : auxDef_11882 S h true z y t = aux_sym_294 (z = y) := (rfl)
private lemma aux_eq_lem_14247 {u θ y σ t t'} : aux_sym_10898 S true u θ y σ t = aux_sym_10898 S true u θ y σ t' := by
  simp only [aux_sym_10898, aux_eq_lem_14847, aux_eq_lem_7497]

include S in
theorem aux_lem_32157 (hs : w ≤ s) : sumProdDef_10 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have aux_sym_10171 := fun b => aux_lem_22768 S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _)
    (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) fun _ => .aux_sym_353 _
  refine ⟨_, fun b => (aux_sym_10171 b).1, fun b => (aux_sym_10171 b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact aux_eq_lem_14247 S
  · obtain ⟨h1, h2, n, e⟩ := aux_eq_lem_8507 S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := aux_eq_lem_6724 e
    · simp [aux_le_lem_4617, aux_eq_zero_lem_1395, card_eq_lem_61 none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [card_eq_lem_61 _ (Fin.castSucc_injective x), aux_eq_lem_12901]
  · have := S.aux_sym_9805 (auxDef_6893 y t)
    convert this using 1
    · simp [auxDef_6893, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_eq_lem_922 fun u => aux_sym_294 (aux_sym_10362 (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b u θ (y b) σ t).symm.trans ?_
      rw [sum_eq_lem_932 aux_sym_7597 fun u h => ?_]
      · simp only [sum_prod_lem_25, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [aux_sym_8869, Sum.elim_inl, Sum.elim_inr, aux_iff_lem_146, sum_eq_lem_34]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (aux_eq_lem_8507 S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = aux_sym_8869 n
    swap
    · refine AuxNs200.aux_sym_256.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (aux_eq_lem_8507 S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := aux_eq_lem_6724 e
    · refine (((prod_lem_101 h _).mul (sum_prod_lem_19 S h c)).mono (le_of_eq ?_)).congr fun Y => sum_prod_lem_31 S ..
      simp only [auxDef_6259, aux_iff_lem_97, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((prod_lem_101 h _).mul (aux_lem_2366 h (S.G h'))).mono ?_).congr fun Y => sum_prod_lem_7 S ..
      simp

end
end aux_sym_4249.AuxNs385.AuxNs4452
