module
public import Proofs.Finset.FinsetCardOptionIff7
public import Proofs.Finset.FinsetCardSum85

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
  · have hΨ : aux_sym_9917 D i (s + s + s) fun v : (ι ⊕ aux_sym_5109 c w) ⊕ aux_sym_5109 (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.fld_673 c 0 (fun k => (hθ ((), k)).aux_sym_9758 _) (fun k => (hy k).aux_sym_9758 _) (fun q => aux_sym_9419.aux_sym_353 _) fun q => aux_sym_9419.aux_sym_353 _).mul
        (S.fld_673 c 1 (fun k => (hθ ((), k)).aux_sym_9758 _) (fun k => (ht (false, k)).aux_sym_9758 _) (fun q => aux_sym_9419.aux_sym_353 _)
          fun k => (ht₁ k).aux_sym_9758 _)).mul
        (S.fld_673 c 3 (fun k => (hθ ((), k)).aux_sym_9758 _) (fun k => (ht (true, k)).aux_sym_9758 _) (fun k => (hf k).aux_sym_9758 _)
          fun q => aux_sym_9419.aux_sym_353 _)
    refine hΨ.aux_sym_39.aux_sym_39.mono ?_ fun u => rfl
    simp only [aux_sym_5109, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.fld_673 c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma aux_lem_7115 (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → aux_sym_5109 x w → F} {t : (ι → F) → Bool × aux_sym_5109 x w → F}
    (hz : ∀ k, aux_sym_9419 (z · k)) (hy : ∀ k, aux_sym_9419 (y · k)) (ht : ∀ k, aux_sym_9419 (t · k)) :
    aux_sym_9917 D i ((x + 4) * s) fun u => auxDef_11882 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.aux_lem_4620 h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (aux_sym_9917.aux_decl_8 (card_eq_lem_35 hz hy)).mono (by simp only [aux_sym_5109, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma sum_prod_eq_lem_35 (c : Fin (x + 1)) (y : Bool → aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, sumDef_44 S c b θ (y b) f₁ t₁ t = hat S.P c (auxDef_6893 y t) := by
  simp only [hat, Fintype.prod_bool, sumDef_44, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma sum_prod_eq_lem_45 (h : Bool) (y : Bool → aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) :
    ∑ z, ∏ b, auxDef_11882 S h b z (y b) t = S.G h (auxDef_6893 y t) := by
  simp only [Fintype.prod_bool, auxDef_11882, Bool.cond_true, Bool.cond_false, sum_eq_lem_921]
  rfl

def aux_sym_205 (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def auxDef_6259 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := aux_sym_294 (aux_sym_205 c q.1 = q.2)
def aux_sym_8471 (m : Bool × Fin (x + 2) → F) (σ : AuxStruct242 x w → F) : Prop := ∀ q : AuxStruct242 x w, m (q.1, q.2.1) = 0 → σ q = 0
def aux_sym_7287 (c : Fin (x + 1)) (q : aux_sym_5109 c w) : AuxStruct242 x w := (true, ⟨aux_sym_205 c true, q⟩)
def aux_sym_5598 (c : Fin (x + 1)) (q : aux_sym_5109 (x + 1 - c) w) : AuxStruct242 x w := (false, ⟨aux_sym_205 c false, q⟩)

lemma sum_lem_109 (c : Fin (x + 1)) (H : (aux_sym_5109 c w → F) → (aux_sym_5109 (x + 1 - c) w → F) → aux_sym_7418) :
    ∑ σ : AuxStruct242 x w → F, aux_sym_294 (aux_sym_8471 (auxDef_6259 c) σ) * H (fun q => σ (aux_sym_7287 c q)) (fun q => σ (aux_sym_5598 c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (aux_sym_7287 (w := w) c) (aux_sym_5598 c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [aux_sym_7287, aux_sym_5598] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : AuxStruct242 x w → F,
      aux_sym_8471 (auxDef_6259 c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (aux_sym_7287 c) (aux_sym_5598 c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [auxDef_6259, aux_sym_9533, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : AuxStruct242 x w → F, aux_sym_294 (∀ q, (¬ ∃ a, Sum.elim (aux_sym_7287 c) (aux_sym_5598 c) a = q) → σ q = 0) *
        (fun g : aux_sym_5109 c w ⊕ aux_sym_5109 (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (aux_sym_7287 c) (aux_sym_5598 c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [aux_eq_lem_4920 (key σ)]; rfl
    _ = ∑ g : aux_sym_5109 c w ⊕ aux_sym_5109 (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) := 
        sum_eq_lem_564 (0 : F) _ hp fun g : aux_sym_5109 c w ⊕ aux_sym_5109 (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [sum_eq_lem_922]; rfl
lemma sum_eq_lem_341 (r : aux_sym_7418) : ∑ σ : AuxStruct242 x w → F, aux_sym_294 (aux_sym_8471 0 σ) * r = r := by
  calc ∑ σ : AuxStruct242 x w → F, aux_sym_294 (aux_sym_8471 0 σ) * r = ∑ σ : AuxStruct242 x w → F, aux_sym_294 (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [aux_eq_lem_4920 (show aux_sym_8471 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := sum_eq_lem_921 0 fun _ => r
lemma card_le_lem_292 : card (AuxStruct242 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (aux_sym_5109 c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [aux_sym_5109, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def aux_sym_8869 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (aux_sym_252 none fun _ : Unit => Fin.last x) (auxDef_6259 c))
    fun h => Sum.elim (aux_sym_252 (some h) Fin.castSucc) 0
lemma aux_eq_lem_6724 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma aux_sym_7597 : (aux_sym_8869 (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [aux_sym_8869, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := aux_eq_lem_6724 e
  · have h1 := congrFun e2 (true, aux_sym_205 c true)
    simp only [auxDef_6259, aux_eq_lem_14101] at h1
    have h2 := aux_iff_lem_97.1 h1.symm
    simp only [aux_sym_205, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (aux_eq_lem_13642 e1) (by simp)
  · exact absurd (aux_eq_lem_13642 e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (aux_eq_lem_13642 e1))

def aux_sym_10898 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : aux_sym_5109 x w → F) (σ : AuxStruct242 x w → F) (t : Bool × aux_sym_5109 x w → F) : aux_sym_7418 :=
  aux_sym_294 (auxDef_8048 (fun j => u (.inl j)) θ) * aux_sym_294 (aux_sym_8471 (fun j => u (.inr j)) σ) * aux_sym_357 aux_sym_8869 u
    (Sum.elim (fun c => sumDef_44 S c b (aux_sym_4525 (fun _ => Fin.last x) θ) y (fun q => σ (aux_sym_7287 c q)) (fun q => σ (aux_sym_5598 c q)) t)
      fun h => auxDef_11882 S h b (aux_sym_4525 Fin.castSucc θ) y t)

lemma aux_eq_lem_8507 {b u θ y σ t} (h : aux_sym_10898 S b u θ y σ t ≠ 0) :
    auxDef_8048 (fun j => u (.inl j)) θ ∧ aux_sym_8471 (fun j => u (.inr j)) σ ∧ ∃ m, u = aux_sym_8869 m := by
  unfold aux_sym_10898 at h
  exact ⟨aux_lem_23864 (left_ne_zero_of_mul (left_ne_zero_of_mul h)), aux_lem_23864 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    aux_eq_lem_8407 (right_ne_zero_of_mul h)⟩

variable (y : Bool → aux_sym_5109 x w → F) (σ : Bool → AuxStruct242 x w → F) (t : Bool × aux_sym_5109 x w → F)
lemma sum_prod_lem_31 (c) : ∑ θ, ∏ b, aux_sym_10898 S b (aux_sym_8869 (.inl c)) θ (y b) (σ b) t =
    (∏ b, aux_sym_294 (aux_sym_8471 (auxDef_6259 c) (σ b))) *
      ∑ θ, ∏ b, sumDef_44 S c b θ (y b) (fun q => σ b (aux_sym_7287 c q)) (fun q => σ b (aux_sym_5598 c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← sum_eq_lem_608 (w := w) none he fun z => ∏ b, sumDef_44 S c b z (y b) (fun q => σ b (aux_sym_7287 c q)) (fun q => σ b (aux_sym_5598 c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, aux_sym_10898 S b (aux_sym_8869 (.inl c)) θ (y b) (σ b) t = aux_sym_294 (auxDef_8048 (aux_sym_252 none fun _ : Unit => Fin.last x) θ) *
      aux_sym_294 (aux_sym_8471 (auxDef_6259 c) (σ b)) *
        sumDef_44 S c b (aux_sym_4525 (fun _ => Fin.last x) θ) (y b) (fun q => σ b (aux_sym_7287 c q)) (fun q => σ b (aux_sym_5598 c q)) t := by
    intro b; rw [aux_sym_10898, aux_sym_1877 aux_sym_7597]; rfl
  have aux_sym_5952 : (aux_sym_294 (auxDef_8048 (aux_sym_252 none fun _ : Unit => Fin.last x) θ) : aux_sym_7418) =
      aux_sym_294 (auxDef_8048 (aux_sym_252 none fun _ : Unit => Fin.last x) θ) * aux_sym_294 (auxDef_8048 (aux_sym_252 none fun _ : Unit => Fin.last x) θ) := by
    rw [aux_eq_lem_2442, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [aux_sym_5952]
  ring
lemma sum_prod_lem_7 (h) : ∑ θ, ∏ b, aux_sym_10898 S b (aux_sym_8869 (.inr h)) θ (y b) (σ b) t =
    (∏ b, aux_sym_294 (aux_sym_8471 0 (σ b))) * S.G h (auxDef_6893 y t) := by
  rw [← sum_prod_eq_lem_45, ← sum_eq_lem_608 (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, auxDef_11882 S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, aux_sym_10898 S b (aux_sym_8869 (.inr h)) θ (y b) (σ b) t = aux_sym_294 (auxDef_8048 (aux_sym_252 (some h) Fin.castSucc) θ) *
      aux_sym_294 (aux_sym_8471 0 (σ b)) * auxDef_11882 S h b (aux_sym_4525 Fin.castSucc θ) (y b) t := by
    intro b; rw [aux_sym_10898, aux_sym_1877 aux_sym_7597]; rfl
  have aux_sym_5952 : (aux_sym_294 (auxDef_8048 (aux_sym_252 (some h) Fin.castSucc) θ) : aux_sym_7418) =
      aux_sym_294 (auxDef_8048 (aux_sym_252 (some h) Fin.castSucc) θ) * aux_sym_294 (auxDef_8048 (aux_sym_252 (some h) Fin.castSucc) θ) := by
    rw [aux_eq_lem_2442, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [aux_sym_5952]
  ring

lemma sum_prod_lem_25 (m) : ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b (aux_sym_8869 m) θ (y b) σ t =
    m.elim (hat S.P · (auxDef_6893 y t)) (S.G · (auxDef_6893 y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : AuxStruct242 x w → F, ∑ θ, ∏ b, aux_sym_10898 S b (aux_sym_8869 (.inl c)) θ (y b) σ₀ t = aux_sym_294 (aux_sym_8471 (auxDef_6259 c) σ₀) *
        ∑ θ, ∏ b, sumDef_44 S c b θ (y b) (fun q => σ₀ (aux_sym_7287 c q)) (fun q => σ₀ (aux_sym_5598 c q)) t := fun σ₀ => by
      rw [sum_prod_lem_31 S y (fun _ => σ₀) t c, Fintype.prod_bool, aux_eq_lem_2442, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_lem_109 c fun f t₁ => ∑ θ, ∏ b, sumDef_44 S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← sum_prod_eq_lem_35]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : AuxStruct242 x w → F, ∑ θ, ∏ b, aux_sym_10898 S b (aux_sym_8869 (.inr h)) θ (y b) σ₀ t =
        aux_sym_294 (aux_sym_8471 0 σ₀) * S.G h (auxDef_6893 y t) := fun σ₀ => by
      rw [sum_prod_lem_7 S y (fun _ => σ₀) t h, Fintype.prod_bool, aux_eq_lem_2442, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_eq_lem_341, Sum.elim_inr]

abbrev auxDef_6311 (x w : ℕ) (h : Bool) : Bool × (aux_sym_5109 x w ⊕ AuxStruct242 x w) ⊕ Bool × aux_sym_5109 x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma prod_lem_101 (h : Bool) (m : Bool × Fin (x + 2) → F) :
    AuxNs200 (auxDef_6311 x w h) 0 fun Y => ∏ b, aux_sym_294 (aux_sym_8471 m fun q => Y (.inl (b, .inr q))) := by
  refine (AuxNs200.aux_decl_100 (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine AuxNs200.congr ((AuxNs200.aux_decl_100 (b := fun _ => 0) fun q : AuxStruct242 x w =>
    AuxNs200.aux_decl_367 (T := fun Y => aux_sym_294 (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (auxDef_6311 x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [prod_eq_lem_128]; rfl

lemma sum_prod_lem_19 (h : Bool) (c : Fin (x + 1)) : AuxNs200 (auxDef_6311 x w h) ((x + 1 - aux_sym_205 c h) * w + w) fun Y =>
    ∑ θ, ∏ b, sumDef_44 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (aux_sym_7287 c q))))
      (fun q => Y (.inl (b, .inr (aux_sym_5598 c q)))) fun q => Y (.inr q) := by
  refine (card_sum_lem_15 (b := (↑x + 1 - ↑↑(aux_sym_205 c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := aux_lem_17937 (sd := auxDef_6311 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (aux_sym_7287 c q)))
    (fun q => .inl (true, .inr (aux_sym_5598 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : aux_sym_5109 c w → F =>
      (aux_lem_27114 (sd := auxDef_6311 x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (aux_sym_5598 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (aux_lem_17937 (sd := auxDef_6311 x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (aux_sym_7287 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : aux_sym_5109 (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine AuxNs200.congr (((card_sum_lem_15 A).mul B).mono ?_) fun Y => ?_
    · simp only [aux_sym_205, Bool.cond_false, aux_sym_5109, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, sumDef_44, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : aux_sym_5109 (x + 1 - c) w → F =>
      (aux_lem_27114 (sd := auxDef_6311 x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (aux_sym_7287 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (aux_lem_17937 (sd := auxDef_6311 x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (aux_sym_5598 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : aux_sym_5109 c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine AuxNs200.congr (((card_sum_lem_15 A).mul B).mono ?_) fun Y => ?_
    · simp only [aux_sym_205, Bool.cond_true, aux_sym_5109, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, sumDef_44, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma aux_lem_2366 (h : Bool) (G : (Fin 4 → aux_sym_5109 x w → F) → aux_sym_7418) : AuxNs200 (auxDef_6311 x w h) (x * w) fun Y =>
    G (auxDef_6893 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (AuxNs200.congr (card_lem_11 (T := fun u Y => G (auxDef_6893 (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : aux_sym_5109 x w => .inr (h, q)) true (by simp [auxDef_6311])
      fun u => AuxNs200.aux_decl_367 false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [aux_sym_5109])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × aux_sym_5109 x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [auxDef_6311, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma aux_lem_22768 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → aux_sym_5109 x w → F} {σ : (ι → F) → AuxStruct242 x w → F}
    {t : (ι → F) → Bool × aux_sym_5109 x w → F} (hu : ∀ k, aux_sym_9419 (u · k)) (hθ : ∀ k, aux_sym_9419 (θ · k)) (hy : ∀ k, aux_sym_9419 (y · k))
    (hσ : ∀ k, aux_sym_9419 (σ · k)) (ht : ∀ k, aux_sym_9419 (t · k)) :
    aux_sym_9917 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => aux_sym_10898 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((card_lem_125 (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (aux_sym_9917.aux_decl_8 (card_lem_107 fun q : AuxStruct242 x w => aux_sym_8141 (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (card_lem_147 (s := (x + 4) * s) (aux_sym_1923 := aux_sym_8869) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact aux_lem_7699 S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact aux_lem_7115 S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := card_le_lem_292 (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × aux_sym_5109 c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma aux_le_lem_4617 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => auxDef_6259 c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxDef_6259, aux_iff_lem_97] at ha hb
  exact ha.symm.trans hb

private lemma aux_eq_lem_14847 {c θ y f₁ t₁ t} :
    sumDef_44 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma aux_eq_lem_7497 {h z y t} : auxDef_11882 S h true z y t = aux_sym_294 (z = y) := (rfl)
private lemma aux_eq_lem_14247 {u θ y σ t t'} : aux_sym_10898 S true u θ y σ t = aux_sym_10898 S true u θ y σ t' := by
  simp only [aux_sym_10898, aux_eq_lem_14847, aux_eq_lem_7497]

include S in
theorem aux_lem_32157 (hs : w ≤ s) : sumProdDef_10 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, aux_sym_9917 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (aux_sym_5109 x w ⊕ AuxStruct242 x w) ⊕ Bool × aux_sym_5109 x w → F =>
      aux_sym_10898 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => aux_lem_22768 S hs b (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _)
      fun _ => aux_sym_9419.aux_sym_353 _
  refine ⟨fun b v => aux_sym_10898 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => aux_eq_lem_14247 S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change aux_sym_10898 S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨aux_sym_5952, hD, aux_sym_1403, hmo⟩ := aux_eq_lem_8507 S hA
    refine ⟨fun j k hj => aux_sym_5952 (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases aux_sym_1403 with c | h <;> obtain ⟨rfl, rfl⟩ := aux_eq_lem_6724 hmo
    · exact ⟨aux_le_lem_4617 c, by rw [aux_eq_zero_lem_1395]; omega, by rw [card_eq_lem_61 none (fun _ _ _ => rfl), aux_eq_zero_lem_1395]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [aux_eq_lem_12901], by rw [card_eq_lem_61 (some h) (Fin.castSucc_injective x), aux_eq_lem_12901]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (auxDef_6893 y t 0 = auxDef_6893 y t 2 ∧ auxDef_6893 y t 1 = auxDef_6893 y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (AuxNs2322 D i p _) (funext fun st => ?_)).mpr (S.aux_sym_9805 (auxDef_6893 y t))
    calc _ = ∑ a, ∑ m, aux_sym_294 (aux_sym_10362 a st) * ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          aux_sym_294 (aux_sym_10362 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b u θ (y b) σ t :=
          (sum_eq_lem_922 fun u => aux_sym_294 (aux_sym_10362 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b u θ (y b) σ t).symm
      _ = ∑ aux_sym_1403, aux_sym_294 (aux_sym_10362 (fun j => aux_sym_8869 aux_sym_1403 (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, aux_sym_10898 S b (aux_sym_8869 aux_sym_1403) θ (y b) σ t :=
          sum_eq_lem_932 aux_sym_7597 fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, aux_sym_1403, hmo⟩ := aux_eq_lem_8507 S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨aux_sym_1403, hmo⟩
      _ = ∑ c, aux_sym_294 (none = st) * hat S.P c (auxDef_6893 y t) + ∑ h, aux_sym_294 (some h = st) * S.G h (auxDef_6893 y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [sum_prod_lem_25]
            exact congrArg (· * _) (aux_eq_lem_4920 (aux_iff_lem_146 (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [sum_prod_lem_25]
            exact congrArg (· * _) (aux_eq_lem_4920 (aux_iff_lem_146 (t := some h) (e := Fin.castSucc)))
      _ = _ := sum_eq_lem_34 st _ _
  · by_cases hu : ∃ aux_sym_1403, Sum.elim a m = aux_sym_8869 aux_sym_1403
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := aux_eq_lem_6724 hmo
      · refine AuxNs200.congr (((prod_lem_101 h (auxDef_6259 c)).mul (sum_prod_lem_19 S h c)).mono ?_) fun Y =>
          sum_prod_lem_31 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if auxDef_6259 c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (aux_sym_205 c h : ℕ) * w := by
          simp only [auxDef_6259, aux_iff_lem_97]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine AuxNs200.congr (((prod_lem_101 h 0).mul (aux_lem_2366 h (S.G h'))).mono ?_) fun Y =>
          sum_prod_lem_7 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine AuxNs200.congr AuxNs200.aux_sym_256 fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra aux_sym_8036
      exact hu (aux_eq_lem_8507 S aux_sym_8036).2.2

end
end aux_sym_4249.AuxNs385.AuxNs4452
