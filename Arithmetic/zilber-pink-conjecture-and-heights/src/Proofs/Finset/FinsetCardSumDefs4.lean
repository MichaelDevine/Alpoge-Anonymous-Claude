module

public import Proofs.Finset.FinsetCardSum80
public import Proofs.Finset.FinsetCardSum73
public import Proofs.Finset.FinsetCardLe19
import Proofs.ZMod.ZmodFinsetCard18
import Proofs.Matrix.MatrixSubmoduleLinearMap50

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

variable {ι κ κ' : Type} {T : ℕ}

structure AuxNs6451 where
  aux_sym_2 : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add AuxNs6451 := ⟨fun p q => ⟨p.aux_sym_2 + q.aux_sym_2, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def AuxNs6451.Le (p q : AuxNs6451) : Prop := p.aux_sym_2 ≤ q.aux_sym_2 ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def aux_decl_351 {S : Type} (z : zmodDef T → ι → F) (a b : zmodDef T → S → F) : zmodDef T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (aux_sym_2504 : Frame) (h i : ℕ) (p : AuxNs6451) [Fintype ι] (f : (zmodDef T → ι → F) → aux_sym_7418) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (zmodDef T → ι ⊕ Bool × S → F) → aux_sym_7418),
    card S ≤ p.S ∧ auxDef_2463 p.s p.α B ∧
    (∀ x, aux_sym_2804 aux_sym_2504.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ AuxNs6840 0 (i + p.aux_sym_2) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + aux_sym_2504.s ≤ h →
      aux_sym_4500 aux_sym_2504 h i p.aux_sym_2 c (fun z (a b : zmodDef T → S → F) => f z * aux_sym_294 (a = b))
        fun z a b => B (aux_decl_351 z a b)

def AuxNs5492 (s α a : ℕ) (f : (zmodDef T → ι → F) → aux_sym_7418) (g : (zmodDef T → κ → F) → aux_sym_7418) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zmodDef T → ι ⊕ A → F) → aux_sym_7418) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @auxDef_2463 Val.aux_sym_209 _ _ s α L ∧ (∀ x, AuxNs5954 (L x)) ∧ (∀ k, aux_sym_9419 (r · k)) ∧
    ∀ x, f x = ∑ u : zmodDef T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def prodDef_5 {Q J AuxStruct224 Kv : Type} [Fintype Q] (x : zmodDef T → Q × J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : aux_sym_7418 :=
  ∏ g, ∏ q, aux_sym_7730 fun p => x g (q, p)
def prodDef_32 {Q J AuxStruct224 Kv : Type} [Fintype Q] (x : zmodDef T → Q × J × (AuxStruct224 ⊕ Kv) → F) : aux_sym_7418 :=
  ∏ g, ∏ q, AuxNs288 fun p => x g (q, p)
def auxDef_5452 {J AuxStruct224 Kv : Type} (x : zmodDef T → J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : aux_sym_7418 :=
  aux_sym_7730 (J := zmodDef T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (zmodDef T → ι → F) → aux_sym_7418) (g : (zmodDef T → κ → F) → aux_sym_7418) (x : zmodDef T → ι ⊕ κ → F) : aux_sym_7418 :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (aux_sym_2504 : Frame) (T h i : ℕ) (p : AuxNs6451)
def aux_sym_207 (W N τ v : ℕ) : Prop :=
  ∀ (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card AuxStruct224 ≤ τ → card Kv ≤ v →
    Box aux_sym_2504 h i p (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
def aux_sym_5273 (W N b : ℕ) : Prop := ∀ (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card AuxStruct224 + card Kv ≤ b →
    Box aux_sym_2504 h i p (prodDef_32 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
def aux_sym_9382 (N τ v : ℕ) : Prop := ∀ (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
  card J ≤ N → card AuxStruct224 ≤ τ → card Kv ≤ v →
    Box aux_sym_2504 h i p (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
end

def auxDef_835 (V : Val) (aux_sym_2504 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  aux_sym_2504.Flat i₀ i₁ h ∧ aux_sym_2504.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, auxDef_6598 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.AuxNs346 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ aux_sym_2504.D

private lemma AuxNs6451.aux_eq_lem_260 (p q : AuxNs6451) :
    p + q = ⟨p.aux_sym_2 + q.aux_sym_2, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418}
  {k : (zmodDef T → κ' → F) → aux_sym_7418}
lemma AuxNs5492.mono (H : AuxNs5492 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    AuxNs5492 s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.aux_sym_209
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma AuxNs5492.trans (H : AuxNs5492 s α a f g) (H' : AuxNs5492 s' α' a' g k) :
    AuxNs5492 (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.aux_sym_209
  have hφ : ∀ j, aux_sym_9419 ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).aux_sym_9758 _
    | .inr b => aux_sym_9419.aux_sym_353 (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.aux_sym_9758 _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => aux_lem_21463 (hr' j) hφ, fun x => ?_⟩
  rw [e, sum_eq_lem_218]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma AuxNs5492.comp (r : (ι → F) → κ → F) (hr : ∀ j, aux_sym_9419 (r · j)) :
    AuxNs5492 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.aux_sym_209
  refine ⟨Empty, inferInstance, fun x => ∏ g : zmodDef T, (1 : aux_sym_7418), fun y => r (y ∘ Sum.inl), by simp,
    aux_sym_4497.aux_decl_367 aux_lem_2250, fun _ => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_62, fun k => (hr k).aux_sym_9758 _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {aux_sym_2504 : Frame} {h i i₁ : ℕ} {p q : AuxNs6451}
private lemma Box.aux_lem_13769 (H : Box aux_sym_2504 h i p f) (e : p.Le q) (he : q.aux_sym_2 = p.aux_sym_2) : Box aux_sym_2504 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box aux_sym_2504 h i p f) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) :
    Box aux_sym_2504 h i q f := by
  have e1 := e.1
  refine Box.aux_lem_13769 (p := {p with aux_sym_2 := q.aux_sym_2}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.aux_sym_2 = p.aux_sym_2 + (q.aux_sym_2 - p.aux_sym_2) := by omega
  show aux_sym_4500 aux_sym_2504 h i q.aux_sym_2 c _ _
  rw [hk]
  exact (hR c hc).trans (aux_sym_4500.aux_decl_60 (hF.aux_sym_60 (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box aux_sym_2504 h i p f) (e : ∀ x, f' x = f x) : Box aux_sym_2504 h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.aux_decl_157 (H : @auxDef_2463 Val.aux_sym_209 _ _ s α f) (hf : ∀ x, AuxNs5954 (f x)) :
    Box aux_sym_2504 h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (aux_sym_4497.aux_lem_31319 H).aux_sym_9758 _,
    fun x => ⟨by simpa using (hf _).aux_sym_9458, (hf _).aux_sym_2⟩, fun c _ =>
      (aux_sym_4500.aux_sym_169 (fun z (a b : zmodDef T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def auxDef_2618 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma aux_eq_lem_12234 (z : zmodDef T → ι → F) (a b : zmodDef T → S ⊕ S' → F) (g : zmodDef T) :
    aux_decl_351 z a b g ∘ auxDef_2618 = aux_decl_351 z (auxDef_8573 _ S S' a).1 (auxDef_8573 _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma aux_lem_32737 (w : zmodDef T → κ → F) (z : zmodDef T → ι → F) (a b : zmodDef T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => aux_decl_351 z a b g (.inr (p.1, .inr p.2))) =
      aux_decl_351 w (auxDef_8573 _ S S' a).2 (auxDef_8573 _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.aux_lem_140 {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (zmodDef T → (ι ⊕ Bool × S) ⊕ A → F) → aux_sym_7418)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, aux_sym_9419 (r · j)) (hL : auxDef_2463 s α L)
    (hn : ∀ x, aux_sym_2804 aux_sym_2504.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ AuxNs6840 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + aux_sym_2504.s ≤ h →
      aux_sym_4500 aux_sym_2504 h i e c (fun z (a b : zmodDef T → S → F) => f z * aux_sym_294 (a = b))
      fun z a b => ∑ u : zmodDef T → A → F, L (fun g => Sum.elim (aux_decl_351 z a b g) (u g)) *
        g fun h => r (Sum.elim (aux_decl_351 z a b h) (u h))) (H' : Box aux_sym_2504 h (i + e) p g) :
    Box aux_sym_2504 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, aux_sym_9419 ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map auxDef_2618 id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).aux_sym_9758 _
    | .inr q => aux_sym_9419.aux_sym_353 (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : zmodDef T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map auxDef_2618 id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map auxDef_2618 id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [AuxNs6451.aux_eq_lem_260, Fintype.card_sum]; omega,
    ((hL.aux_sym_9758 _).mul (hB.comp _ hφ)).aux_sym_39.mono (by simp only [AuxNs6451.aux_eq_lem_260]; omega)
      (by simp only [AuxNs6451.aux_eq_lem_260]; omega) fun _ _ => rfl,
    fun x => ⟨?_, AuxNs6840.aux_sym_39 fun u _ => ((hn _).2.mono le_rfl (by simp only [AuxNs6451.aux_eq_lem_260]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [AuxNs6451.aux_eq_lem_260]; omega))⟩, fun c hc => ?_⟩
  · refine (sum_le_of_finset_lem_74 _ _).trans ((card_sum_le_lem_62 (m := m + p.cm) fun u =>
      (aux_le_lem_2103 (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [AuxNs6451.aux_eq_lem_260]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + aux_sym_2504.s ≤ h := by simpa only [AuxNs6451.aux_eq_lem_260] using hc
  have h1 := ((H c (by omega)).aux_sym_287 (zmodDef T → S' → F)).aux_lem_512 (auxDef_8573 (zmodDef T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).aux_sym_234
    (fun z (a b : zmodDef T → S → F) (u : zmodDef T → A → F) => L fun g => Sum.elim (aux_decl_351 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (aux_decl_351 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => card_sum_le_lem_62 fun _ => (hn _).1).aux_lem_512 (auxDef_8573 (zmodDef T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [aux_eq_lem_1262, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (aux_decl_351 z a b g) u ∘ Sum.map auxDef_2618 id =
      Sum.elim (aux_decl_351 z (auxDef_8573 _ S S' a).1 (auxDef_8573 _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : AuxNs5492 s α a f g) (H' : Box aux_sym_2504 h i p g) :
    Box aux_sym_2504 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.aux_lem_13769 (Box.aux_lem_140 (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).aux_sym_9758 _) ((aux_sym_4497.aux_lem_31319 hL).aux_sym_9758 _)
    (fun x => ⟨by simpa using (hs _).aux_sym_9458, (hs _).aux_sym_2⟩)
    (fun c _ => (aux_sym_4500.aux_sym_169 _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (aux_decl_351 z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [AuxNs6451.Le, AuxNs6451.aux_eq_lem_260, Fintype.card_empty]; omega
  · simp only [AuxNs6451.aux_eq_lem_260]; omega
lemma Box.both (H : Box aux_sym_2504 h i p f) (H' : Box aux_sym_2504 h (i + p.aux_sym_2) q g) (hf : ∀ x, AuxNs5954 (f x))
    (hg : ∀ x, AuxNs5954 (g x)) (hF : aux_sym_2504.Flat i (i + (p.aux_sym_2 + q.aux_sym_2)) h) :
    Box aux_sym_2504 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.aux_lem_13769 (Box.aux_lem_140 (A := Empty) (S := S) (e := p.aux_sym_2) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => aux_sym_9419.aux_sym_353 _) (hB.aux_sym_9758 _) (fun x => hn _)
    (fun c hc => ((hR c hc).aux_sym_194 (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [AuxNs385.both]; exact mul_right_comm _ _ _)
    | (simp only [AuxNs6451.Le, AuxNs6451.aux_eq_lem_260, Fintype.card_empty]; omega)
    | (simp only [AuxNs6451.aux_eq_lem_260]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.aux_sym_287 (H : Box aux_sym_2504 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (zmodDef T → ι ⊕ Bool × S → F) → aux_sym_7418, auxDef_2463 (p.s + card S) p.α B ∧
    (∀ x, aux_sym_2804 aux_sym_2504.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ AuxNs6840 0 (i + p.aux_sym_2) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + aux_sym_2504.s ≤ h →
      aux_sym_4500 aux_sym_2504 h i p.aux_sym_2 c (fun z (a b : zmodDef T → S → F) => f z * aux_sym_294 (a = b))
        fun z a b => B (aux_decl_351 z a b) := by
  obtain ⟨S₀, _, B, h_step_11691, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (h_step_11691.trans hS)
  let E : (zmodDef T → S → F) ≃ (zmodDef T → S₀ → F) × (zmodDef T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (auxDef_8573 _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      aux_sym_294 ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.aux_sym_9758 _).mul (card_eq_lem_187 _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(aux_le_lem_2103 (hn _).1 ((aux_le_lem_3759 _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (AuxNs5954.aux_sym_294 _).aux_sym_2⟩,
    fun c hc => (((hR c hc).aux_sym_287 (zmodDef T → {s // s ∉ Set.range em} → F)).aux_lem_512 E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← aux_eq_lem_1262, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end aux_sym_4249.AuxNs385
