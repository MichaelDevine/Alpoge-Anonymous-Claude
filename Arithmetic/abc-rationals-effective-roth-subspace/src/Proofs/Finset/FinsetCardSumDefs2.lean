module

public import Proofs.Finset.FinsetCardSum40
public import Proofs.Finset.FinsetCardSum28
public import Proofs.Finset.FinsetCardLe3
import Proofs.Finset.FinsetCardSum22
import Proofs.Matrix.MatrixSubmoduleLinearMap20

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
  ∃ (S : Type) (_ : Fintype S) (B : (zmodDef T → ι ⊕ Bool × S → F) → aux_sym_7418), card S ≤ p.S ∧ auxDef_2463 p.s p.α B ∧
    (∀ x, aux_sym_2804 aux_sym_2504.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ AuxNs6840 0 (i + p.aux_sym_2) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + aux_sym_2504.s ≤ h →
      aux_sym_4500 aux_sym_2504 h i p.aux_sym_2 c (fun z (a b : zmodDef T → S → F) => f z * aux_sym_294 (a = b)) fun z a b => B (aux_decl_351 z a b)

def AuxNs5492 (s α a : ℕ) (f : (zmodDef T → ι → F) → aux_sym_7418) (g : (zmodDef T → κ → F) → aux_sym_7418) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zmodDef T → ι ⊕ A → F) → aux_sym_7418) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @auxDef_2463 Val.aux_sym_209 _ _ s α L ∧ (∀ x, AuxNs5954 (L x)) ∧ (∀ k, aux_sym_9419 (r · k)) ∧
    ∀ x, f x = ∑ u : zmodDef T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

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
def aux_sym_207 (W N τ v : ℕ) : Prop := ∀ (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card AuxStruct224 ≤ τ → card Kv ≤ v → Box aux_sym_2504 h i p (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
def aux_sym_5273 (W N b : ℕ) : Prop := ∀ (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card AuxStruct224 + card Kv ≤ b → Box aux_sym_2504 h i p (prodDef_32 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
def aux_sym_9382 (N τ v : ℕ) : Prop := ∀ (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
  card J ≤ N → card AuxStruct224 ≤ τ → card Kv ≤ v → Box aux_sym_2504 h i p (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
end

def auxDef_835 (V : Val) (aux_sym_2504 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  aux_sym_2504.Flat i₀ i₁ h ∧ aux_sym_2504.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, auxDef_6598 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.AuxNs346 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ aux_sym_2504.D

section
variable {s s' α α' a a' : ℕ} {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418} {k : (zmodDef T → κ' → F) → aux_sym_7418}
lemma AuxNs5492.mono (H : AuxNs5492 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : AuxNs5492 s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @aux_sym_4497.mono Val.aux_sym_209 _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma AuxNs5492.trans (H : AuxNs5492 s α a f g) (H' : AuxNs5492 s' α' a' g k) : AuxNs5492 (s + s') (α + α') (a + a') f k := by
  let := Val.aux_sym_209
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, aux_sym_9419 (φ · j) := by
    rintro (j | j)
    exacts [(hr j).aux_sym_9758 ρ, .aux_sym_353 _]
  have h_step_54755 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.aux_sym_9758 ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => aux_lem_21463 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', sum_eq_lem_218, mul_sum, mul_assoc, φ, h_step_54755, Sum.elim_inr]
lemma AuxNs5492.comp (r : (ι → F) → κ → F) (hr : ∀ j, aux_sym_9419 (r · j)) : AuxNs5492 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.aux_sym_209
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (aux_sym_4497.aux_decl_367 aux_lem_2250).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .aux_sym_62, fun j => (hr j).aux_sym_9758 _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {aux_sym_2504 : Frame} {h i i₁ : ℕ} {p q : AuxNs6451}
private lemma Box.aux_lem_13769 (H : Box aux_sym_2504 h i p f) (e : p.Le q) (he : q.aux_sym_2 = p.aux_sym_2) : Box aux_sym_2504 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, aux_sym_7858, aux_sym_755⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans aux_sym_755, hB.mono e2 aux_sym_7858 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box aux_sym_2504 h i p f) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) : Box aux_sym_2504 h i q f := by
  refine Box.aux_lem_13769 (p := { p with aux_sym_2 := q.aux_sym_2 }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.aux_decl_60 (hF.aux_sym_60 (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box aux_sym_2504 h i p f) (e : ∀ x, f' x = f x) : Box aux_sym_2504 h i p f' := by rwa [funext e]
lemma Box.aux_decl_157 (H : @auxDef_2463 Val.aux_sym_209 _ _ s α f) (hf : ∀ x, AuxNs5954 (f x)) : Box aux_sym_2504 h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (aux_sym_4497.aux_lem_31319 H).aux_sym_9758 _,
    fun x => ⟨by simpa using (hf _).aux_sym_9458, (hf _).aux_sym_2⟩, fun c _ =>
      (aux_sym_4500.aux_sym_169 _).congr (fun _ _ _ => rfl) fun z a b => by simp [aux_decl_351, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def auxDef_2618 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma aux_eq_lem_12234 (z : zmodDef T → ι → F) (a b : zmodDef T → S ⊕ S' → F) (g : zmodDef T) :
    aux_decl_351 z a b g ∘ auxDef_2618 = aux_decl_351 z (auxDef_8573 _ S S' a).1 (auxDef_8573 _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma aux_lem_32737 (w : zmodDef T → κ → F) (z : zmodDef T → ι → F) (a b : zmodDef T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => aux_decl_351 z a b g (.inr (p.1, .inr p.2))) =
      aux_decl_351 w (auxDef_8573 _ S S' a).2 (auxDef_8573 _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.aux_lem_140 {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (zmodDef T → (ι ⊕ Bool × S) ⊕ A → F) → aux_sym_7418)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, aux_sym_9419 (r · j)) (hL : auxDef_2463 s α L)
    (hn : ∀ x, aux_sym_2804 aux_sym_2504.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ AuxNs6840 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + aux_sym_2504.s ≤ h → aux_sym_4500 aux_sym_2504 h i e c (fun z (a b : zmodDef T → S → F) => f z * aux_sym_294 (a = b))
      fun z a b => ∑ u : zmodDef T → A → F, L (fun g => Sum.elim (aux_decl_351 z a b g) (u g)) *
        g fun h => r (Sum.elim (aux_decl_351 z a b h) (u h))) (H' : Box aux_sym_2504 h (i + e) p g) :
    Box aux_sym_2504 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, h_step_6099, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map auxDef_2618 id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, aux_sym_9419 (φ · j) := by
    rintro (j | j)
    exacts [(hr j).aux_sym_9758 ρ, .aux_sym_353 _]
  have h_step_54755 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ auxDef_2618) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : zmodDef T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.aux_sym_9758 ρ).mul (hB.comp φ hφ)).aux_sym_39.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (sum_le_of_finset_lem_74 _ _).trans ((card_sum_le_lem_62 (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact aux_le_lem_2103 (hn _).1 (h_step_6099 _).1
    · rw [add_right_comm]
      rfl
  · change AuxNs6840 0 (i + (e + p.aux_sym_2)) _
    rw [← add_assoc]
    exact AuxNs6840.aux_sym_39 fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (h_step_6099 _).2
  change c + (m + card A + p.cm) * 2 ^ T + aux_sym_2504.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).aux_sym_287 (zmodDef T → S' → F)).aux_lem_512 (auxDef_8573 _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).aux_sym_234
    (fun z (a b : zmodDef T → S → F) (u : zmodDef T → A → F) => L fun g => Sum.elim (aux_decl_351 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (aux_decl_351 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => card_sum_le_lem_62 fun _ => (hn _).1).aux_lem_512 (auxDef_8573 _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [aux_eq_lem_1262, mul_assoc]
  · simp only [φ, h_step_54755, aux_eq_lem_12234, Sum.elim_inl, aux_lem_32737]
lemma Box.use (H : AuxNs5492 s α a f g) (H' : Box aux_sym_2504 h i p g) : Box aux_sym_2504 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have h_step_54755 (z : zmodDef T → ι → F) (a b : zmodDef T → Empty → F) (g : zmodDef T) (u : A → F) :
      Sum.elim (aux_decl_351 z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.aux_lem_140 (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).aux_sym_9758 ρ) ((aux_sym_4497.aux_lem_31319 hL).aux_sym_9758 ρ)
    (fun x => ⟨by simpa using (hs _).aux_sym_9458, (hs _).aux_sym_2⟩)
    (fun c _ => (aux_sym_4500.aux_sym_169 _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').aux_lem_13769 ?_ (add_comm _ _)
  · simp only [h_step_54755, e z, Subsingleton.elim a b, aux_eq_lem_14101, mul_one]
  · change 0 + p.aux_sym_2 ≤ p.aux_sym_2 + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box aux_sym_2504 h i p f) (H' : Box aux_sym_2504 h (i + p.aux_sym_2) q g) (hf : ∀ x, AuxNs5954 (f x)) (hg : ∀ x, AuxNs5954 (g x))
    (hF : aux_sym_2504.Flat i (i + (p.aux_sym_2 + q.aux_sym_2)) h) : Box aux_sym_2504 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have h_step_54755 (z : zmodDef T → ι ⊕ κ → F) (a b : zmodDef T → S → F) (u : zmodDef T → Empty → F) :
      (fun g j => Sum.elim (aux_decl_351 z a b g) (u g) (ρ j)) = aux_decl_351 (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.aux_lem_140 (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .aux_sym_353 _) (hB.aux_sym_9758 ρ) (fun x => hn _) (fun c hc => ((hR c hc).aux_sym_194 (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').aux_lem_13769 ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [h_step_54755, Fintype.sum_unique]
    rfl
  · change p.aux_sym_2 + q.aux_sym_2 ≤ p.aux_sym_2 + q.aux_sym_2 ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.aux_sym_287 (H : Box aux_sym_2504 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (zmodDef T → ι ⊕ Bool × S → F) → aux_sym_7418, auxDef_2463 (p.s + card S) p.α B ∧
    (∀ x, aux_sym_2804 aux_sym_2504.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ AuxNs6840 0 (i + p.aux_sym_2) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + aux_sym_2504.s ≤ h →
      aux_sym_4500 aux_sym_2504 h i p.aux_sym_2 c (fun z (a b : zmodDef T → S → F) => f z * aux_sym_294 (a = b)) fun z a b => B (aux_decl_351 z a b) := by
  obtain ⟨S₀, _, B, h_step_11691, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (h_step_11691.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (zmodDef T → S → F) ≃ (zmodDef T → S₀ → F) × (zmodDef T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (auxDef_8573 _ S₀ R)
  have h_step_54755 (z : zmodDef T → ι → F) (a b : zmodDef T → S → F) :
      (fun g j => aux_decl_351 z a b g (ρ j)) = aux_decl_351 z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * aux_sym_294 ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (AuxNs5954.aux_sym_294 _).aux_sym_2⟩, fun c hc => ?_⟩
  · exact ((hB.aux_sym_9758 ρ).mul (card_eq_lem_187 _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact aux_le_lem_2103 (m := 0) (hn _).1 (by simpa using aux_le_lem_3759 _)
  · refine (((hR c hc).aux_sym_287 (zmodDef T → R → F)).aux_lem_512 E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, aux_eq_lem_2442, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [h_step_54755]
      rfl
end

end
end aux_sym_4249.AuxNs385
