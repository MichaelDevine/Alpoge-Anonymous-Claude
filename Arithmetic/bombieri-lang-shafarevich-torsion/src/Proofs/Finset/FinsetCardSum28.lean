module

public import Proofs.Matrix.MatrixNormFinsetDefs
import Proofs.Finset.FinsetCardSum7

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section

def AuxNs408 (D i : ℕ) (p : AuxNs841) (u m : ℕ) {X A : Type} [Fintype A] (f : X → aux_sym_7418) (f' : X → A → aux_sym_7418)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → aux_sym_7418) (I : Y → U → Prop) (g : Y → U → optionDef_97 → aux_sym_7418),
    card U ≤ u ∧ (∀ y, AuxNs6840 0 i (L y)) ∧ ∑ y, aux_sym_2804 D (L y) ≤ 2 ^ m ∧ (∀ y v, AuxNs2322 D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, aux_sym_294 (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → optionDef_97, aux_sym_294 (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, aux_sym_294 (n x a = k) * f' x a

namespace AuxNs408
variable {D i u u' m m' : ℕ} {p : AuxNs841} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → aux_sym_7418} {f' : X → A → aux_sym_7418} {n : X → A → Bool → ℕ}

private lemma aux_lem_415 (h : AuxNs408 D i p u m f f' n) (x : X) : AuxNs4638 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine AuxNs4638.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have h_step_7551 : AuxNs578 (fun t : Y × (U → optionDef_97) => auxDef_12487 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← sum_prod_lem_26 L g fun c => aux_sym_294 (c = k)]
    simp only [funext_iff, auxDef_12487]
  rw [sum_prod_lem_26, h_step_7551.aux_sym_257 G]
private lemma of_card_lem_75 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, AuxNs4638 D i p U m (f x) (f' x) (n x)) :
    AuxNs408 D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => aux_sym_294 (c = k)]
  simp only [funext_iff, auxDef_12487]

lemma mono (h : AuxNs408 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : AuxNs408 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, aux_sym_5108⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), aux_sym_5108⟩
lemma congr (h : AuxNs408 D i p u m f f' n) {g : X → aux_sym_7418} {g' : X → A' → aux_sym_7418} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, aux_sym_294 (n' x a = k) * g' x a = ∑ a, aux_sym_294 (n x a = k) * f' x a) : AuxNs408 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma aux_sym_62 {I : X → Prop} {g : X → optionDef_97 → aux_sym_7418} (h : ∀ x, AuxNs2322 D i p (I x) (g x)) :
    AuxNs408 D i p 1 0 (fun x => aux_sym_294 (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine of_card_lem_75 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => AuxNs5954.aux_sym_62.aux_sym_2, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit optionDef_97) _ _ fun st => ?_
  have count : auxDef_12487 st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [auxDef_12487, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, AuxNs6840 0 i (f x)) (hn : ∀ x, aux_sym_2804 D (f x) ≤ 2 ^ m) :
    AuxNs408 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine of_card_lem_75 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → optionDef_97) : auxDef_12487 st = fun _ => 0 := funext fun c => by simp [auxDef_12487]
  simp [none, mul_comm]
lemma aux_decl_100 {f : J → X → aux_sym_7418} {f' : J → X → A → aux_sym_7418} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, AuxNs408 D i p u m (f j) (f' j) (n j)) :
    AuxNs408 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine of_card_lem_75 (U := J × Fin u) (by simp) fun x => ?_
  convert AuxNs4638.aux_decl_100 fun j => (h j).aux_lem_415 x using 2
  funext c
  rw [Finset.sum_apply]
lemma aux_sym_234 (h : AuxNs408 D i p u m f f' n) (M : X' → B → aux_sym_7418) (r : X' → B → X) (he : ∀ x b, AuxNs6840 0 i (M x b))
    (hn : ∀ x, ∑ b, aux_sym_2804 D (M x b) ≤ 2 ^ m') : AuxNs408 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  of_card_lem_75 (U := Fin u) (by simp) fun x => AuxNs4638.aux_sym_234 (fun b => h.aux_lem_415 (r x b)) (M x) (he x) (hn x)
theorem rw {aux_sym_2504 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → aux_sym_7418}
    {f' : Z × T × T → A → aux_sym_7418} {n} (H : AuxNs408 aux_sym_2504.D i p u m f f' n) (hF : aux_sym_2504.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + aux_sym_2504.s ≤ h') (hp : p.AuxNs1035 h' u σ) :
    aux_sym_4500 aux_sym_2504 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, aux_sym_294 (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.aux_lem_415
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (aux_sym_4500.aux_decl_412 (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => aux_sym_294 (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [aux_sym_7818 e, zero_mul, aux_eq_zero_lem_2150]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [aux_sym_7818 e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [aux_sym_7818 e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => aux_sym_294 (∀ c, k c ≤ σ)]
    simp only [aux_eq_lem_14101, one_mul, auxDef_7743, auxDef_12487]
end AuxNs408

end
end aux_sym_4249.AuxNs385
