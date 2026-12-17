module
public import Proofs.Matrix.MatrixNormFinsetDefs2
import Proofs.Finset.FinsetCardSum60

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

private lemma aux_eq_lem_8175 {U : Type} [Fintype U] (st : U → optionDef_97) (k : Bool → ℕ) :
    (aux_sym_294 (auxDef_12487 st = k) : aux_sym_7418) = aux_sym_294 (∀ c, #{v | st v = some c} = k c) :=
  aux_eq_lem_4920 funext_iff

private lemma sum_eq_lem_472 {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), aux_sym_294 (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [aux_sym_7818 hq]
  · simp

private lemma aux_lem_13999 (P : Prop) (w : aux_sym_7418) : aux_sym_2804 D (aux_sym_294 P * w) = aux_sym_294 P * aux_sym_2804 D w := by
  by_cases hP : P <;> simp [aux_eq_lem_2840, aux_sym_7818, hP]

private lemma aux_lem_415 (h : AuxNs408 D i p u m f f' n) (x : X) : AuxNs4638 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine AuxNs4638.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : AuxNs578 (fun t : Y × (U → optionDef_97) => auxDef_12487 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := sum_prod_lem_26 L g fun h => aux_sym_294 (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [aux_eq_lem_8175]
  rw [sum_prod_lem_26, hT.aux_sym_257]
private lemma of_card_lem_75 {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, AuxNs4638 D i p U m (f x) (f' x) (n x)) :
    AuxNs408 D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [aux_eq_lem_8175] using h5 fun h => aux_sym_294 (h = k)

lemma mono (h : AuxNs408 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : AuxNs408 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : AuxNs408 D i p u m f f' n) {g : X → aux_sym_7418} {g' : X → A' → aux_sym_7418} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, aux_sym_294 (n' x a = k) * g' x a = ∑ a, aux_sym_294 (n x a = k) * f' x a) : AuxNs408 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma aux_sym_62 {I : X → Prop} {g : X → optionDef_97 → aux_sym_7418} (h : ∀ x, AuxNs2322 D i p (I x) (g x)) :
    AuxNs408 D i p 1 0 (fun x => aux_sym_294 (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine of_card_lem_75 (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using AuxNs6840.aux_lem_279 (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit optionDef_97) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [auxDef_12487, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, AuxNs6840 0 i (f x)) (hn : ∀ x, aux_sym_2804 D (f x) ≤ 2 ^ m) :
    AuxNs408 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine of_card_lem_75 (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → optionDef_97, auxDef_12487 st = fun _ => 0 := fun st => funext fun c => by simp [auxDef_12487]
  simp [e, mul_comm]
lemma aux_decl_100 {f : J → X → aux_sym_7418} {f' : J → X → A → aux_sym_7418} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, AuxNs408 D i p u m (f j) (f' j) (n j)) :
    AuxNs408 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact of_card_lem_75 (U := J × Fin u) (by simp) fun x => AuxNs4638.aux_decl_100 fun j => aux_lem_415 (h j) x
lemma aux_sym_234 (h : AuxNs408 D i p u m f f' n) (M : X' → B → aux_sym_7418) (r : X' → B → X) (he : ∀ x b, AuxNs6840 0 i (M x b))
    (hn : ∀ x, ∑ b, aux_sym_2804 D (M x b) ≤ 2 ^ m') : AuxNs408 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  of_card_lem_75 (U := Fin u) (by simp) fun x => AuxNs4638.aux_sym_234 (fun b => aux_lem_415 h (r x b)) (M x) (he x) (hn x)
theorem rw {aux_sym_2504 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → aux_sym_7418}
    {f' : Z × T × T → A → aux_sym_7418} {n} (H : AuxNs408 aux_sym_2504.D i p u m f f' n) (hF : aux_sym_2504.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + aux_sym_2504.s ≤ h') (hp : p.AuxNs1035 h' u σ) :
    aux_sym_4500 aux_sym_2504 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, aux_sym_294 (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => aux_lem_415 H q
  unfold AuxNs4638 at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (aux_sym_4500.aux_decl_412 (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => aux_sym_294 (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [aux_eq_lem_2840 hy] using hL y.1 y.2
    · simpa [aux_sym_7818 hy] using (AuxNs6840.aux_sym_256 : AuxNs6840 0 i 0)
  · simp only [aux_lem_13999]
    exact (sum_eq_lem_472 (z, a, b) fun q y => aux_sym_2804 aux_sym_2504.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (sum_eq_lem_472 (z, a, b) fun q y => L q y * ∏ v, aux_sym_294 (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => aux_sym_294 (∀ c, k c ≤ σ)
    have h2 := sum_eq_lem_472 (z, a, b) fun q y => L q y * ∑ st : Fin u → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end AuxNs408

end
end aux_sym_4249.AuxNs385
