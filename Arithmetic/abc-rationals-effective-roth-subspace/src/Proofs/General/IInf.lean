module

public import Proofs.General.CardMultisetIInf

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5798

open Algebra

variable {M : Type*} [AddCommMonoid M]

def AuxNs297 (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem AuxNs297.aux_sym_169 (q : M → ℝ) (a : M) : AuxNs297 q a a 0 := fun u => by simp

theorem AuxNs297.add (h : AuxNs297 q a b c) (h' : AuxNs297 q a' b' c') : AuxNs297 q (a + a') (b + b') (c + c') := fun u => by
  have h₁ := h (a' + u)
  have h₂ := h' (b + u)
  rw [add_left_comm a', add_left_comm b'] at h₂
  rw [add_assoc, add_assoc]
  linarith

theorem AuxNs297.aux_lem_56 (h : AuxNs297 q a b c) (z : M) : AuxNs297 q (z + a) (z + b) c := by
  simpa using (AuxNs297.aux_sym_169 q z).add h

theorem aux_iff_lem_2059 : GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists (x := a) (y := b)).trans (by simp)

theorem aux_eq_lem_10308 (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj ξ
  exact ⟨a, b, h⟩

theorem aux_le_lem_8007 (h_step_55511 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ} (hw : ∀ u, q u + r ≤ q (w + u))
    (h : AuxNs297 q (a + w) w c) : q a ≤ c := by
  have iter : ∀ n : ℕ, q (w + n • a) ≤ q w + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n • a)
      rw [succ_nsmul', ← add_assoc, add_comm w a]
      push_cast
      linarith
  have pow : ∀ k : ℕ, 2 ^ k * q a ≤ q (2 ^ k • a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h_step_55511 (2 ^ k • a)
      rw [pow_succ' 2 k, pow_succ' 2 k, mul_smul, two_smul]
      linarith
  by_contra hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have h₁ := iter (2 ^ k)
  push_cast at h₁
  linarith [pow k, hw (2 ^ k • a)]

theorem aux_le_lem_3089 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_step_55511 : ∀ a, 2 * q a ≤ q (a + a))
    (aux_sym_8976 : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, AuxNs6867 p ∧
      (∀ a b c, AuxNs297 q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let S : GrothendieckAddGroup M → Set ℝ := fun ξ =>
    {c | ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ AuxNs297 q a b c}
  have aux_sym_8036 : ∀ ξ, (S ξ).Nonempty := fun ξ => by
    obtain ⟨a, b, h⟩ := aux_eq_lem_10308 ξ
    obtain ⟨r, hr⟩ := aux_sym_8976 b
    exact ⟨q a - r, a, b, h, fun u => by linarith [hsub a u, hr u]⟩
  have aux_sym_1264 : ∀ ξ η, ∀ c ∈ S ξ, ∀ c' ∈ S η, c + c' ∈ S (ξ + η) := by
    rintro ξ η c ⟨a, b, h, hr⟩ c' ⟨a', b', h', hr'⟩
    exact ⟨a + a', b + b', by rw [map_add, map_add, ← h, ← h', add_add_add_comm], hr.add hr'⟩
  have aux_sym_6647 : ∀ c ∈ S 0, 0 ≤ c := by
    rintro c ⟨a, b, h, hr⟩
    obtain ⟨z, hz⟩ := aux_iff_lem_2059.1 ((zero_add _).symm.trans h)
    have := hr.aux_lem_56 z 0
    rw [hz] at this
    linarith
  have hb : ∀ ξ, BddBelow (S ξ) := fun ξ => by
    obtain ⟨c', hc'⟩ := aux_sym_8036 (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := aux_sym_1264 _ _ c hc c' hc'
    rw [add_neg_cancel] at this
    linarith [aux_sym_6647 _ this]
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_, fun a b c h => ?_, fun a => ?_⟩
  · have h : ∀ c ∈ S ξ, sInf (S (ξ + η)) - c ≤ sInf (S η) := fun c hc =>
      le_csInf (aux_sym_8036 _) fun c' hc' => by linarith [csInf_le (hb _) (aux_sym_1264 _ _ c hc c' hc')]
    have : sInf (S (ξ + η)) - sInf (S η) ≤ sInf (S ξ) := le_csInf (aux_sym_8036 _) fun c hc => by linarith [h c hc]
    linarith
  · exact csInf_le (hb _) ⟨a, b, sub_add_cancel _ _, h⟩
  · refine le_csInf (aux_sym_8036 _) ?_
    rintro c ⟨a', b, h, hr⟩
    rw [← map_add] at h
    obtain ⟨z, hz⟩ := aux_iff_lem_2059.1 h
    obtain ⟨r, hw⟩ := aux_sym_8976 (z + b)
    refine aux_le_lem_8007 h_step_55511 hw ?_
    rw [add_left_comm, hz]
    exact hr.aux_lem_56 z

def aux_sym_472 (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section aux_sym_472
variable {X : AddSubmonoid (M × ℝ)} (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem aux_le_lem_4384 (a : M) {x : M × ℝ} (hx : x ∈ X) : aux_sym_472 X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem AuxNs297.aux_sym_472 (h : AuxNs297 q a b c) : AuxNs297 (aux_sym_472 X q) a b c := fun u => by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  have h₁ := aux_le_lem_4384 hb (a + u) x.2
  have h₂ := h (u + x.1.1)
  rw [← add_assoc, ← add_assoc] at h₂
  linarith

theorem aux_le_lem_1732 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    aux_sym_472 X q (a + b) ≤ aux_sym_472 X q a + aux_sym_472 X q b := by
  refine le_ciInf_add_ciInf fun x y => (aux_le_lem_4384 hb _ (X.add_mem x.2 y.2)).trans ?_
  have := hsub (a + x.1.1) (b + y.1.1)
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  linarith

theorem aux_le_lem_7641 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_step_55511 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * aux_sym_472 X q a ≤ aux_sym_472 X q (a + a) := by
  refine le_ciInf fun x => ?_
  have h₁ := aux_le_lem_4384 hb a x.2
  have h₂ := h_step_55511 (a + x.1.1)
  have h₃ := hsub (a + a + x.1.1) x.1.1
  rw [add_add_add_comm, ← add_assoc] at h₂
  linarith [hX _ x.2]

theorem aux_le_lem_4838 {x : M × ℝ} (hx : x ∈ X) (u : M) : aux_sym_472 X q u + x.2 ≤ aux_sym_472 X q (x.1 + u) := by
  refine le_ciInf fun y => ?_
  have := aux_le_lem_4384 hb u (X.add_mem hx y.2)
  rw [Prod.fst_add, Prod.snd_add, ← add_assoc, add_comm u] at this
  linarith

end aux_sym_472

end aux_sym_4249.AuxNs65.AuxNs5798
