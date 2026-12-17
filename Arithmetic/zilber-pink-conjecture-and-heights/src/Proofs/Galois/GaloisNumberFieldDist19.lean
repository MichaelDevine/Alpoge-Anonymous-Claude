module
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem aux_lem_3816 (x : h.W.M.F) : aux_sym_6945 (aux_sym_10645 x) :=
  (dist_le_lem_121 (aux_lem_2902 (X := h.W.M.F)).1 (aux_lem_2902 (X := h.W.M.F)).2 x).1

theorem aux_eq_lem_15013 (x p : h.W.M.F) (hp : aux_sym_6945 p) : aux_sym_6129 x p = aux_sym_6129 (aux_sym_10645 x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.aux_eq_zero_lem_21 p hp
  have hc := dist_le_lem_121 (aux_lem_2902 (X := h.W.M.F)).1 (aux_lem_2902 (X := h.W.M.F)).2 x
  have h1 : aux_sym_6129 x p ≤ aux_sym_6129 (aux_sym_10645 x) p := hc.2.2.1 p hp
  have h2 : aux_sym_6129 x p' ≤ aux_sym_6129 (aux_sym_10645 x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (aux_sym_10645 x)
  linarith

theorem aux_iff_lem_2107 (x : h.W.M.F) : AuxNs3846 x ↔ ∀ p : h.W.M.F, aux_sym_6945 p → aux_sym_6129 x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.aux_eq_zero_lem_21 p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem aux_lem_1820 : IsClosed {x : h.W.M.F | AuxNs3846 x} ∧ (∀ x y : h.W.M.F, AuxNs3846 x → AuxNs3846 y → AuxNs3846 (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), AuxNs3846 x → AuxNs3846 (c • x) := by
  refine ⟨aux_lem_21211, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.dist_eq_lem_15 p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem aux_eq_lem_7937 (z q : h.W.M.F) (hq : aux_sym_6945 q) (e : ∀ u : h.W.M.F, aux_sym_6945 u → aux_sym_6129 z u = aux_sym_6129 q u) :
    aux_sym_10645 z = q := by
  have h1 : aux_sym_10645 z = aux_sym_10645 q := aux_eq_lem_6754 (aux_lem_2902 (X := h.W.M.F)).1 (aux_lem_2902 (X := h.W.M.F)).2 e
  rw [h1]
  exact AuxNs355.aux_eq_lem_16652 ((aux_lem_2902 (X := h.W.M.F)).1.aux_sym_571 (aux_lem_2902 (X := h.W.M.F)).2) hq

theorem eq_of_nnreal_lem_22 (x y : h.W.M.F) (c : ℝ≥0) (g : aux_sym_4202 aux_sym_247) :
    aux_sym_6945 (aux_sym_10645 x) ∧ aux_sym_10645 (x ⊞₂ y) = aux_sym_10645 x ⊞₂ aux_sym_10645 y ∧ aux_sym_10645 (c • x) = c • aux_sym_10645 x ∧ aux_sym_10645 (g • x) = aux_sym_10645 x := by
  refine ⟨h.aux_lem_3816 x, ?_, ?_, (aux_eq_lem_6955 g x).1⟩
  · apply h.aux_eq_lem_7937
    · exact (aux_lem_2902 (X := h.W.M.F)).1.box _ (h.aux_lem_3816 x) _ (h.aux_lem_3816 y)
    · intro u hu
      rw [(h.dist_eq_lem_15 u hu x y).1, (h.dist_eq_lem_15 u hu (aux_sym_10645 x) (aux_sym_10645 y)).1, ← h.aux_eq_lem_15013 x u hu,
        ← h.aux_eq_lem_15013 y u hu]
  · apply h.aux_eq_lem_7937
    · exact (aux_lem_2902 (X := h.W.M.F)).1.smul c _ (h.aux_lem_3816 x)
    · intro u hu
      rw [aux_sym_1725, aux_sym_1725, ← h.aux_eq_lem_15013 x u hu]

def aux_sym_267 (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.aux_eq_zero_lem_21 (aux_sym_10645 x) (h.eq_of_nnreal_lem_22 x x 0 1).1).choose

theorem aux_eq_zero_lem_40 (x : h.W.M.F) : ∃ p' : h.W.M.F, aux_sym_6945 p' ∧ aux_sym_10645 x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, aux_sym_6129 y (aux_sym_10645 x) + aux_sym_6129 y p' = 0) ∧ h.aux_sym_267 x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.aux_eq_zero_lem_21 (aux_sym_10645 x) (h.eq_of_nnreal_lem_22 x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem aux_eq_lem_9787 {a b : h.W.M.F} (ha : aux_sym_6945 a) (hb : aux_sym_6945 b) (e : a = b) :
    (h.aux_eq_zero_lem_21 a ha).choose = (h.aux_eq_zero_lem_21 b hb).choose := by
  subst e
  rfl

theorem aux_eq_lem_2922 (q : h.W.M.F) (hq : aux_sym_6945 q) (z n : h.W.M.F) :
    aux_sym_6129 z (n ⊞₂ q) = aux_sym_6129 z n + aux_sym_6129 z q := by
  obtain ⟨q', -, h_step_19063, hsum⟩ := h.aux_eq_zero_lem_21 q hq
  have h_step_768 : q ⊞₂ q' = 0 := h_step_19063
  exact aux_sym_5591.aux_lem_27896 h_step_768 (hsum n) (hsum z)

theorem aux_eq_lem_15966 (n n' q q' : h.W.M.F) (hn : AuxNs3846 n) (hn' : AuxNs3846 n') (hq : aux_sym_6945 q) (hq' : aux_sym_6945 q') :
    aux_sym_6129 (n ⊞₂ q) (n' ⊞₂ q') = aux_sym_6129 n n' + aux_sym_6129 q q' := by
  rw [h.aux_eq_lem_2922 q' hq', (h.dist_eq_lem_15 q' hq' n q).1, (h.aux_iff_lem_2107 n).1 hn q' hq', aux_sym_876 (n ⊞₂ q) n',
    h.aux_eq_lem_2922 q hq, (h.aux_iff_lem_2107 n').1 hn' q hq, aux_sym_876 n' n]
  ring

theorem dist_eq_lem_66 (n n' q q' : h.W.M.F) (hn : AuxNs3846 n) (hn' : AuxNs3846 n') (hq : aux_sym_6945 q) (hq' : aux_sym_6945 q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := dist_lem (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := dist_lem n n'
  have aux_sym_7858 := dist_lem q q'
  have s1 := h.aux_eq_lem_15966 n n' q q' hn hn' hq hq'
  have s2 := h.aux_eq_lem_15966 n n q q hn hn hq hq
  have aux_sym_7098 := h.aux_eq_lem_15966 n' n' q' q' hn' hn' hq' hq'
  rw [aux_sym_2604, aux_sym_2604, aux_sym_2604] at s2 aux_sym_7098
  linarith

theorem dist_eq_lem_135 (n q : h.W.M.F) (hn : AuxNs3846 n) (hq : aux_sym_6945 q) : dist n (n ⊞₂ q) = aux_sym_2804 q := by
  have e := h.dist_eq_lem_66 n n 0 q hn hn (aux_lem_2902 (X := h.W.M.F)).1.zero hq
  rw [aux_sym_4274, dist_self] at e
  have aux_sym_2439 : 0 ≤ aux_sym_2804 q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = aux_sym_2804 q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem dist_eq_lem_33 (x : h.W.M.F) : AuxNs3846 (h.aux_sym_267 x) ∧ x = h.aux_sym_267 x ⊞₂ aux_sym_10645 x ∧ dist (h.aux_sym_267 x) x = aux_sym_2804 (aux_sym_10645 x) := by
  obtain ⟨p', hp', h_step_19063, hsum, hrc⟩ := h.aux_eq_zero_lem_40 x
  have hn : AuxNs3846 (h.aux_sym_267 x) := by
    intro p hp
    have e : aux_sym_6129 (h.aux_sym_267 x) p = 0 := by
      rw [hrc, (h.dist_eq_lem_15 p hp x p').1, h.aux_eq_lem_15013 x p hp, ← (h.dist_eq_lem_15 p hp (aux_sym_10645 x) p').1, h_step_19063,
        aux_eq_zero_lem_1076]
    exact e.le
  have hx : x = h.aux_sym_267 x ⊞₂ aux_sym_10645 x := by
    have aux_sym_9255 : p' ⊞₂ aux_sym_10645 x = 0 := by rw [aux_sym_7494]; exact h_step_19063
    have aux_sym_5649 : aux_sym_5591 p' (aux_sym_10645 x) x := by
      show aux_sym_6129 x p' + aux_sym_6129 x (aux_sym_10645 x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (aux_sym_5591.aux_lem_114 aux_sym_9255 aux_sym_5649).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.dist_eq_lem_135 (h.aux_sym_267 x) (aux_sym_10645 x) hn (h.aux_lem_3816 x)
  rw [← hx] at e
  exact e

theorem of_finset_lem_27 (x : h.W.M.F) (I : Finset aux_sym_247) {Γ : Type} (Z : aux_sym_1797 → Γ) :
    (AuxNs6681 I x → AuxNs6681 I (h.aux_sym_267 x)) ∧ (aux_sym_34 Z x → aux_sym_34 Z (h.aux_sym_267 x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.aux_eq_zero_lem_40 x
  constructor
  · intro hl g I' hg hd
    rw [hrc, aux_sym_5795, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, aux_sym_5795, hf g hg, hp' g]

theorem aux_eq_lem_7952 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : h.aux_sym_267 (g • x) = g • h.aux_sym_267 x := by
  have hc := h.aux_eq_lem_9787 (h.eq_of_nnreal_lem_22 (g • x) (g • x) 0 1).1 (h.eq_of_nnreal_lem_22 x x 0 1).1 (aux_eq_lem_6955 g x).1
  have hinv : aux_sym_6945 (h.aux_eq_zero_lem_21 (aux_sym_10645 x) (h.eq_of_nnreal_lem_22 x x 0 1).1).choose :=
    (h.aux_eq_zero_lem_21 (aux_sym_10645 x) (h.eq_of_nnreal_lem_22 x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.aux_eq_zero_lem_21 (aux_sym_10645 (g • x)) (h.eq_of_nnreal_lem_22 (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.aux_eq_zero_lem_21 (aux_sym_10645 x) (h.eq_of_nnreal_lem_22 x x 0 1).1).choose)
  rw [hc, aux_sym_5795, hinv g]

theorem dist_le_lem_304 (x y : h.W.M.F) : dist (h.aux_sym_267 x) (h.aux_sym_267 y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.dist_eq_lem_33 x
  obtain ⟨hny, hy, -⟩ := h.dist_eq_lem_33 y
  have e := h.dist_eq_lem_66 (h.aux_sym_267 x) (h.aux_sym_267 y) (aux_sym_10645 x) (aux_sym_10645 y) hnx hny (h.aux_lem_3816 x)
    (h.aux_lem_3816 y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.aux_sym_267 x) (y := h.aux_sym_267 y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (aux_sym_10645 x) (aux_sym_10645 y))]

theorem aux_eq_lem_10252 (x : h.W.M.F) (hx : AuxNs3846 x) : h.aux_sym_267 x = x := by
  have h0 : aux_sym_10645 x = 0 := (aux_sym_4249.aux_sym_1256.aux_iff_lem_2107 x).1 hx
  have e := (h.dist_eq_lem_33 x).2.1
  rw [h0, aux_sym_4274] at e
  exact e.symm

end Ext

end aux_sym_9833.Field
