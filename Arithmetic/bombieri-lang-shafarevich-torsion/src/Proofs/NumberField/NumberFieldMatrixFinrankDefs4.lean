import Proofs.NumberField.NumberFieldMatrixFinrank24
import Proofs.Matrix.MatrixFinrankSubringDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open AuxNs4536 Module Matrix CategoryTheory MonObj
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure aux_sym_1782 : Prop where
  aux_sym_5846 : auxDef_12031
  num : AuxNs1720
  aux_sym_4293 : AuxNs539
  bas : auxDef_3558
  aux_sym_4696 : auxDef_9620
  aux_sym_7649 : auxDef_12162
  aux_sym_5331 : auxDef_4762
  aux_sym_9307 : auxDef_12972
  aux_sym_4514 : auxDef_9780
  up : AuxStruct134
  aux_sym_8400 : auxDef_8893
  aux_sym_1274 : finrankDef_71
  res : AuxNs3175
  aux_sym_5201 : auxDef_6681
  aux_sym_6638 : matrixRingHomSubringDef_2
  aux_sym_10055 : AuxNs6736
  aux_sym_2808 : auxDef_1917
  tsub : auxDef_11369
  aux_sym_10353 : cardDef_93
  aux_sym_8107 : AuxNs3831

theorem aux_lem_30482 {K : aux_decl_563} {A : AuxNs6036 K} {g} (Φ : aux_sym_2504 A g) (u) : aux_decl_886 (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.aux_sym_6437 n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.aux_sym_6437 n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace aux_sym_1782
variable (o : aux_sym_1782) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem aux_decl_384 {K : aux_decl_563} [NumberField K] (A B : AuxNs6036 K) (e : aux_sym_335 →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.aux_decl_432 ≤ g) (b : B.aux_decl_432 ≤ g) {Φ : aux_sym_2504 A A.aux_decl_432} {Φ' : aux_sym_2504 B B.aux_decl_432} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : AuxStruct297) (r : aux_sym_4831 k →* AuxNs181 K) (c : _), AuxNs451 e r ∧ complexDef_236 c ∧ AuxNs118 Φ.L Φ'.L r c (aux_sym_9569 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.aux_sym_1274 K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.aux_sym_1274 K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, aux_sym_6987, c, hc⟩ := o.aux_sym_4696 k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.aux_sym_5331 K
  refine ⟨k, r, c, hr, hc, (o.aux_sym_5846 _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.aux_sym_9307 K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.aux_sym_9307 K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.aux_sym_9307 K A B e _ _ Φ Φ' p p') (o.aux_sym_9307 K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (aux_sym_6987.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem aux_decl_373 (h : aux_sym_9569 99 R d ≤ bound g d) : aux_sym_9569 61 R d ≤ bound g d ∧ aux_sym_9569 1 R (aux_sym_9569 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end aux_sym_1782

theorem aux_lem_20445 {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem aux_lem_2227 (o : aux_sym_1782) : numberFieldFinrankSubringDef := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.aux_decl_373 s (h d d₀)
  have q := aux_sym_1782.le s
  obtain ⟨S, c, m⟩ := aux_lem_20445 (S := {O | Order (aux_sym_9569 61 R d) O ∧ aux_sym_305 O.toAddSubgroup})
    (o.aux_sym_4293 (Fin g ⊕ Fin g) R (aux_sym_9569 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.aux_sym_5201 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.aux_sym_7649 K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.aux_decl_384 s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.aux_sym_6638 _ _ _ _ _ _ v O (aux_lem_30482 Φ u) (o.aux_sym_8400 K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.aux_sym_6638 _ _ _ A.toGrp _ _ v' O' Φ.aux_sym_6437 (o.aux_sym_4514 K A A e _ _ Φ Φ p p) b₃⟩

theorem aux_lem_25777 (o : aux_sym_1782) : numberFieldFinrankFinsetDef_10 := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.aux_decl_373 s (h d d₀)
  have q := aux_sym_1782.le s
  obtain ⟨S, c, m⟩ := aux_lem_20445 (o.aux_sym_4293 (Fin g ⊕ Fin g) R (aux_sym_9569 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => aux_sym_2482.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.aux_sym_5201 K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.aux_sym_7649 K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.aux_decl_384 s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.aux_sym_4448
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem aux_lem_16626 (o : aux_sym_1782) : AuxNs92 := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.aux_decl_373 s (h d (finrank_pos.trans_le l))
  have q := aux_sym_1782.le s
  obtain ⟨e, -⟩ := (o.aux_sym_5201 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.aux_sym_7649 K A A e
  obtain ⟨Φ', p'⟩ := o.aux_sym_7649 K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.aux_decl_384 s A B e l a b p p'
  have w : aux_sym_9569 61 R d ^ card (AuxNs4304.AuxNs257 A.aux_decl_432) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.aux_sym_4514 K A B e _ _ Φ Φ' p p'
  have D₀ := o.aux_sym_4514 K A A e _ _ Φ Φ p p
  have T := o.aux_sym_10353 K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.aux_sym_10055 _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.aux_sym_6437 Φ'.aux_sym_6437 D w (P.iso ⊤),
    o.aux_sym_10055 _ _ _ _ _ _ _ _ _ _ _ (aux_lem_30482 Φ u) (aux_lem_30482 Φ' u') (o.aux_sym_8400 K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.aux_sym_2808 K A B _ _ Φ Φ' _).1 D P'.aux_sym_8081, o.tsub K A A _ Φ _ D₀ P'.sub P'.aux_sym_9431, (o.aux_sym_2808 K A B _ _ Φ Φ' _).2 D₀ P'.aux_sym_4418,
    T, o.aux_sym_8107 K A A Φ _ T⟩

end aux_sym_9716
