import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNonempty
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomLe3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe5
set_option autoImplicit false

namespace aux_sym_7646.C
open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033 aux_sym_7646.B aux_sym_7646.BirationalCaseInternal AuxNs953
open IntermediateField hiding map

theorem AuxNs953.aux_lem_361 {Ω R R' : Type} [Field Ω] [Field R] [Field R'] [Algebra Ω R] [Algebra Ω R'] {N : ℕ} {P : Ideal (aux_sym_123 N Ω)} {x : Fin N → R} {x' : Fin N → R'}
    (h : auxDef_3164 P x) (h' : auxDef_3164 P x') : Nonempty (R ≃ₐ[Ω] R') := by
  have e : ∀ f m, IsHomogeneous f m → (aeval x f = 0 ↔ aeval x' f = 0) := fun f m q => (h.1 f m q).symm.trans (h'.1 f m q)
  have z : ∀ l, x l = 0 ↔ x' l = 0 := fun l => by simpa using e (X l) 1 (isHomogeneous_X _ _)
  by_cases n : ∃ l, x l ≠ 0
  · obtain ⟨l, n⟩ := n
    have n' := mt (z l).2 n
    refine aux_sym_8725.aux_sym_369 (aux_sym_8725.aux_sym_2804 n h.2) (aux_sym_8725.aux_sym_2804 n' h'.2) fun f => ?_
    obtain ⟨g, p, q⟩ := aux_sym_8725.aux_sym_6613 l f
    exact (q R x n).symm.trans ((e g _ p).trans (q R' x' n'))
  · have k : ∀ l, x l = 0 := fun l => by_contra fun r => n ⟨l, r⟩
    refine aux_sym_8725.aux_sym_369 (y := (0 : Fin N → R)) (y₂ := (0 : Fin N → R')) (top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, k]⟩)))
      (top_unique (h'.2.ge.trans (adjoin.mono _ _ _ fun w ⟨i, j, a⟩ => ⟨i, by simp [a, (z i).1 (k i)]⟩))) fun f => by simp

theorem aux_lem_4485 : AuxStruct259 → idealDef_41 → idealExpFinsetDef → idealAlgHomCardDef → intermediateFieldNumberFieldFinrankDef_39 → intermediateFieldRingHomAlgHomDef_5 → AuxNs6685.AuxNs2938 := by
  intro o ⟨c₁, p₁, h₁⟩ ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ aux_sym_8248
  have ad := fun f g a b => ((o.fld_1204 f g).2 a b).1
  have aux_sym_2765 := fun f g a b => ((o.fld_1204 f g).2 a b).2.1
  refine ⟨fun σ => c₁ σ + (c₂ σ + (c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ)), ad _ _ p₁ (ad _ _ p₂ (ad _ _ (aux_sym_2765 _ _ (p₄.comp (ad _ _ .id p₃))
    (ad _ _ (aux_sym_2765 _ _ (.const 2) p₃) (.const 1))) (aux_sym_2765 _ _ p₃ p₃))), ?_⟩
  rintro N n d K _ _ S _ rfl
  obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := aux_sym_8622 S
  generalize hσ : N + d + finrank ℚ K = σ
  refine ⟨fun I g => ?_, ?_⟩
  · obtain ⟨L, R, _, _, _, _, _, x, t, χ, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := h₁ σ N n d K S hσ.le I g
    exact ⟨L, R, _, ‹_›, _, _, _, x, t, χ, a1.trans le_self_add, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912.trans le_self_add,
      fun α => (a7 α).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) (zero_le_one.trans aux_sym_5336))⟩
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ.le
  refine (aux_decl_297 (s := AuxNs164 K) (Real.exp_pos ((c₄ (σ + c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) * AuxNs954.aux_decl_449 S)).le t2 fun J aux_sym_5761 => ?_).imp fun U u =>
    ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul, ← Nat.cast_add]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_add_self) (zero_le_one.trans aux_sym_5336))
  by_cases ex : ∃ I, AuxNs164 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ.le J R z aux_sym_5761 hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) aux_sym_5270
  obtain ⟨𝓛, l1, aux_sym_1247⟩ := h₄ (σ + c₃ σ) K (AlgebraicClosure K) _ (by omega) m0
  have aux_sym_9054 : ∀ {I : Ideal (aux_sym_123 N K)} {x : Fin N → R} {W : IntermediateField K R}, auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, auxDef_3164 (I.map (map (algebraMap K K))) y :=
    fun h w => aux_decl_44 h (o.field N K _ _).1 (fun f m q c => aux_sym_8725.aux_sym_5205 q c _) w
  obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_357 (p := fun (I : Ideal (aux_sym_123 N K)) (W : IntermediateField K R) => AuxNs168 n d S I ∧ ∃ x : Fin N → R,
      auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (aux_sym_8248 K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 (fun L r => aux_sym_1247 L (r.trans (Nat.cast_le.2 le_add_self))) a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(aux_sym_9054 h w).elim fun y q => aux_sym_8725.aux_lem_433 q.2, fun a q => by
          obtain ⟨b, r⟩ := aux_sym_3431 h (q.algHom W.val) (aux_sym_10644.aux_sym_4111 (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.fld_275 N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, aux_sym_373 (abs_nonneg _) aux_sym_5336 aux_sym_5555 a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := AuxNs953.aux_lem_361 h' hz
  obtain ⟨I', m, -, y, q, w⟩ := aux_sym_8753 I _ ⟨g, _, aux_sym_192 e h, rfl⟩
  obtain ⟨s, s1⟩ := aux_sym_9054 (aux_sym_192 e h) rfl
  obtain ⟨s', s2⟩ := aux_sym_9054 q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end aux_sym_7646.C
