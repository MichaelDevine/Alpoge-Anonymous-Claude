import Proofs.Galois.GaloisIntermediateFieldNumberField18
import Proofs.General.AuxLeLemmas4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNonempty
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033 aux_sym_7646.B aux_sym_7646.BirationalCaseInternal aux_sym_7646.C aux_sym_7646.C.AuxNs953
open IntermediateField hiding map

namespace aux_sym_7646.L

theorem aux_lem_31546 : AuxStruct259 → finrankIdealExpDef_2 → idealAlgHomCardDef_2 → intermediateFieldNumberFieldFinrankDef_64 → intermediateFieldRingHomAlgHomDef_5 → finsetDef_24 := by
  intro o ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ aux_sym_8248
  have ad := fun f g a b => ((o.fld_1204 f g).2 a b).1
  have aux_sym_2765 := fun f g a b => ((o.fld_1204 f g).2 a b).2.1
  refine ⟨fun σ => c₂ σ + (c₄ (c₃ σ) + (2 * c₃ σ + 1) + c₃ σ * c₃ σ + 1) + 1, ad _ _ (ad _ _ p₂ (ad _ _ (ad _ _ (ad _ _
    (p₄.comp p₃) (ad _ _ (aux_sym_2765 _ _ (.const 2) p₃) (.const 1))) (aux_sym_2765 _ _ p₃ p₃)) (.const 1))) (.const 1), ?_⟩
  intro σ N n d K _ _ S hσ
  beta_reduce
  obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := aux_sym_8622 S
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ
  refine (aux_decl_297 (s := AuxNs164 K) (Real.exp_pos (((2 * finrank ℚ K) ^ c₄ (c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) *
    AuxNs954.aux_decl_449 S)).le t2 fun J aux_sym_5761 => ?_).imp fun U u =>
      ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans aux_sym_5336))
    exact_mod_cast AuxNs49.ad r2 le_rfl (AuxNs49.ad r2 (AuxNs49.aux_sym_255 le_rfl (AuxNs49.aux_sym_13 r2 _)) (AuxNs49.aux_sym_13 r2 _))
  by_cases ex : ∃ I, AuxNs164 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ J R z aux_sym_5761 hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) aux_sym_5270
  obtain ⟨𝓛, l1, aux_sym_1247⟩ := h₄ (c₃ σ) K (AlgebraicClosure K) _ m0
  have aux_sym_9054 : ∀ {I : Ideal (aux_sym_123 N K)} {x : Fin N → R} {W : IntermediateField K R}, auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, auxDef_3164 (I.map (map (algebraMap K K))) y :=
    fun h w => aux_decl_44 h (o.field N K _ _).1 (fun f m q c => aux_sym_8725.aux_sym_5205 q c _) w
  obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_357 (p := fun (I : Ideal (aux_sym_123 N K)) (W : IntermediateField K R) => AuxNs168 n d S I ∧ ∃ x : Fin N → R,
      auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (aux_sym_8248 K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 aux_sym_1247 a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(aux_sym_9054 h w).elim fun y q => aux_sym_8725.aux_lem_433 q.2, fun a q => by
          obtain ⟨b, r⟩ := aux_sym_3431 h (q.algHom W.val) (C.aux_sym_10644.aux_sym_4111 (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.fld_275 N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, aux_sym_373 (abs_nonneg _) aux_sym_5336 aux_sym_5555 a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := C.AuxNs953.aux_lem_361 h' hz
  obtain ⟨I', m, -, y, q, w⟩ := aux_sym_8753 I _ ⟨g, _, aux_sym_192 e h, rfl⟩
  obtain ⟨s, s1⟩ := aux_sym_9054 (aux_sym_192 e h) rfl
  obtain ⟨s', s2⟩ := aux_sym_9054 q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end aux_sym_7646.L
