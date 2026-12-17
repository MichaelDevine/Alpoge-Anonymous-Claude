import Proofs.Padic.PadicMatrixIdealLe
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs34 Eqv aux_sym_3395 aux_sym_10647)
variable {p n m N N' M : ℕ} {a b : aux_sym_5046 n (aux_sym_1633 p)} {q : auxDef_9580 p} {r : ℝ}
variable {g u x y : U n p}
theorem aux_lem_4290 (grp : coprimeDef_27) (red : auxDef_6625) (rat : auxDef_14024) (aux_sym_7314 : auxDef_6781) : submonoidDef_7 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, rat⟩ := rat D C g aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J aux_sym_5952 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have aux_sym_7167 := fun η η' => (r1 _ _ (aux_sym_5952 η)).1 _ _ (aux_sym_5952 η')
  have aux_sym_4350 := fun η : S => (r1 _ _ (aux_sym_5952 η)).2 (h η η.2).2.2.1
  have aux_sym_725 : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (aux_sym_5952 _)).1 _ _ (aux_sym_7167 η η').1).2.1 rfl
  let φ : S →* aux_sym_5046 e.s.N e.K := ⟨⟨J, by
    have := (aux_lem_26682 e.hH.1 (aux_sym_4350 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← aux_sym_725, one_mul]⟩, aux_sym_725⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, aux_iff_lem_186.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (aux_sym_2605.1 b q).aux_lem_16179 (aux_sym_10707 q 3) aux_lem_23791⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 (by omega)) (aux_sym_4350 η).1
  obtain ⟨f, hf⟩ := e.aux_sym_205 e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := aux_eq_lem_14141 aux_sym_7314 e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (aux_sym_4350 _).2.1 (aux_sym_4350 _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((aux_sym_7167 _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end aux_sym_6671.aux_sym_4504.aux_sym_8015
