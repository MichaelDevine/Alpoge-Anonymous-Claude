import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_24388 : auxDef_1400 := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : aux_sym_9762 L (S.K i) => (⟨i, P⟩ : S.aux_sym_10325) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have aux_sym_1945 : ∀ i P, S.aux_sym_5043 i P = if ⟨i, P⟩ ∈ S.aux_decl_114 then 1 else 0 := fun i P =>
    AuxNs84.aux_eq_lem_7444 _ ((S.aux_decl_114.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.aux_sym_61 (S.gen β) = (S.X β.1).K β.2 + S.aux_sym_5043 β.1 β.2 := fun β => by
    have p1 := β.2.aux_eq_lem_12895 hC.fld_1474
    have p0 := β.2.aux_ne_zero_lem_266 hC.fld_1474
    obtain ⟨d0, d1⟩ := (S.X β.1).aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 β.2 p1
    rw [AuxNs5357.gen, aux_sym_1945, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.aux_eq_lem_10546 hC.aux_sym_7194 p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.aux_eq_lem_10546 hC.aux_sym_7194 one_ne_zero d0, β.2.aux_lem_603 hC.aux_sym_7194]; ring⟩
  refine ⟨fun i => ?_, aux_sym_1945, ge, fun n E q hE => ?_⟩
  · rw [AuxNs5357.d, AuxNs84.aux_lem_25787, hC.fld_1093, AuxNs84.aux_sym_377, Finsupp.sum_of_support_subset _
      (s := S.aux_decl_114.preimage _ (inj i).injOn) (fun P h => by simpa [aux_sym_1945] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (aux_sym_1945 i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, AuxNs5357.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.aux_sym_5043 i + E i)) → ∀ β ∈ S.aux_decl_114,
      β.2.aux_decl_218 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.aux_sym_1014 hC.aux_sym_7194 ((hC.aux_sym_3971 _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.aux_sym_61 (S.gen β ^ n))))
    rw [β.2.aux_eq_lem_11419 hC.aux_sym_7194 (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.aux_sym_5043 i + E i)) ∧ ∀ β ∈ S.aux_decl_114,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1 * S.gen (S.aux_sym_2786 β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => aux_sym_9762.aux_lem_530 _ hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.aux_sym_1375.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.aux_sym_10325 => (γ.2.aux_iff_lem_8 hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, aux_sym_9762.aux_lem_119 _ hC c (reg h.1 β hβ),
          aux_sym_9762.aux_lem_119 _ hC c (reg h.1 _ (S.aux_sym_1375.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end aux_sym_5167.AuxNs6291.aux_sym_141
