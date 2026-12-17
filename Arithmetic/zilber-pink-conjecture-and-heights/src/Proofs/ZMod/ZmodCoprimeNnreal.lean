import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem zmod_lem_118 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem aux_lem_23982 : auxDef_4610 := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP h_step_8840 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.aux_sym_9930 z E (zmod_lem_118 h_step_8840 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => aux_decl_574 h (aux_decl_774 a.q a.aux_sym_9930 z E α)) = aux_decl_774 a.q a.aux_sym_9930 z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show aux_decl_574 h (E (β, false)) ω + ((z (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * aux_decl_574 h (E (β, true)) ω =
          E (β, false) ω + ((z (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.aux_sym_9930 (G.aux_sym_788.aux_sym_73 β) * aux_decl_574 h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.aux_sym_9930 (G.aux_sym_788.aux_sym_73 β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (aux_decl_774 a.q a.aux_sym_9930 z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (aux_decl_774 a.q a.aux_sym_9930 z E) (G.wt dep s t)).step b
    rw [← AuxStruct53.aux_sym_4406, ← AuxStruct53.aux_eq_lem_22, hz.aux_sym_2144 _ _ h hF, hfix]
  · intro P hP h_step_8840 E hE h hh
    induction x with
    | atom i => exact hU i P hP h_step_8840 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [AuxStruct26.Hom.aux_sym_1511, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [AuxStruct26.Hom.aux_eq_lem_2067, ihx, ihy]

end aux_sym_5167.E.AuxStruct286
