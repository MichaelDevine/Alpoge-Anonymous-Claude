import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.General.AuxLemmas460

namespace AuxNs4304

open SchemeGaloisNs NumberField

def numberFieldDef_54 : Prop := ∀ (K : AuxStruct297) [NumberField K] (X : AuxNs4256 K),
  (∃ n, ∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 X w) ∧ ∃ S : Finset (AuxNs5604 K), ∀ w ∉ S, AuxNs6688 X w

theorem aux_iff_lem_249 {K : AuxStruct297} {w : AuxNs5604 K} (E : AuxNs79 w) (n : ℕ) : aux_sym_4569 w n ↔ E.p ∣ n := by
  rw [aux_sym_4569, E.above, show ((((n : ℤ) : 𝓞 K) : K) : aux_sym_4014) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) aux_sym_4014) n,
    map_intCast, AuxNs1944.AuxNs5077.norm_lem_9, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem aux_sym_1929 : numberFieldDef_54 := by
  intro K _ X
  obtain ⟨m, hm⟩ := AuxNs1944.aux_lem_22420 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : AuxNs5604 K, ¬ aux_sym_4569 w m.factorial → AuxNs6688 X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    aux_sym_3628.ext (hm E.p E.e (not_le.1 fun le => hw ((aux_iff_lem_249 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (aux_iff_lem_249 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((aux_iff_lem_249 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end AuxNs4304
