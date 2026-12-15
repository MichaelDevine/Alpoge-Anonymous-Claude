import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CoreArithmetic.ArtinGaloisNs790CoreArithmeticEq

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField

def IsCoreArithmeticIffPred34 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (X : SchemesCurvesNs602 K),
  (∃ n, ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 X w) ∧ ∃ S : Finset (ArtinGaloisNs2550 K), ∀ w ∉ S, ArtinGaloisNs3078 X w

theorem val_iff_lem_74 {K : AlgClosureLoc10} {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (n : ℕ) : CoreArithmeticNs1746 w n ↔ E.p ∣ n := by
  rw [CoreArithmeticNs1746, E.above, show ((((n : ℤ) : 𝓞 K) : K) : AlgebraicNumbers) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) AlgebraicNumbers) n,
    map_intCast, ArtinGaloisNs790.ArtinGaloisNs2322.norm_eq_lem_126, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem core_arithmetic_eq_lem_4054 : IsCoreArithmeticIffPred34 := by
  intro K _ X
  obtain ⟨m, hm⟩ := ArtinGaloisNs790.core_arithmetic_eq_lem_17312 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : ArtinGaloisNs2550 K, ¬ CoreArithmeticNs1746 w m.factorial → ArtinGaloisNs3078 X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    ArtinGaloisNs1088.ext (hm E.p E.e (not_le.1 fun le => hw ((val_iff_lem_74 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (val_iff_lem_74 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((val_iff_lem_74 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end CoreArithmeticNs2522
