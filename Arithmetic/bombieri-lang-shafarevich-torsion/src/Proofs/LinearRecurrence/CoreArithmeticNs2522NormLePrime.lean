import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.LinearRecurrence.LinearRecurrenceNs142LinearRecurrenceIff
import Proofs.TensorLiouville.TensorLiouvilleNs198TensorLiouvilleIff
import Proofs.ArtinGalois.LinearRecurrenceNs24ArtinGaloisExists

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 Polynomial LinearRecurrenceNs142 LinearRecurrenceNs142.LinearRecurrenceNatNs8

theorem norm_le_of_prime_lem_106 {b p : ℕ} [Fact p.Prime] (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl p) {w : SchemesCurvesGaloisNs4.AlgebraicNumbers} (h : w ∈ CoreArithmeticNs1004 b)
    (w₀ : w ≠ 0) (hp : b < p) : 1 ≤ ‖ι w‖ := by
  obtain ⟨g, g₀, -, hb, hg⟩ := h
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g g₀ 0
  rw [C_0, sub_zero] at e hq
  rw [X_dvd_iff] at hq
  have h₁ : (q.coeff 0).natAbs ≤ b := coeff_X_pow_mul q _ 0 ▸ e ▸ hb _
  rw [e, map_mul, map_pow, aeval_X, mul_eq_zero_iff_left (pow_ne_zero _ w₀), ← q.X_mul_divX_add, map_add, map_mul,
    aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at hg
  by_contra! lt
  have h₂ (r : ℤ[X]) : ‖ι (aeval w r)‖ ≤ 1 := by
    induction r using Polynomial.induction_on' with
    | add r s hr hs => exact map_add (aeval w) r s ▸ map_add ι _ _ ▸
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr hs)
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, norm_mul, norm_pow, eq_intCast, map_intCast]
      exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one _ a)).trans
        (pow_le_one₀ (norm_nonneg _) lt.le)
  have h₃ : ‖((q.coeff 0 : ℤ) : ℚ_[p])‖ < 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), map_intCast, ← map_intCast ι, ← eq_intCast (algebraMap ℤ SchemesCurvesGaloisNs4.AlgebraicNumbers), ← hg,
      map_neg, norm_neg, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h₂ _)).trans_lt lt
  have h₄ := Nat.le_of_dvd (Int.natAbs_pos.2 hq) (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h₃))
  omega

theorem prime_norm_abs_iff_lem_2 {n b : ℕ} {u : SchemesCurvesGaloisNs4.AlgebraicNumbers} {l : List SchemesCurvesGaloisNs4.AlgebraicNumbers} (h : ∀ z ∈ l, z / u ∈ CoreArithmeticNs1004 b) :
    CoreArithmeticNs2390 n u {z | z ∈ l} ↔ (∃ z ∈ l, ¬ z = 0) ∧ (u = 0 ∨ ∀ p ∈ List.range (b + 1), n < p →
      ¬ ∃ (_ : Fact p.Prime) (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl p), ∀ z ∈ l, ‖ι (z / u)‖ < 1) := by
  have key {p} [Fact p.Prime] (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl p) (u₀ : u ≠ 0) (z) : 1 ≤ ‖ι (z / u)‖ ↔ ‖ι u‖ ≤ ‖ι z‖ := by
    rw [map_div₀, norm_div, one_le_div (norm_pos_iff.2 ((map_ne_zero ι).2 u₀))]
  refine ⟨fun d => ⟨?_, or_iff_not_imp_left.2 fun u₀ p _ hp ⟨_, ι, k⟩ => ?_⟩, fun ⟨⟨z, hz, z₀⟩, d⟩ p _ ι hp => ?_⟩
  · obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (n + 1)
    have := Fact.mk pr
    have := AlgebraicClosure.isAlgebraic ℚ
    exact (d p (IsAlgClosed.lift : SchemesCurvesGaloisNs4.AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p) hp).imp fun z k => ⟨k.1, k.2.1⟩
  · obtain ⟨z, hz, -, le⟩ := d p ι hp
    exact (k z hz).not_ge ((key ι u₀ z).2 le)
  obtain rfl | u₀ := eq_or_ne u 0
  · exact ⟨z, hz, z₀, by simp⟩
  obtain lt | le := lt_or_ge b p
  · exact ⟨z, hz, z₀, (key ι u₀ z).1 (norm_le_of_prime_lem_106 ι (h z hz) (div_ne_zero z₀ u₀) lt)⟩
  by_contra! o
  refine d.resolve_left u₀ p (List.mem_range.2 (by omega)) hp ⟨_, ι, fun w hw => ?_⟩
  obtain rfl | w₀ := eq_or_ne w 0
  · simp
  · exact not_le.1 (mt (key ι u₀ w).1 (o w hw w₀).not_ge)

variable [Primcodable SchemesCurvesGaloisNs4.AlgebraicNumbers] [ComputableTypeclass]

theorem prime_norm_exists_of_computable_lem_2 : ComputablePred fun x : ℕ × List SchemesCurvesGaloisNs4.AlgebraicNumbers =>
    ∃ (_ : Fact x.1.Prime) (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl x.1), ∀ z ∈ x.2, ‖ι z‖ < 1 := by
  obtain ⟨S, s₁, s₂⟩ := LinearRecurrenceNs24.computable_iff_lem_20
  refine (TensorLiouvilleNs198.tensor_liouville_eq_of_prime_computable_lem linear_recurrence_eq_lem_624 artin_galois_eq_lem_8308 (LinearRecurrenceNs10.core_arithmetic_lt_of_computable_lem (n := List.length)
    (nat_deg_norm_le_lem.comp (g := fun y : List SchemesCurvesGaloisNs4.AlgebraicNumbers × ℕ => ((S y.1).2, 0)) (by fun_prop) (l := fun y => [y.2])
      (by fun_prop)) (by fun_prop)) Computable.id).of_eq fun x => exists₂_congr fun _ ι => ?_
  simp only [List.getD_cons_zero, pow_zero, id, List.forall_mem_iff_getElem]
  refine forall₂_congr fun i hi => ?_
  rw [List.getD_eq_getElem _ _ hi]
  exact and_iff_right (nat_deg_le_of_prime_lem ι (((s₂ _).2 _).1 ((s₂ _).1 _ (List.getElem_mem hi))))

theorem abs_mem_of_computable_lem_2 :
    ComputablePred fun x : ℕ × SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers => CoreArithmeticNs2390 x.1 x.2.1 {z | z ∈ x.2.2} := by
  obtain ⟨S, s₁, s₂⟩ := LinearRecurrenceNs24.computable_iff_lem_20
  have r : Computable fun x : ℕ × SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers => x.2.2.map (· / x.2.1) := by fun_prop
  refine ComputablePred.of_eq ?_ fun x => (prime_norm_abs_iff_lem_2 (b := (S (x.2.2.map (· / x.2.1))).2) fun z hz =>
    ((s₂ _).2 _).1 ((s₂ _).1 _ (List.mem_map_of_mem hz))).symm
  refine computable_eq_lem_1214 (computable_exists_lem_16 (computable_eq_lem_590 .snd (.const 0)).not (by fun_prop)) (computable_eq_lem_870 (computable_eq_lem_590 (by fun_prop) (.const 0))
    (computable_mem_lem_4 (computable_iff_lem_10 (computable_lt_lem_8 (by fun_prop) .snd) (ComputablePred.not ?_)) (computable_eq_lem_14 (add (Computable.snd.comp (s₁.comp r)) (.const 1)))))
  exact (computable_eq_lem_722 prime_norm_exists_of_computable_lem_2 (Computable.snd.pair (r.comp .fst))).of_eq fun x => by simp only [List.forall_mem_map]

end CoreArithmeticNs2522
