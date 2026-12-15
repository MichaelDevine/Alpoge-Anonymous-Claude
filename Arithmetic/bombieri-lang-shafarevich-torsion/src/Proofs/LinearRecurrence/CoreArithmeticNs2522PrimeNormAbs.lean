import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeNormExists
import Proofs.LinearRecurrence.CoreArithmeticNs2522NormLePrime

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 LinearRecurrenceNs142 LinearRecurrenceNs142.LinearRecurrenceNatNs8

theorem prime_norm_abs_iff_lem {b : ℕ} {δ u : SchemesCurvesGaloisNs4.AlgebraicNumbers} {l : List SchemesCurvesGaloisNs4.AlgebraicNumbers} (h : ∀ z ∈ l, z / u ∈ CoreArithmeticNs1004 b) :
    IsPrimeNormExistsPred2 δ u {z | z ∈ l} ↔ δ = 0 ∨ (∃ z ∈ l, ¬ z = 0) ∧ (u = 0 ∨ ∀ p ∈ List.range (b + 1),
      ¬ ∃ (_ : Fact p.Prime) (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl p), ‖ι δ‖ = 1 ∧ ∀ z ∈ l, ‖ι (z / u)‖ < 1) := by
  have key {p} [Fact p.Prime] (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl p) (u₀ : u ≠ 0) (z) :
      1 ≤ ‖ι (z / u)‖ ↔ ‖ι u‖ ≤ ‖ι z‖ := by
    rw [map_div₀, norm_div, one_le_div (norm_pos_iff.2 ((map_ne_zero ι).2 u₀))]
  obtain rfl | δ₀ := eq_or_ne δ 0
  · exact iff_of_true (fun p _ ι e => by simp at e) (.inl rfl)
  rw [or_iff_right δ₀]
  refine ⟨fun d => ⟨?_, or_iff_not_imp_left.2 fun u₀ p _ ⟨_, ι, e, k⟩ => ?_⟩, fun ⟨⟨z, hz, z₀⟩, d⟩ p _ ι e => ?_⟩
  · obtain ⟨c, hc⟩ := ArtinGaloisNs1542.abs_exists_lem_528 [δ, δ⁻¹]
    obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (c + 1)
    have := Fact.mk pr
    have := AlgebraicClosure.isAlgebraic ℚ
    let ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl p := (IsAlgClosed.lift : SchemesCurvesGaloisNs4.AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p)
    have h₁ := norm_le_of_prime_lem_106 ι (hc δ (by simp)) δ₀ hp
    have h₂ := norm_le_of_prime_lem_106 ι (hc δ⁻¹ (by simp)) (inv_ne_zero δ₀) hp
    rw [map_inv₀, norm_inv, one_le_inv₀ (zero_lt_one.trans_le h₁)] at h₂
    exact (d p ι (h₂.antisymm h₁)).imp fun z k => ⟨k.1, k.2.1⟩
  · obtain ⟨z, hz, -, le⟩ := d p ι e
    exact (k z hz).not_ge ((key ι u₀ z).2 le)
  obtain rfl | u₀ := eq_or_ne u 0
  · exact ⟨z, hz, z₀, by simp⟩
  obtain lt | le := lt_or_ge b p
  · exact ⟨z, hz, z₀, (key ι u₀ z).1 (norm_le_of_prime_lem_106 ι (h z hz) (div_ne_zero z₀ u₀) lt)⟩
  by_contra! o
  refine d.resolve_left u₀ p (List.mem_range.2 (by omega)) ⟨_, ι, e, fun w hw => ?_⟩
  obtain rfl | w₀ := eq_or_ne w 0
  · simp
  · exact not_le.1 (mt (key ι u₀ w).1 (o w hw w₀).not_ge)

theorem prime_norm_exists_of_computable_lem [Primcodable SchemesCurvesGaloisNs4.AlgebraicNumbers] [ComputableTypeclass] :
    ComputablePred fun x : ℕ × SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers =>
      ∃ (_ : Fact x.1.Prime) (ι : SchemesCurvesGaloisNs4.AlgebraicNumbers →+* PadicAlgCl x.1), ‖ι x.2.1‖ = 1 ∧ ∀ z ∈ x.2.2, ‖ι z‖ < 1 := by
  obtain ⟨S, s₁, s₂⟩ := LinearRecurrenceNs24.computable_iff_lem_20
  have r : Computable fun a : SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers => a.1 :: a.1⁻¹ :: a.2 := by fun_prop
  have D := nat_deg_norm_le_lem.comp
    (g := fun y : (SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers) × ℕ => ((S (y.1.1 :: y.1.1⁻¹ :: y.1.2)).2, 0))
    ((Computable.snd.comp (s₁.comp (r.comp .fst))).pair (.const 0)) (l := fun y => [y.2]) (by fun_prop)
  refine (TensorLiouvilleNs198.tensor_liouville_eq_of_prime_computable_lem linear_recurrence_eq_lem_624 artin_galois_eq_lem_8308
    ((D.index (g := fun a => (a, 0)) (by fun_prop)).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 ((D.index (g := fun a => (a, 1)) (by fun_prop)).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264
      (LinearRecurrenceNs10.core_arithmetic_lt_of_computable_lem (n := fun a => a.2.length)
        (D.index (g := fun y : (SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers) × ℕ => (y.1, y.2 + 2)) (by fun_prop)) (by fun_prop))))
    r).of_eq fun x => exists₂_congr fun _ ι => ?_
  have deg : ∀ z ∈ x.2.1 :: x.2.1⁻¹ :: x.2.2,
      (minpoly ℚ_[x.1] (ι z)).natDegree ≤ (S (x.2.1 :: x.2.1⁻¹ :: x.2.2)).2 :=
    fun z hz => nat_deg_le_of_prime_lem ι (((s₂ _).2 _).1 ((s₂ _).1 _ hz))
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, List.forall_mem_iff_getElem]
  rw [and_iff_right (deg _ (by simp)), and_iff_right (deg _ (by simp)), ← and_assoc]
  refine and_congr ?_ (forall₂_congr fun i hi => ?_)
  · rw [not_lt, not_lt, map_inv₀, norm_inv]
    refine ⟨fun k => le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le k.1)).1 k.2) k.1, fun k => ?_⟩
    simp [k]
  · rw [List.getD_eq_getElem _ _ hi]
    exact and_iff_right (deg _ (by simp))

theorem abs_mem_of_computable_lem_6 [Primcodable SchemesCurvesGaloisNs4.AlgebraicNumbers] [ComputableTypeclass] :
    ComputablePred fun x : SchemesCurvesGaloisNs4.AlgebraicNumbers × SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers => IsPrimeNormExistsPred2 x.1 x.2.1 {z | z ∈ x.2.2} := by
  obtain ⟨S, s₁, s₂⟩ := LinearRecurrenceNs24.computable_iff_lem_20
  have r : Computable fun x : SchemesCurvesGaloisNs4.AlgebraicNumbers × SchemesCurvesGaloisNs4.AlgebraicNumbers × List SchemesCurvesGaloisNs4.AlgebraicNumbers => x.2.2.map (· / x.2.1) := by fun_prop
  refine ComputablePred.of_eq ?_ fun x => (prime_norm_abs_iff_lem (b := (S (x.2.2.map (· / x.2.1))).2) fun z hz =>
    ((s₂ _).2 _).1 ((s₂ _).1 _ (List.mem_map_of_mem hz))).symm
  refine computable_eq_lem_870 (computable_eq_lem_590 .fst (.const 0)) (computable_eq_lem_1214 (computable_exists_lem_16 (computable_eq_lem_590 .snd (.const 0)).not (by fun_prop))
    (computable_eq_lem_870 (computable_eq_lem_590 (by fun_prop) (.const 0))
      (computable_mem_lem_4 (ComputablePred.not ?_) (computable_eq_lem_14 (add (Computable.snd.comp (s₁.comp r)) (.const 1))))))
  exact (computable_eq_lem_722 prime_norm_exists_of_computable_lem
    (Computable.snd.pair ((Computable.fst.comp .fst).pair (r.comp .fst)))).of_eq fun x => by
      simp only [List.forall_mem_map]

end CoreArithmeticNs2522
