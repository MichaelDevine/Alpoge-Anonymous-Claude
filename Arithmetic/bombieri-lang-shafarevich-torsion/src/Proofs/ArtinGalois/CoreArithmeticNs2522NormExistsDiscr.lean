import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.ArtinGalois.ArtinGaloisNs2628DiscrLeFinrank
import Proofs.ArtinGalois.LinearRecurrenceNs24ArtinGaloisExists

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField ArtinGaloisNs790.ArtinGaloisNs2322

variable {L : AlgClosureLoc10} [NumberField L] {p n : ℕ}

private theorem norm_exists_of_discr_prime_lem [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : AlgebraicNumbers →+* PadicAlgCl p) {γ : RingAut AlgebraicNumbers}
    {z : AlgebraicNumbers} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := norm_le_lem_284 (ideal_eq_of_discr_lem_2 h) (ι.comp ((γ : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap L AlgebraicNumbers)))
    (ι.comp (algebraMap L AlgebraicNumbers)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) AlgebraicNumbers
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (norm_le_lem_466 ((ι.comp ((γ : AlgebraicNumbers →+* AlgebraicNumbers).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem artin_galois_eq_lem_8414 : IsDiscrPrimeIffPred := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : AlgClosureLoc10) := {}
    refine ArtinGaloisNs2628.discr_dvd_of_prime_lem (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((SchemesCurvesNs36.CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ AlgebraicNumbers), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := norm_exists_of_discr_prime_lem (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (combinatorics_graph_le_of_fin_place_lem_2 (ι.comp (algebraMap L AlgebraicNumbers)) _))

private theorem polynomial_rings_ne_zero_lem_2 [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : ArtinGaloisNs790.ArtinGaloisNs1190 L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (prime_eventually_lem ι).asIdeal := (prime_eventually_lem ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((ideal_val_norm_iff_lem ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (prime_eventually_lem ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (prime_eventually_lem ι).asIdeal * I ≤ (prime_eventually_lem ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (prime_eventually_lem ι).irreducible.not_isUnit ((prime_eventually_lem ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have deriv_norm_eventually_lem := val_eq_of_prime_spectrum_ideal_lem_4 (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := val_norm_eq_lem ι deriv_norm_eventually_lem (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ norm_iff_lem_72.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [val_norm_eq_lem ι deriv_norm_eventually_lem hz, le_antisymm (c x y k ι hy) up, norm_lt_lem_4, inv_zpow']⟩
  have h2 := discr_finrank_norm_le_lem le_rfl (norm_le_lem_284 hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_iff_lem_72.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem discr_prime_lt_lem_2 {z : AlgebraicNumbers} [NumberField ℚ⟮z⟯] :
    IsPrimeLtPred12 n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => LinearRecurrenceNs142.LinearRecurrenceNatNs8.abs_iff_lem_164.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (artin_galois_eq_lem_8414 _ n)

private theorem artin_galois_eq_lem_78 (z : AlgebraicNumbers) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem abs_mem_lem_60 {z : AlgebraicNumbers} : IsPrimeLtPred12 n z ↔ ∃ l : List AlgebraicNumbers,
    (∀ x ∈ l, CoreArithmeticNs2390 n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut AlgebraicNumbers, γ z = z ∨ CoreArithmeticNs2390 n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := artin_galois_eq_lem_78 z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using combinatorics_graph_le_of_fin_place_lem_2 (ι.comp (algebraMap ℚ⟮z⟯ AlgebraicNumbers)) _⟩
  · obtain ⟨i, hi⟩ := norm_exists_of_discr_prime_lem (discr_prime_lt_lem_2.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem prime_abs_mem_lem {z : AlgebraicNumbers} : ¬ IsPrimeLtPred12 n z ↔ ∃ w : AlgebraicNumbers × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ CoreArithmeticNs2390 n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : AlgebraicNumbers)]} ∧
      ¬ CoreArithmeticNs2390 n w.1 {v | v ∈ [(w.2.1 : AlgebraicNumbers)]} := by
  have := artin_galois_eq_lem_78 z
  rw [discr_prime_lt_lem_2]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := polynomial_rings_ne_zero_lem_2 h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ AlgebraicNumbers) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (combinatorics_graph_le_of_fin_place_lem_2 (τ.comp (algebraMap ℚ⟮z⟯ AlgebraicNumbers)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : AlgebraicNumbers →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := ideal_eq_of_discr_lem_2 (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ AlgebraicNumbers)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (norm_iff_lem_72.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [norm_lt_lem_4, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ measurable_lt_lem_8.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ measurable_lt_lem_8).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt norm_iff_lem_72.1 c))

open LinearRecurrenceNs142.LinearRecurrenceNatNs8

attribute [local irreducible] Computable ComputablePred REPred CoreArithmeticNs2390 IsPrimeLtPred12 tensor_liouville_prop_lem_132

variable [Primcodable AlgebraicNumbers]
  (schemes_curves_exists_lem_30 : ComputablePred fun x : ℕ × AlgebraicNumbers × List AlgebraicNumbers => CoreArithmeticNs2390 x.1 x.2.1 {z | z ∈ x.2.2})
include schemes_curves_exists_lem_30

private theorem computable_abs_mem_lem {α : Type} [Primcodable α] {f : α → ℕ} {u : α → AlgebraicNumbers} {l : α → List AlgebraicNumbers}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => CoreArithmeticNs2390 (f a) (u a) {z | z ∈ l a} :=
  (computable_eq_lem_722 schemes_curves_exists_lem_30 (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [ComputableTypeclass]

private theorem abs_mem_of_computable_lem {I : List AlgebraicNumbers × List AlgebraicNumbers → List (List AlgebraicNumbers)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × AlgebraicNumbers) × List AlgebraicNumbers => (∀ x ∈ a.2, CoreArithmeticNs2390 a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), tensor_liouville_prop_lem_132 (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      CoreArithmeticNs2390 a.1.1 1 {w | w ∈ a.2.map fun x => tensor_liouville_prop_lem_132 (a.1.2 :: a.2) t x - x} := by
  refine computable_eq_lem_1214 ?_ ?_
  · refine computable_mem_lem_4 ?_ (by fun_prop)
    exact computable_abs_mem_lem schemes_curves_exists_lem_30 (by fun_prop) .snd (.const _)
  refine computable_mem_lem_4 ?_ (by fun_prop)
  exact computable_eq_lem_870 (computable_eq_lem_590 (by fun_prop) (by fun_prop)) (computable_abs_mem_lem schemes_curves_exists_lem_30 (by fun_prop) (.const _) (by fun_prop))

private theorem prime_abs_mem_of_computable_lem : ComputablePred fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    CoreArithmeticNs2390 b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : AlgebraicNumbers)]} ∧
      ¬ CoreArithmeticNs2390 b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : AlgebraicNumbers)]} := by
  have h₁ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => [(b.2.2.1 : AlgebraicNumbers)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := computable_eq_lem_722 (LinearRecurrenceNs142.LinearRecurrenceNs24.linear_recurrence_mem_of_computable_lem_6 LinearRecurrenceNs142.artin_galois_eq_lem_8308) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact computable_eq_lem_1214 (prime_computable_eq_lem h₃) (computable_eq_lem_1214 h₆ (computable_eq_lem_1214 
    (computable_abs_mem_lem schemes_curves_exists_lem_30 h₁ (card_sum_mem_lem_40 h₂ h₅) h₄) 
    (computable_abs_mem_lem schemes_curves_exists_lem_30 h₁ h₂ h₄).not))

end

theorem artin_galois_eq_of_computable_lem_10 (field : IsComputableEqPred28) :
    ComputablePred fun x : ℕ × AlgebraicNumbers => IsPrimeLtPred12 x.1 x.2 := by
  have : ComputableTypeclass := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.linear_recurrence_mem_of_computable_lem LinearRecurrenceNs142.artin_galois_eq_lem_8308
  have yes := LinearRecurrenceNs142.ArtinGaloisNs1542.computable_exists_lem_44 (abs_mem_of_computable_lem schemes_curves_exists_lem_30 hI)
  have no := LinearRecurrenceNs142.ArtinGaloisNs1542.computable_exists_lem_44 (prime_abs_mem_of_computable_lem schemes_curves_exists_lem_30)
  simp only [← prime_abs_mem_lem] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [abs_mem_lem_60]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut AlgebraicNumbers) : tensor_liouville_prop_lem_132 (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => tensor_liouville_prop_lem_132 (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨artin_galois_eq_lem_2212 γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [artin_galois_eq_lem_2212 γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end CoreArithmeticNs2522
