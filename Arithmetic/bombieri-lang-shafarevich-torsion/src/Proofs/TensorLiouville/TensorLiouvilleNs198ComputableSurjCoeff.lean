import Proofs.TensorLiouville.TensorLiouvilleNs198TensorLiouvilleExists
import Proofs.LinearRecurrence.TensorLiouvilleNs198CoreArithmeticEq

namespace LinearRecurrenceNs142.TensorLiouvilleNs198

open LinearRecurrenceNatNs8 Filter Polynomial

theorem computable_surj_coeff_exists_lem : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def ArtinGaloisNs2632 (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def TensorLiouvilleNs6 (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ ArtinGaloisNs2632 g n

def primeDef_258 (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def ArtinGaloisNs2720 (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (primeDef_258 d (q 0)) * v (primeDef_258 d (q 1)) + v (primeDef_258 d (q 2)) = v (primeDef_258 d (q 3))

variable {g d}

theorem TensorLiouvilleNs6.congr {n : ℕ} {v w : ℕ → Ω} (h : TensorLiouvilleNs6 g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : TensorLiouvilleNs6 g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem TensorLiouvilleNs6.convex_measure_mem_lem_12 {k : ℕ} {v : ℕ → Ω} (h : TensorLiouvilleNs6 g d k.unpair.1 v) :
    v (primeDef_258 d k) ∈ ArtinGaloisNs2632 g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem nat_deg_exists_lem_22 {n i : ℕ} (h : i < d n + 1) : primeDef_258 d (Nat.pair n i) = Nat.pair n i := by
  rw [primeDef_258, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem core_arithmetic_le_lem_6356 (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, TensorLiouvilleNs6 g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ ArtinGaloisNs2632 g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem tensor_liouville_iff_lem_24 (x : ℕ → {v : ℕ → Ω // ∀ n, TensorLiouvilleNs6 g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, TensorLiouvilleNs6 g d n v}, ∀ q, ∃ᶠ n in atTop, (ArtinGaloisNs2720 d q (x n).1 ↔ ArtinGaloisNs2720 d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (primeDef_258 d k) = c := by
    intro k
    have hf : (ArtinGaloisNs2632 g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (primeDef_258 d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).convex_measure_mem_lem_12, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (primeDef_258 d k) = y (primeDef_258 d k) := fun k => by
    have := hy (primeDef_258 d k)
    rwa [show primeDef_258 d (primeDef_258 d k) = primeDef_258 d k from nat_deg_exists_lem_22 (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, nat_deg_exists_lem_22 hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [ArtinGaloisNs2720, hm]

end

theorem tensor_liouville_eq_of_computable_coeff_lem {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    LinearRecurrenceNs10 fun n _ _ v => TensorLiouvilleNs6 g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (computable_mem_lem_4 (r := fun n i => (g n).coeff i = 0) (computable_eq_lem_590 h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((LinearRecurrenceNs48.polynomialRingsDef_42 (A := ℕ × ℕ) (const 0)).eq (LinearRecurrenceNs48.polynomialRingsDef_42 (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).core_arithmetic_exists_of_computable_lem_4 (n := fun n => d n + 1) (by fun_prop)
  have a2 := (LinearRecurrenceNs48.sum_mem_of_computable_lem ((LinearRecurrenceNs48.int h2).mul ((LinearRecurrenceNs48.polynomialRingsDef_42 (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20
  refine ((a1.iff (((LinearRecurrenceNs48.polynomialRingsDef_42 (const 0)).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_128 ((LinearRecurrenceNs10.const a0).core_arithmetic_eq_lem_264 a2))).artin_galois_eq_of_computable_lem_16
    (const 1)).core_arithmetic_eq_lem_15498 fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [TensorLiouvilleNs6, ArtinGaloisNs2632, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [abelian_heights_eq_lem_1074 (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [abelian_heights_eq_lem_1074 hw] using h (matrix_linear_exists_lem_20 w v 0)

theorem tensor_liouville_eq_lem_906 (h : IsPrimeComputableExistsPred) : ∃ _ : Primcodable AlgebraicNumbers, ComputableTypeclass := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := computable_surj_coeff_exists_lem
  have hix : Computable (primeDef_258 d) := by unfold primeDef_258; fun_prop
  have core_arithmetic_eq_lem_15176 : ∀ j, LinearRecurrenceNs48 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (primeDef_258 d (x.2.1 j)) := fun j => LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)
  have hb : ∀ j, LinearRecurrenceNs10 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      TensorLiouvilleNs6 g d (x.2.1 j).unpair.1 v := fun j => (tensor_liouville_eq_of_computable_coeff_lem h1 h2 hd).index (by fun_prop)
  have h3 := prime_exists_of_computable_lem h (((LinearRecurrenceNs10.core_arithmetic_eq_lem_23606 hb).core_arithmetic_eq_lem_264 (((((core_arithmetic_eq_lem_15176 0).mul (core_arithmetic_eq_lem_15176 1)).add (core_arithmetic_eq_lem_15176 2)).eq (core_arithmetic_eq_lem_15176 3)).iff
    (LinearRecurrenceNs10.const (computable_eq_lem_590 (snd Computable.snd) (const true))))).linear_recurrence_mem_of_prime_computable_lem id')
  obtain ⟨x, hx⟩ := tensor_liouville_exists_of_computable_lem (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, TensorLiouvilleNs6 g d n v}) (fun p _ q v => ArtinGaloisNs2720 d q v.1)
    (fun p _ => nonempty_subtype.2 (core_arithmetic_le_lem_6356 hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => by
      obtain ⟨u, hu⟩ := core_arithmetic_le_lem_6356 (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if TensorLiouvilleNs6 g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : TensorLiouvilleNs6 g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have linear_recurrence_eq_lem_486 : ∀ j, TensorLiouvilleNs6 g d (primeDef_258 d (q.1 j)).unpair.1 v := fun j => by
          rw [primeDef_258, Nat.unpair_pair]; exact (core_arithmetic_eq_lem_15176 q hq).1 j
        simp only [ArtinGaloisNs2720, linear_recurrence_eq_lem_486, if_true]
        exact (core_arithmetic_eq_lem_15176 q hq).2,
      fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, core_arithmetic_eq_lem_15176 q hq⟩⟩⟩)
    fun p _ => tensor_liouville_iff_lem_24
  obtain ⟨v, core_arithmetic_eq_lem_15176, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, TensorLiouvilleNs6 g d n v) ∧
      ComputablePred fun q => ArtinGaloisNs2720 d q v :=
    ⟨_, (x 2 inferInstance).2, (computable_eq_lem_722 hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom AlgebraicNumbers)).map (IsCoreArithmeticEqPred10 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, IsCoreArithmeticEqPred10 2 z = v (primeDef_258 d k) := by
    intro k
    rcases (core_arithmetic_eq_lem_15176 k.unpair.1).convex_measure_mem_lem_12 with h5 | ⟨h5, core_arithmetic_eq_lem_23628⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at core_arithmetic_eq_lem_23628
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom AlgebraicNumbers).injective_int).2 h5) core_arithmetic_eq_lem_23628
  choose ν hν using this
  refine tensor_liouville_prop_of_computable_surj_lem (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, matrixLinearDef_936, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ AlgebraicNumbers) (Int.castRingHom AlgebraicNumbers), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (core_arithmetic_eq_lem_15176 n (IsCoreArithmeticEqPred10 2 z)).2 (Or.inr ⟨matrixLinearDef_936, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (IsCoreArithmeticEqPred10 2).injective (by rw [hν, nat_deg_exists_lem_22 hi, h5])⟩
  · simp only [ArtinGaloisNs2720, ← hν, ← map_mul, ← map_add, (IsCoreArithmeticEqPred10 2).injective.eq_iff]

end LinearRecurrenceNs142.TensorLiouvilleNs198

namespace LinearRecurrenceNs142

theorem tensor_liouville_eq_lem_906 (h : IsPrimeComputableExistsPred) : ∃ _ : Primcodable AlgebraicNumbers, LinearRecurrenceNatNs8.ComputableTypeclass :=
  TensorLiouvilleNs198.tensor_liouville_eq_lem_906 h

end LinearRecurrenceNs142
