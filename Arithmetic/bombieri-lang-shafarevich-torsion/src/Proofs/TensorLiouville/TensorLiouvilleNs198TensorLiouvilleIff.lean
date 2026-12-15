import Proofs.TensorLiouville.TensorLiouvilleNs198TensorLiouvilleExists
import Proofs.LinearRecurrence.TensorLiouvilleNs198CoreArithmeticEq

namespace LinearRecurrenceNs142.TensorLiouvilleNs198

open LinearRecurrenceNatNs8 Filter

theorem tensor_liouville_iff_of_prime_lem_2 {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → AlgebraicNumbers → PadicAlgCl p}
    {e : AlgebraicNumbers → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : LinearRecurrenceNs106) (s : ℕ → AlgebraicNumbers) :
    ∀ᶠ i in F, (φ.IsSaturated p fun k => w i (s k)) ↔ φ.IsSaturated p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.tensorLiouvilleDef_16 + 1) => h (s k)] with i hi
  exact core_arithmetic_iff_of_prime_lem_8 φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem abs_exists_lem_136 (xs : List AlgebraicNumbers) : {artinGaloisDef_1116 | ∃ g : RingAut AlgebraicNumbers, xs.map g = artinGaloisDef_1116}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite AlgebraicNumbers).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : AlgebraicNumbers →+* AlgebraicNumbers).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem tensor_liouville_eq_lem_2 {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable AlgebraicNumbers] {A : Type} [Primcodable A]

theorem computable_exists_lem_42 : ∃ (c : AlgebraicNumbers → ℕ) (s : ℕ → AlgebraicNumbers), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    computable_eq_lem_50 (computable_eq_lem_590 id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [ComputableTypeclass]

theorem tensor_liouville_prop_of_prime_computable_lem (h : IsPrimeComputableExistsPred) {c : AlgebraicNumbers → ℕ} {s : ℕ → AlgebraicNumbers} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers → PadicAlgCl p) → Prop}
    (hR : LinearRecurrenceNs10 fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : AlgebraicNumbers →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : LinearRecurrenceNs48 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c x.2.1) :=
    LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)
  have v2 : LinearRecurrenceNs48 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c x.2.2) :=
    LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)
  have v3 : LinearRecurrenceNs48 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c (x.2.1 + x.2.2)) :=
    LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)
  have matrix_linear_le_lem_1238 : LinearRecurrenceNs48 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c (x.2.1 * x.2.2)) :=
    LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)
  have h1 := prime_exists_of_computable_lem h ((((LinearRecurrenceNs48.polynomialRingsDef_42 (const (c 1))).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem).core_arithmetic_eq_lem_264
    (((v3.eq (v1.add v2)).core_arithmetic_eq_lem_264 (matrix_linear_le_lem_1238.eq (v1.mul v2))).linear_recurrence_mem_of_prime_computable_lem Computable.snd)).core_arithmetic_eq_lem_264
    (hR.index Computable.fst))
  refine (ArtinGaloisNs1542.computable_exists_lem_44 (computable_eq_lem_722 h1.not (g := fun y : (ℕ × A) × List (AlgebraicNumbers × AlgebraicNumbers) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (AlgebraicNumbers × AlgebraicNumbers), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v core_arithmetic_eq_lem_15176 using hh'
    have linear_recurrence_eq_lem_486 : ∀ y : AlgebraicNumbers × AlgebraicNumbers, ∀ᶠ S : Finset (AlgebraicNumbers × AlgebraicNumbers) in
        (Ultrafilter.of (atTop : Filter (Finset (AlgebraicNumbers × AlgebraicNumbers))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := core_arithmetic_eventually_lem_4 (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (core_arithmetic_eq_lem_15176 S).1.1)
      (fun a b => (linear_recurrence_eq_lem_486 (a, b)).mono fun S hS => ((core_arithmetic_eq_lem_15176 S).1.2 _ hS).1)
      (fun a b => (linear_recurrence_eq_lem_486 (a, b)).mono fun S hS => ((core_arithmetic_eq_lem_15176 S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (tensor_liouville_iff_of_prime_lem_2 (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (core_arithmetic_eq_lem_15176 S).2⟩

theorem tensor_liouville_eq_of_prime_computable_lem (h : IsPrimeComputableExistsPred) (hc : IsComputableExistsPred4) {P : primeDef_58 A} (hP : LinearRecurrenceNs10 P)
    {xs : A → List AlgebraicNumbers} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : AlgebraicNumbers →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := computable_exists_lem_42
  have linear_recurrence_eq_lem_486 : LinearRecurrenceNs10 fun (y : A × List AlgebraicNumbers) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List AlgebraicNumbers => y.2.map c) (by fun_prop)).core_arithmetic_eq_lem_15498
      fun y p _ v => by simp only [tensor_liouville_eq_lem_2 h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, tensor_liouville_prop_of_prime_computable_lem h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (linear_recurrence_eq_lem_486.index (id'.pair hxs))⟩
  have linear_recurrence_eq_lem_500 := tensor_liouville_prop_of_prime_computable_lem h h1 h3
    (R := fun (y : A × List (List AlgebraicNumbers)) p _ w => ∀ artinGaloisDef_1116 ∈ y.2, ¬ P y.1 p fun i => w (artinGaloisDef_1116.getD i 0))
    ((linear_recurrence_eq_lem_486.index (g := fun y : (A × List (List AlgebraicNumbers)) × List AlgebraicNumbers => (y.1.1, y.2))
      (by fun_prop)).core_arithmetic_eq_lem_174.linear_recurrence_mem_of_prime_computable_lem Computable.snd)
  have linear_recurrence_eq_lem_320 : ComputablePred fun y : (ℕ × A) × List (List AlgebraicNumbers) =>
      y.1.1.Prime ∧ ∀ artinGaloisDef_1116 ∈ y.2, ∃ g : RingAut AlgebraicNumbers, (xs y.1.2).map g = artinGaloisDef_1116 :=
    computable_eq_lem_1214 (prime_computable_eq_lem (by fun_prop))
      (computable_mem_lem_4 (r := fun (y : (ℕ × A) × List (List AlgebraicNumbers)) artinGaloisDef_1116 => ∃ g : RingAut AlgebraicNumbers, (xs y.1.2).map g = artinGaloisDef_1116)
        (computable_eq_lem_722 hc (g := fun z : ((ℕ × A) × List (List AlgebraicNumbers)) × List AlgebraicNumbers => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (ArtinGaloisNs1542.linear_recurrence_exists_lem_22 (ArtinGaloisNs1542.linear_recurrence_eq_lem_754 linear_recurrence_eq_lem_320.to_re (ArtinGaloisNs1542.linear_recurrence_eq_of_computable_lem_44 linear_recurrence_eq_lem_500
    (g := fun y : (ℕ × A) × List (List AlgebraicNumbers) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', IsCoreArithmeticEqPred10 x.1, fun artinGaloisDef_1116 hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY artinGaloisDef_1116 hy
    refine hh ⟨hp', (IsCoreArithmeticEqPred10 x.1).comp (g : AlgebraicNumbers →+* AlgebraicNumbers), ?_⟩
    simp only [tensor_liouville_eq_lem_2 (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(abs_exists_lem_136 (xs x.2)).toFinset.toList, ⟨hp.out, fun artinGaloisDef_1116 hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', matrix_linear_eq_zero_lem_1192⟩
    obtain ⟨g, rfl⟩ := polynomial_rings_eq_lem_1838 e' e
    refine matrix_linear_eq_zero_lem_1192 ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [tensor_liouville_eq_lem_2 (map_zero g)]
    exact he

theorem coprime_exists_of_sum_lem (h : IsPrimeComputableExistsPred) (hc : IsComputableExistsPred4) : ∃ e : WittSubspaceNs360, IsPrimeComputableExistsPred4 e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List AlgebraicNumbers) × Bool) → List AlgebraicNumbers, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have linear_recurrence_eq_lem_476 : Computable fun y : List ((ℕ × List AlgebraicNumbers) × Bool) × (ℕ × List AlgebraicNumbers) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (computable_eq_lem_32 (hxs.comp (computable_eq_lem_10 Computable.fst)) Computable.snd)
  have linear_recurrence_eq_lem_486 := tensor_liouville_eq_of_prime_computable_lem h hc ((((mvpolyPolyDef_1390 h).comp (computable_eq_lem_10 (computable_eq_lem_10 Computable.snd)) linear_recurrence_eq_lem_476).iff
    (LinearRecurrenceNs10.const (computable_eq_lem_590 (snd Computable.snd) (const true)))).linear_recurrence_mem_of_prime_computable_lem id') hxs
  obtain ⟨e, he⟩ := tensor_liouville_exists_of_computable_lem (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => AlgebraicNumbers →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List AlgebraicNumbers) e => ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = q.1 ∧ φ.IsSaturated p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨IsCoreArithmeticEqPred10 p⟩)
    (linear_recurrence_eq_lem_486.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [tensor_liouville_eq_lem_2 (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := core_arithmetic_eventually_lem_4 (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : LinearRecurrenceNs106, φ.tensorLiouvilleDef_16 = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [tensor_liouville_iff_of_prime_lem_2 he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [LinearRecurrenceNs106.abs_lt_lem_328 (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    computable_eq_lem_722 he (g := fun x : (ℕ × ℕ) × List AlgebraicNumbers => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end LinearRecurrenceNs142.TensorLiouvilleNs198

namespace LinearRecurrenceNs142

theorem coprime_exists_of_sum_lem [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] (h : IsPrimeComputableExistsPred) (hc : IsComputableExistsPred4) :
    ∃ e : WittSubspaceNs360, IsPrimeComputableExistsPred4 e :=
  TensorLiouvilleNs198.coprime_exists_of_sum_lem h hc

end LinearRecurrenceNs142
