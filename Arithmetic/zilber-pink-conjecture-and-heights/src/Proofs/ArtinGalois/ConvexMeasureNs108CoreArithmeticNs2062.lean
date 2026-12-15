import Proofs.AbelianHeights.ConvexMeasureNs108MatrixLinearNs2764

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs108
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical
variable {L K M : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field M] [NumberField M] {S S₁ : Set (CoreArithmeticNs226 L)}
  {T : Set (CoreArithmeticNs226 K)} {Y : Set (CoreArithmeticNs226 M)} {k i j e e' l : ℕ} {φ : CoreArithmeticNs1746 K →+ CoreArithmeticNs1746 L} {ψ : CoreArithmeticNs1746 M →+ CoreArithmeticNs1746 K}

variable (S k e T i φ) in
structure CoreArithmeticNs2062 : Prop where
  a : ∀ z ∈ V T i, ∃ z' ∈ V S k, φ (val_iff_lem_160 z) = val_iff_lem_160 z'
  b : ∀ d ∈ MatrixLinearNs2764 T, TensorLiouvilleNs130 S k e (φ d)
  c : ∀ v : CoreArithmeticNs226 L, ∃ w : CoreArithmeticNs226 K, (∀ n : ℕ, (n : 𝓞 L) ∈ v.asIdeal → (n : 𝓞 K) ∈ w.asIdeal) ∧
    (w.asIdeal.absNorm.Prime → v.asIdeal.absNorm.Prime ∧ φ (.single w 1) = .single v 1)
theorem CoreArithmeticNs2062.comp (p : CoreArithmeticNs2062 S T k i e φ) (q : CoreArithmeticNs2062 T Y i j e' ψ) : CoreArithmeticNs2062 S Y k j (e' * e) (φ.comp ψ) :=
  ⟨fun z m => (q.a z m).elim fun y r => (p.a y r.1).imp fun _ s => ⟨s.1, (congrArg φ r.2).trans s.2⟩, fun d m => by
    obtain ⟨z, a, c, b, r⟩ := q.b d m
    obtain ⟨y, a', s⟩ := p.a z a
    obtain ⟨x, a'', c', b', t⟩ := p.b c b
    exact ⟨y + e' • x, add_mem a' (nsmul_mem a'' _), c', b', by
      rw [AddMonoidHom.comp_apply, r, map_add, map_nsmul, s, t, map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩,
  fun v => (p.c v).elim fun w r => (q.c w).imp fun _ s => ⟨fun n m => s.1 n (r.1 n m), fun m =>
    (r.2 (s.2 m).1).imp_right (congrArg φ (s.2 m).2).trans⟩⟩
theorem galois_ideal_norm_ideal_exists_lem_2 (h : S ⊆ S₁) : CoreArithmeticNs2062 S S₁ k k 1 (.id _) := ⟨fun z m => ⟨z, LinearRecurrenceNs162 h le_rfl m, rfl⟩, fun d m =>
  ⟨0, zero_mem _, d, combinatorics_graph_iff_lem_384.2 fun v q => combinatorics_graph_iff_lem_384.1 m v (h q), by simp⟩, fun v => ⟨v, fun _ => id, fun m => ⟨m, rfl⟩⟩⟩

theorem artin_galois_exists_of_galois_ideal_norm_lem [Algebra L K] [IsGalois L K] (f : S.Finite) (h : ∀ (w : CoreArithmeticNs226 K) (n : ℕ), deriv_norm_integral_le_lem_2 L w ∉ S →
    w.asIdeal.absNorm = (deriv_norm_integral_le_lem_2 L w).asIdeal.absNorm ^ n → TensorLiouvilleNs130 S k e (.single (deriv_norm_integral_le_lem_2 L w) n)) : ∃ i φ, CoreArithmeticNs2062 (K := K) S (deriv_norm_integral_le_lem_2 L ⁻¹' S) k i e φ := by
  obtain ⟨φ, e1⟩ : ∃ φ : CoreArithmeticNs1746 K →+ CoreArithmeticNs1746 L, ∀ w, φ (.single w 1) = mvpolyPolyDerivDef_18 (w.asIdeal.relNorm (𝓞 L)) :=
    ⟨Finsupp.liftAddHom fun w => zmultiplesHom _ (mvpolyPolyDerivDef_18 (w.asIdeal.relNorm (𝓞 L))), by simp⟩
  have e2 : ∀ w : CoreArithmeticNs226 K, ∃ n : ℕ, w.asIdeal.absNorm = (deriv_norm_integral_le_lem_2 L w).asIdeal.absNorm ^ n ∧ φ (.single w 1) = .single (deriv_norm_integral_le_lem_2 L w) n := fun w => by
    have := w.isMaximal
    have := (deriv_norm_integral_le_lem_2 L w).isMaximal
    have : w.asIdeal.LiesOver (deriv_norm_integral_le_lem_2 L w).asIdeal := ⟨rfl⟩
    have q := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (deriv_norm_integral_le_lem_2 L w).asIdeal
    exact ⟨_, by rw [← map_pow, ← q, Ideal.absNorm_relNorm], by rw [e1, q, ideal_ne_zero_lem_32]⟩
  have matrix_linear_eq_lem_9940 : ∀ I : Ideal (𝓞 K), I ≠ 0 → φ (mvpolyPolyDerivDef_18 I) = mvpolyPolyDerivDef_18 (I.relNorm (𝓞 L)) := fun I =>
    UniqueFactorizationMonoid.induction_on_prime I (absurd rfl) (fun x u _ => by
      have o : ∀ (F : Type) [Field F] [NumberField F], mvpolyPolyDerivDef_18 (1 : Ideal (𝓞 F)) = 0 := fun F _ _ =>
        left_eq_add.1 ((congrArg mvpolyPolyDerivDef_18 (mul_one 1)).symm.trans (ideal_eq_lem_312 one_ne_zero one_ne_zero))
      rw [isUnit_iff_eq_one.1 u, map_one, o, o, map_zero]) fun a p z q r _ => by
      rw [map_mul, ideal_eq_lem_312 q.ne_zero z, ideal_eq_lem_312 (mt Ideal.relNorm_eq_bot_iff.1 q.ne_zero) (mt Ideal.relNorm_eq_bot_iff.1 z), map_add, r z,
        ← e1 ⟨p, Ideal.isPrime_of_prime q, q.ne_zero⟩, ← Nat.cast_one, ← ideal_ne_zero_lem_32, pow_one]
  have matrix_linear_eq_lem_662 : ∀ a p, φ (val_iff_lem_160 (polynomial_rings_eq_lem_96 a p)) = val_iff_lem_160 (val_iff_lem_8 L (polynomial_rings_eq_lem_96 a p)) := fun a p => by
    rw [witt_subspace_ne_zero_lem_228, matrix_linear_eq_lem_9940 _ (mt Ideal.span_singleton_eq_bot.1 p), Ideal.relNorm_singleton, ← witt_subspace_ne_zero_lem_228 (mt Algebra.intNorm_eq_zero.1 p)]
    exact congrArg val_iff_lem_160 (witt_subspace_eq_lem_3356 (Algebra.algebraMap_intNorm (K := L) (L := K) a))
  obtain ⟨ρ, o⟩ := val_exists_lem_54 f (fun _ => k) 0
  obtain ⟨i, q⟩ := matrix_linear_eq_of_finrank_lem (core_arithmetic_eq_lem_22116 (algebraMap L K) f) fun w => witt_subspace_ne_zero_lem_48 (v := w) (core_arithmetic_ne_zero_lem_16 (up K ρ))
  refine ⟨i, φ, fun z m => ⟨val_iff_lem_8 L z, fun v t => ?_, ?_⟩, fun d m => gen (H := AddSubgroup.comap φ
    { carrier := {d | TensorLiouvilleNs130 S k e d}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨x, a, c, b, r⟩ ⟨y, a', c', b', r'⟩ => ⟨x + y, add_mem a a', c + c', add_mem b b', by
        rw [r, r', map_add, smul_add, add_add_add_comm]⟩
      neg_mem' := fun ⟨x, a, c, b, r⟩ => ⟨-x, neg_mem a, -c, neg_mem b, by rw [r, map_neg, smul_neg, neg_add]⟩ })
    fun w t => (e2 w).elim fun n r => (congrArg (TensorLiouvilleNs130 S k e) r.2).mpr (h w n (mt (combinatorics_graph_iff_lem_384.1 m w) t) r.1), fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) v
    have : up K (val_iff_lem_8 L z) ∈ V (deriv_norm_integral_le_lem_2 L ⁻¹' S) i := by rw [sum_eq_lem_1508]; exact sum_mem fun g _ => artin_galois_mem_lem_150 g m
    rw [← card_eq_lem_2.1 (o _ t).1, ← div_lt_one₀ (zero_lt_iff.2 (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 ρ))), ← map_div₀, ← (artin_galois_iff_lem_810 _ w _).1, map_div₀, map_div₀,
      map_sub, map_one]
    exact (div_lt_one₀ (zero_lt_iff.2 (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 (up K ρ))))).2 ((this w t).trans_le (q w t))
  · obtain ⟨a, p, b, q, rfl⟩ := mvpoly_poly_exists_lem_126 z
    simp only [map_sub, matrix_linear_eq_lem_662]
  · obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) v
    obtain ⟨n, r, s⟩ := e2 w
    refine ⟨w, fun n m => Set.mem_of_eq_of_mem (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n).symm m, fun m => ?_⟩
    obtain rfl := (r ▸ m).eq_one_of_pow
    exact ⟨(r.trans (pow_one _)) ▸ m, s⟩

theorem ideal_norm_ideal_mem_lem (v : CoreArithmeticNs226 L) {x : MatrixLinearNs556 L} (m : x ∈ U {v}) : (v.asIdeal.absNorm - 1) • x ∈ V {v} 0 := by
  obtain ⟨g, -, a, b⟩ := ideal_norm_ideal_iff_lem v
  obtain ⟨n, c⟩ := a x m
  exact matrix_linear_mem_lem_2396 (by rw [smul_sub, mul_smul, sub_add_cancel]) 
    (add_mem (nsmul_mem c (v.asIdeal.absNorm - 1)) ((b ((v.asIdeal.absNorm - 1) * n)).2 (dvd_mul_right _ n)))
theorem artin_galois_dvd_of_ideal_norm_ideal_lem (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) (ι : L →+* K) (w : CoreArithmeticNs226 K) (h : polynomial_rings_eq_lem_1228 (tensor_liouville_le_lem_2 ι w) l = 1) {a : MatrixLinearNs556 L}
    (m : a ∈ U {tensor_liouville_le_lem_2 ι w}) (n : a ∉ V {tensor_liouville_le_lem_2 ι w} 0 ⊔ IsSumExistsPred l) {α : MatrixLinearNs556 K} (e : l • α = artinGaloisDef_1108 ι a) {f : ℕ}
    (r : w.asIdeal.absNorm = (tensor_liouville_le_lem_2 ι w).asIdeal.absNorm ^ f) : l ∣ f := by
  obtain ⟨t, q⟩ : l ∣ (tensor_liouville_le_lem_2 ι w).asIdeal.absNorm - 1 := z.dvd_of_pow_eq_one _ (by_contra fun c =>
    (ideal_norm_ideal_mem_lem _ (x := mk ζ (z.ne_zero p.ne_zero)) (fun v _ => MatrixLinearStruct286.2 (artin_galois_lt_lem_298 _ p.ne_zero ((congrArg _ z.1).trans (map_one _)))) _ rfl).not_ge
      (h.ge.trans ((coeffDef_70 _ p.ne_zero (by rw [pow_right_comm, z.1, one_pow]) c).trans_eq (by rw [witt_subspace_eq_lem_1010]; rfl))))
  have q0 := mt Ideal.absNorm_eq_zero_iff.1 (tensor_liouville_le_lem_2 ι w).ne_bot
  have witt_subspace_eq_lem_336 := mt Ideal.absNorm_eq_one_iff.1 (tensor_liouville_le_lem_2 ι w).isPrime.ne_top
  obtain ⟨g, -, a1, a2⟩ := ideal_norm_ideal_iff_lem (tensor_liouville_le_lem_2 ι w)
  obtain ⟨s, c⟩ := a1 a m
  have y := ideal_norm_ideal_mem_lem w (x := α) (fun v i => i ▸ (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans
    (e ▸ (artin_galois_iff_lem_330 ι w a).2 (m _ rfl)))).resolve_left p.ne_zero) w rfl
  rw [r, show (tensor_liouville_le_lem_2 ι w).asIdeal.absNorm = l * t + 1 by omega, ← geom_sum_mul_add, Nat.add_sub_cancel, mul_comm l, ← mul_assoc,
    mul_smul, e, ← map_nsmul] at y
  generalize hs : ∑ i ∈ Finset.range f, (t * l + 1) ^ i = σ at y
  have y : (σ * t) • a ∈ V {tensor_liouville_le_lem_2 ι w} 0 := fun v i => i ▸ (artin_galois_iff_lem_810 ι w _).1.1 (by rw [map_sub, map_one]; exact y)
  have d := (a2 (σ * t * s)).1 (matrix_linear_mem_lem_2396 (by rw [smul_sub, mul_smul _ s, sub_sub_cancel]) (sub_mem y (nsmul_mem c (σ * t))))
  rw [q, mul_right_comm, Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by rintro rfl; omega)), p.dvd_mul] at d
  have d := d.resolve_right fun ⟨b, i⟩ => n (coreArithmeticDef_1512.2 ⟨b • g, by rwa [← mul_smul, ← i]⟩)
  simpa [← hs, ← ZMod.natCast_eq_zero_iff] using d
theorem prod_mem_of_submodule_lem_12 (s : Finset L[X]) (h : ∀ f ∈ s, 0 < f.degree) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (_ : IsGalois L K), ∀ f ∈ s, ∃ x, (f.map (algebraMap L K)).eval x = 0 :=
  ⟨(∏ f ∈ s, f).SplittingField, _, .of_module_finite L _, _, ⟨⟩, fun f m => ((SplittingField.splits _).of_dvd (map_ne_zero
    (Finset.prod_ne_zero_iff.2 fun f m => ne_zero_of_degree_gt (h f m))) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m))).exists_eval_eq_zero
      (by rw [degree_map]; exact (h f m).ne')⟩

theorem matrix_linear_eq_zero_of_det_lem (e : ℕ) : e ≠ 0 → ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (S : Set (CoreArithmeticNs226 L)) (k : ℕ), S.Finite →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (T : Set (CoreArithmeticNs226 K)) (i : ℕ) (φ : CoreArithmeticNs1746 K →+ CoreArithmeticNs1746 L), T.Finite ∧ CoreArithmeticNs2062 S T k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ L _ _ _ S k f => ⟨L, _, _, S, k, _, f, galois_ideal_norm_ideal_exists_lem_2 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z L _ _ _ S k f
    obtain ⟨F, _, _, _, _, r⟩ := prod_mem_of_submodule_lem_12 {cyclotomic l L} (by simpa using degree_cyclotomic_pos l L p.pos)
    obtain ⟨ζ, r⟩ := r _ (Finset.mem_singleton_self _)
    rw [map_cyclotomic] at r
    have r := (isRoot_cyclotomic_iff_charZero p.pos).1 r
    have := isTotallyComplex_of_algebra L F
    obtain ⟨i, φ, m1⟩ := artin_galois_exists_of_galois_ideal_norm_lem (K := F) (k := k) (e := 1) f fun w n q _ => ⟨0, zero_mem _, _,
      combinatorics_graph_iff_lem_384.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrixLinearDef_1376 F
    choose π polynomial_rings_eq_lem_4406 using fun P => polynomial_rings_eq_lem_4406 (.single P 1)
    obtain ⟨S₁, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ : ∃ S₁ : Set (CoreArithmeticNs226 F), S₁.Finite ∧ deriv_norm_integral_le_lem_2 L ⁻¹' S ⊆ S₁ ∧ B ⊆ S₁ ∧ ∀ v ∉ S₁, polynomial_rings_eq_lem_1228 v l = 1 :=
      ⟨_, ((core_arithmetic_eq_lem_22116 _ f).union mvpoly_poly_eq_lem_1986).union (val_iff_lem_160 (mk (l : F) (Nat.cast_ne_zero.2 p.ne_zero))).hasFiniteSupport, fun _ m => .inl (.inl m),
        fun _ m => .inl (.inr m), fun v m => (MatrixLinearStruct286 (x := mk _ _)).1 (by_contra fun q => m (.inr q))⟩
    obtain ⟨A, a1, a2, a3⟩ := sum_eq_lem_20 p r s1 witt_subspace_eq_lem_3180 π (fun P v m => polynomial_rings_eq_lem_4406 P v fun q => m (witt_subspace_eq_lem_2272 q)) i
    obtain ⟨K, _, _, _, _, t⟩ := prod_mem_of_submodule_lem_12 (a1.toFinset.image fun a => X ^ l - C (u a)) (Finset.forall_mem_image.2 fun a _ => by
      rw [degree_X_pow_sub_C p.pos]; exact Nat.cast_pos.2 p.pos)
    have := isTotallyComplex_of_algebra F K
    obtain ⟨j, ψ, log_sum_prod_exists_lem⟩ := artin_galois_exists_of_galois_ideal_norm_lem (K := K) (k := i) (e := l) s1 fun w n q y => by
      by_cases c : ∀ a ∈ A, a ∈ V {deriv_norm_integral_le_lem_2 F w} 0 ⊔ IsSumExistsPred l
      · obtain ⟨x, c1, d, c2, matrix_linear_eq_lem_12938⟩ := a3 _ q c
        exact ⟨n • x, nsmul_mem c1 n, n • d, nsmul_mem c2 n, by
          rw [map_nsmul, smul_comm, ← smul_add, ← matrix_linear_eq_lem_12938, Finsupp.smul_single, nsmul_one]⟩
      obtain ⟨a, c⟩ := not_forall.1 c
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨α, matrix_linear_eq_lem_12938⟩ := t _ (Finset.mem_image_of_mem _ (a1.mem_toFinset.2 c1))
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at matrix_linear_eq_lem_12938
      obtain ⟨b, rfl⟩ := artin_galois_dvd_of_ideal_norm_ideal_lem p r _ w (witt_subspace_eq_lem_3180 _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk α fun g => core_arithmetic_ne_zero_lem_16 (up K a)
        (matrix_linear_eq_lem_12938.symm.trans (by rw [g, zero_pow p.ne_zero]))) (witt_subspace_eq_lem_3356 ((witt_subspace_eq_lem_1010 _ _).trans matrix_linear_eq_lem_12938)) y
      exact ⟨0, zero_mem _, .single (deriv_norm_integral_le_lem_2 F w) b, combinatorics_graph_iff_lem_384.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩
    obtain ⟨M, _, _, Y, n, χ, core_arithmetic_le_lem_1694, abelian_heights_eq_lem_2914⟩ := ih (right_ne_zero_of_mul z) K _ j (core_arithmetic_eq_lem_22116 _ s1)
    exact ⟨M, _, _, Y, n, _, core_arithmetic_le_lem_1694, by simpa only [mul_one, mul_comm e] using ((m1.comp (galois_ideal_norm_ideal_exists_lem_2 s2)).comp log_sum_prod_exists_lem).comp abelian_heights_eq_lem_2914⟩

variable (K) in
theorem deg_ne_lem : ∃ f : ℤ[X], f.Monic ∧ ∀ p : ℕ, p.Prime → (f.map (Int.castRingHom (ZMod p))).Splits → ∀ w : CoreArithmeticNs226 K,
    (p : 𝓞 K) ∈ w.asIdeal → w.asIdeal.absNorm = p := by
  let b := RingOfIntegers.basis K
  have m := monic_prod_of_monic Finset.univ _ fun i _ => minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) (b i))
  refine ⟨_, m, fun p q s w h => ?_⟩
  have := Fact.mk q
  have := w.isPrime
  have := (CharP.charP_iff_prime_eq_zero q).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  let ι := ZMod.castHom dvd_rfl (𝓞 K ⧸ w.asIdeal) (n := p)
  refine (Nat.card_eq_of_bijective ι ⟨ι.injective, fun y => ?_⟩).symm.trans (Nat.card_zmod p)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← b.sum_repr y, map_sum]
  refine sum_mem (S := ι.range) fun i _ => ?_
  rw [map_zsmul]
  refine zsmul_mem (s.mem_range_of_isRoot (m.map _).ne_zero ?_) _
  rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (ι.comp _) ((Ideal.Quotient.mk _).comp (algebraMap ℤ _)), ← hom_eval₂,
    ← aeval_def, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _), map_zero]

variable (L) in
theorem ideal_exists_of_prime_zmod_lem [IsTotallyComplex L] {m : ℕ} (z : 0 < m) : ∃ (N : ℕ) (f : ℤ[X]), 0 < N ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    (f.map (Int.castRingHom (ZMod p))).Splits → ∀ v : CoreArithmeticNs226 L, (p : 𝓞 L) ∈ v.asIdeal →
      ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  have s := (val_iff_lem_160 (mk _ m0)).hasFiniteSupport
  obtain ⟨k, d⟩ := matrix_linear_eq_of_finrank_lem s fun v => witt_subspace_ne_zero_lem_48 (v := v) m0
  obtain ⟨h, h0, c⟩ := complex_analytic_eq_lem_4 L
  obtain ⟨K, _, _, T, i, φ, t, o⟩ := matrix_linear_eq_zero_of_det_lem _ (mul_ne_zero (det_eq_lem s k) h0) L _ k s
  obtain ⟨f, f1, f2⟩ := deg_ne_lem K
  refine ⟨∏ w ∈ t.toFinset, w.asIdeal.absNorm, f, Finset.prod_pos fun w _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot), f1, fun p q n r v a => ?_⟩
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := o.c v
  have e := f2 p q r w (abelianHeightsDef_260 p a)
  obtain ⟨y, core_arithmetic_le_lem_1694, g, g1, b⟩ := o.b (.single w 1) (combinatorics_graph_iff_lem_384.2 fun x j => Finsupp.single_eq_of_ne fun i =>
    n (e ▸ Finset.dvd_prod_of_mem _ (t.mem_toFinset.2 (i ▸ j))))
  obtain ⟨x, j⟩ := c g
  rw [(complexAnalyticDef_38 (e ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have y2 := add_mem core_arithmetic_le_lem_1694 (AddSubgroup.nsmul_relIndex_mem _ (show x ∈ U _ from fun v i => (DFunLike.congr_fun j v).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (combinatorics_graph_iff_lem_384.1 g1 v i)))))
  generalize y + (_ : ℕ) • x = y at b y2
  have b : ∀ t, polynomial_rings_eq_lem_1228 t (u y) = if v = t then exp (-1) else 1 := fun t => by
    rw [matrix_linear_eq_lem_226, ← witt_subspace_ne_zero_lem_166, ← b, Finsupp.single_apply]; split_ifs <;> rfl
  obtain ⟨α, i⟩ := mem_integers_of_valuation_le_one L (u y) fun t => (b t).trans_le (by split_ifs; exacts [tot_deg_le_lem_164 1, le_rfl])
  have mvpoly_poly_det_exists_lem_2 : ∀ β γ : 𝓞 L, ideal_zmod_eventually_lem β ≠ 0 → (∀ t, polynomial_rings_eq_lem_1228 t (ideal_zmod_eventually_lem γ) ≤ polynomial_rings_eq_lem_1228 t (ideal_zmod_eventually_lem β)) → β ∣ γ := fun β γ n q =>
    (mem_integers_of_valuation_le_one L (ideal_zmod_eventually_lem γ / ideal_zmod_eventually_lem β) fun t => (map_div₀ _ _ _).trans_le
      ((div_le_one₀ (zero_lt_iff.2 (witt_subspace_ne_zero_lem_48 n))).2 (q t))).imp fun δ r => RingOfIntegers.coe_injective (by
        rw [map_mul, r, mul_div_cancel₀ _ n])
  refine ⟨α, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (pow_one v.asIdeal ▸ polynomial_rings_eq_lem_7108.1 (i ▸ ((b v).trans (if_pos rfl)).le)))
    fun γ g => Ideal.mem_span_singleton.2 (mvpoly_poly_det_exists_lem_2 _ _ (i ▸ core_arithmetic_ne_zero_lem_16 y) fun t => ?_), mvpoly_poly_det_exists_lem_2 _ _ m0 fun t => ?_⟩
  · rw [i, b]
    split_ifs with q
    exacts [(polynomial_rings_eq_lem_7108 (k := 1)).2 (by rwa [pow_one, ← q]), IsIdealIffPred14 γ]
  · by_cases q : nat_deg_exists_lem t (mk _ m0) = 0
    · exact (IsIdealIffPred14 _).trans (MatrixLinearStruct286.1 q).ge
    · rw [map_sub, map_one, i]; exact (y2 t q).le.trans (d t q)

end PureShimura.ConvexMeasureNs108
