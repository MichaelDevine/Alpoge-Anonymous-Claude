import Proofs.NumberField.NumberFieldValuationFinrank

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs465
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module Polynomial
open scoped Classical
variable {L K M : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field M] [NumberField M] {S S₁ : Set (aux_sym_360 L)}
  {T : Set (aux_sym_360 K)} {Y : Set (aux_sym_360 M)} {k i j e e' l : ℕ} {φ : aux_sym_4569 K →+ aux_sym_4569 L} {ψ : aux_sym_4569 M →+ aux_sym_4569 K}

variable (S k e T i φ) in
structure aux_sym_5412 : Prop where
  a : ∀ z ∈ V T i, ∃ z' ∈ V S k, φ (aux_sym_3308 z) = aux_sym_3308 z'
  b : ∀ d ∈ aux_sym_10349 T, aux_sym_6256 S k e (φ d)
  c : ∀ v : aux_sym_360 L, ∃ w : aux_sym_360 K, (∀ n : ℕ, (n : 𝓞 L) ∈ v.asIdeal → (n : 𝓞 K) ∈ w.asIdeal) ∧
    (w.asIdeal.absNorm.Prime → v.asIdeal.absNorm.Prime ∧ φ (.single w 1) = .single v 1)
theorem aux_sym_5412.comp (p : aux_sym_5412 S T k i e φ) (q : aux_sym_5412 T Y i j e' ψ) : aux_sym_5412 S Y k j (e' * e) (φ.comp ψ) :=
  ⟨fun z m => (q.a z m).elim fun y r => (p.a y r.1).imp fun _ s => ⟨s.1, (congrArg φ r.2).trans s.2⟩, fun d m => by
    obtain ⟨z, a, c, b, r⟩ := q.b d m
    obtain ⟨y, a', s⟩ := p.a z a
    obtain ⟨x, a'', c', b', t⟩ := p.b c b
    exact ⟨y + e' • x, add_mem a' (nsmul_mem a'' _), c', b', by
      rw [AddMonoidHom.comp_apply, r, map_add, map_nsmul, s, t, map_add, map_nsmul, smul_add, mul_smul, add_assoc]⟩,
  fun v => (p.c v).elim fun w r => (q.c w).imp fun _ s => ⟨fun n m => s.1 n (r.1 n m), fun m =>
    (r.2 (s.2 m).1).imp_right (congrArg φ (s.2 m).2).trans⟩⟩
theorem aux_lem_26674 (h : S ⊆ S₁) : aux_sym_5412 S S₁ k k 1 (.id _) := ⟨fun z m => ⟨z, aux_sym_10141 h le_rfl m, rfl⟩, fun d m =>
  ⟨0, zero_mem _, d, aux_sym_8342.2 fun v q => aux_sym_8342.1 m v (h q), by simp⟩, fun v => ⟨v, fun _ => id, fun m => ⟨m, rfl⟩⟩⟩

theorem exists_of_galois_lem [Algebra L K] [IsGalois L K] (f : S.Finite) (h : ∀ (w : aux_sym_360 K) (n : ℕ), aux_sym_9054 L w ∉ S →
    w.asIdeal.absNorm = (aux_sym_9054 L w).asIdeal.absNorm ^ n → aux_sym_6256 S k e (.single (aux_sym_9054 L w) n)) : ∃ i φ, aux_sym_5412 (K := K) S (aux_sym_9054 L ⁻¹' S) k i e φ := by
  obtain ⟨φ, e1⟩ : ∃ φ : aux_sym_4569 K →+ aux_sym_4569 L, ∀ w, φ (.single w 1) = aux_sym_2286 (w.asIdeal.relNorm (𝓞 L)) :=
    ⟨Finsupp.liftAddHom fun w => zmultiplesHom _ (aux_sym_2286 (w.asIdeal.relNorm (𝓞 L))), by simp⟩
  have e2 : ∀ w : aux_sym_360 K, ∃ n : ℕ, w.asIdeal.absNorm = (aux_sym_9054 L w).asIdeal.absNorm ^ n ∧ φ (.single w 1) = .single (aux_sym_9054 L w) n := fun w => by
    have := w.isMaximal
    have := (aux_sym_9054 L w).isMaximal
    have : w.asIdeal.LiesOver (aux_sym_9054 L w).asIdeal := ⟨rfl⟩
    have q := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (aux_sym_9054 L w).asIdeal
    exact ⟨_, by rw [← map_pow, ← q, Ideal.absNorm_relNorm], by rw [e1, q, aux_eq_lem_16155]⟩
  have aux_sym_7858 : ∀ I : Ideal (𝓞 K), I ≠ 0 → φ (aux_sym_2286 I) = aux_sym_2286 (I.relNorm (𝓞 L)) := fun I =>
    UniqueFactorizationMonoid.induction_on_prime I (absurd rfl) (fun x u _ => by
      have o : ∀ (F : Type) [Field F] [NumberField F], aux_sym_2286 (1 : Ideal (𝓞 F)) = 0 := fun F _ _ =>
        left_eq_add.1 ((congrArg aux_sym_2286 (mul_one 1)).symm.trans (eq_of_ideal_lem_68 one_ne_zero one_ne_zero))
      rw [isUnit_iff_eq_one.1 u, map_one, o, o, map_zero]) fun a p z q r _ => by
      rw [map_mul, eq_of_ideal_lem_68 q.ne_zero z, eq_of_ideal_lem_68 (mt Ideal.relNorm_eq_bot_iff.1 q.ne_zero) (mt Ideal.relNorm_eq_bot_iff.1 z), map_add, r z,
        ← e1 ⟨p, Ideal.isPrime_of_prime q, q.ne_zero⟩, ← Nat.cast_one, ← aux_eq_lem_16155, pow_one]
  have aux_sym_755 : ∀ a p, φ (aux_sym_3308 (aux_decl_434 a p)) = aux_sym_3308 (aux_sym_225 L (aux_decl_434 a p)) := fun a p => by
    rw [aux_eq_lem_12272, aux_sym_7858 _ (mt Ideal.span_singleton_eq_bot.1 p), Ideal.relNorm_singleton, ← aux_eq_lem_12272 (mt Algebra.intNorm_eq_zero.1 p)]
    exact congrArg aux_sym_3308 (aux_eq_lem_15539 (Algebra.algebraMap_intNorm (K := L) (L := K) a))
  obtain ⟨ρ, o⟩ := aux_sym_3006 f (fun _ => k) 0
  obtain ⟨i, q⟩ := aux_sym_242 (aux_lem_28566 (algebraMap L K) f) fun w => aux_sym_1735 (v := w) (aux_sym_436 (up K ρ))
  refine ⟨i, φ, fun z m => ⟨aux_sym_225 L z, fun v t => ?_, ?_⟩, fun d m => gen (H := AddSubgroup.comap φ
    { carrier := {d | aux_sym_6256 S k e d}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨x, a, c, b, r⟩ ⟨y, a', c', b', r'⟩ => ⟨x + y, add_mem a a', c + c', add_mem b b', by
        rw [r, r', map_add, smul_add, add_add_add_comm]⟩
      neg_mem' := fun ⟨x, a, c, b, r⟩ => ⟨-x, neg_mem a, -c, neg_mem b, by rw [r, map_neg, smul_neg, neg_add]⟩ })
    fun w t => (e2 w).elim fun n r => (congrArg (aux_sym_6256 S k e) r.2).mpr (h w n (mt (aux_sym_8342.1 m w) t) r.1), fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) v
    have : up K (aux_sym_225 L z) ∈ V (aux_sym_9054 L ⁻¹' S) i := by rw [aux_lem_19000]; exact sum_mem fun g _ => aux_mem_lem_294 g m
    rw [← aux_lem_198.1 (o _ t).1, ← div_lt_one₀ (zero_lt_iff.2 (aux_sym_1735 (aux_sym_436 ρ))), ← map_div₀, ← (aux_iff_lem_1929 _ w _).1, map_div₀, map_div₀,
      map_sub, map_one]
    exact (div_lt_one₀ (zero_lt_iff.2 (aux_sym_1735 (aux_sym_436 (up K ρ))))).2 ((this w t).trans_le (q w t))
  · obtain ⟨a, p, b, q, rfl⟩ := aux_sym_4111 z
    simp only [map_sub, aux_sym_755]
  · obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) v
    obtain ⟨n, r, s⟩ := e2 w
    refine ⟨w, fun n m => Set.mem_of_eq_of_mem (map_natCast (algebraMap (𝓞 L) (𝓞 K)) n).symm m, fun m => ?_⟩
    obtain rfl := (r ▸ m).eq_one_of_pow
    exact ⟨(r.trans (pow_one _)) ▸ m, s⟩

theorem aux_mem_lem_2685 (v : aux_sym_360 L) {x : aux_sym_1905 L} (m : x ∈ U {v}) : (v.asIdeal.absNorm - 1) • x ∈ V {v} 0 := by
  obtain ⟨g, -, a, b⟩ := aux_sym_1371 v
  obtain ⟨n, c⟩ := a x m
  exact aux_sym_9351 (by rw [smul_sub, mul_smul, sub_add_cancel]) 
    (add_mem (nsmul_mem c (v.asIdeal.absNorm - 1)) ((b ((v.asIdeal.absNorm - 1) * n)).2 (dvd_mul_right _ n)))
theorem aux_sym_3380 (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) (ι : L →+* K) (w : aux_sym_360 K) (h : aux_sym_2124 (aux_sym_81 ι w) l = 1) {a : aux_sym_1905 L}
    (m : a ∈ U {aux_sym_81 ι w}) (n : a ∉ V {aux_sym_81 ι w} 0 ⊔ aux_decl_14 l) {α : aux_sym_1905 K} (e : l • α = aux_sym_7426 ι a) {f : ℕ}
    (r : w.asIdeal.absNorm = (aux_sym_81 ι w).asIdeal.absNorm ^ f) : l ∣ f := by
  obtain ⟨t, q⟩ : l ∣ (aux_sym_81 ι w).asIdeal.absNorm - 1 := z.dvd_of_pow_eq_one _ (by_contra fun c =>
    (aux_mem_lem_2685 _ (x := mk ζ (z.ne_zero p.ne_zero)) (fun v _ => aux_sym_8267.2 (aux_eq_lem_5538 _ p.ne_zero ((congrArg _ z.1).trans (map_one _)))) _ rfl).not_ge
      (h.ge.trans ((aux_sym_6534 _ p.ne_zero (by rw [pow_right_comm, z.1, one_pow]) c).trans_eq (by rw [aux_eq_lem_4865]; rfl))))
  have q0 := mt Ideal.absNorm_eq_zero_iff.1 (aux_sym_81 ι w).ne_bot
  have aux_sym_1323 := mt Ideal.absNorm_eq_one_iff.1 (aux_sym_81 ι w).isPrime.ne_top
  obtain ⟨g, -, a1, a2⟩ := aux_sym_1371 (aux_sym_81 ι w)
  obtain ⟨s, c⟩ := a1 a m
  have y := aux_mem_lem_2685 w (x := α) (fun v i => i ▸ (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans
    (e ▸ (aux_iff_lem_843 ι w a).2 (m _ rfl)))).resolve_left p.ne_zero) w rfl
  rw [r, show (aux_sym_81 ι w).asIdeal.absNorm = l * t + 1 by omega, ← geom_sum_mul_add, Nat.add_sub_cancel, mul_comm l, ← mul_assoc,
    mul_smul, e, ← map_nsmul] at y
  generalize hs : ∑ i ∈ Finset.range f, (t * l + 1) ^ i = σ at y
  have y : (σ * t) • a ∈ V {aux_sym_81 ι w} 0 := fun v i => i ▸ (aux_iff_lem_1929 ι w _).1.1 (by rw [map_sub, map_one]; exact y)
  have d := (a2 (σ * t * s)).1 (aux_sym_9351 (by rw [smul_sub, mul_smul _ s, sub_sub_cancel]) (sub_mem y (nsmul_mem c (σ * t))))
  rw [q, mul_right_comm, Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (by rintro rfl; omega)), p.dvd_mul] at d
  have d := d.resolve_right fun ⟨b, i⟩ => n (aux_sym_5687.2 ⟨b • g, by rwa [← mul_smul, ← i]⟩)
  simpa [← hs, ← ZMod.natCast_eq_zero_iff] using d
theorem aux_sym_9828 (s : Finset L[X]) (h : ∀ f ∈ s, 0 < f.degree) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (_ : IsGalois L K), ∀ f ∈ s, ∃ x, (f.map (algebraMap L K)).eval x = 0 :=
  ⟨(∏ f ∈ s, f).SplittingField, _, .of_module_finite L _, _, ⟨⟩, fun f m => ((SplittingField.splits _).of_dvd (map_ne_zero
    (Finset.prod_ne_zero_iff.2 fun f m => ne_zero_of_degree_gt (h f m))) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m))).exists_eval_eq_zero
      (by rw [degree_map]; exact (h f m).ne')⟩

theorem aux_decl_178 (e : ℕ) : e ≠ 0 → ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (S : Set (aux_sym_360 L)) (k : ℕ), S.Finite →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (T : Set (aux_sym_360 K)) (i : ℕ) (φ : aux_sym_4569 K →+ aux_sym_4569 L), T.Finite ∧ aux_sym_5412 S T k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ L _ _ _ S k f => ⟨L, _, _, S, k, _, f, aux_lem_26674 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z L _ _ _ S k f
    obtain ⟨F, _, _, _, _, r⟩ := aux_sym_9828 {cyclotomic l L} (by simpa using degree_cyclotomic_pos l L p.pos)
    obtain ⟨ζ, r⟩ := r _ (Finset.mem_singleton_self _)
    rw [map_cyclotomic] at r
    have r := (isRoot_cyclotomic_iff_charZero p.pos).1 r
    have := isTotallyComplex_of_algebra L F
    obtain ⟨i, φ, m1⟩ := exists_of_galois_lem (K := F) (k := k) (e := 1) f fun w n q _ => ⟨0, zero_mem _, _,
      aux_sym_8342.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by rw [map_zero, zero_add, one_smul]⟩
    obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := aux_sym_9339 F
    choose π aux_sym_6691 using fun P => aux_sym_6691 (.single P 1)
    obtain ⟨S₁, s1, s2, aux_sym_7098, aux_sym_9858⟩ : ∃ S₁ : Set (aux_sym_360 F), S₁.Finite ∧ aux_sym_9054 L ⁻¹' S ⊆ S₁ ∧ B ⊆ S₁ ∧ ∀ v ∉ S₁, aux_sym_2124 v l = 1 :=
      ⟨_, ((aux_lem_28566 _ f).union aux_sym_8407).union (aux_sym_3308 (mk (l : F) (Nat.cast_ne_zero.2 p.ne_zero))).hasFiniteSupport, fun _ m => .inl (.inl m),
        fun _ m => .inl (.inr m), fun v m => (aux_sym_8267 (x := mk _ _)).1 (by_contra fun q => m (.inr q))⟩
    obtain ⟨A, a1, a2, a3⟩ := aux_sym_110 p r s1 aux_sym_9858 π (fun P v m => aux_sym_6691 P v fun q => m (aux_sym_7098 q)) i
    obtain ⟨K, _, _, _, _, t⟩ := aux_sym_9828 (a1.toFinset.image fun a => X ^ l - C (u a)) (Finset.forall_mem_image.2 fun a _ => by
      rw [degree_X_pow_sub_C p.pos]; exact Nat.cast_pos.2 p.pos)
    have := isTotallyComplex_of_algebra F K
    obtain ⟨j, ψ, aux_sym_1112⟩ := exists_of_galois_lem (K := K) (k := i) (e := l) s1 fun w n q y => by
      by_cases c : ∀ a ∈ A, a ∈ V {aux_sym_9054 F w} 0 ⊔ aux_decl_14 l
      · obtain ⟨x, c1, d, c2, aux_sym_10146⟩ := a3 _ q c
        exact ⟨n • x, nsmul_mem c1 n, n • d, nsmul_mem c2 n, by
          rw [map_nsmul, smul_comm, ← smul_add, ← aux_sym_10146, Finsupp.smul_single, nsmul_one]⟩
      obtain ⟨a, c⟩ := not_forall.1 c
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨α, aux_sym_10146⟩ := t _ (Finset.mem_image_of_mem _ (a1.mem_toFinset.2 c1))
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at aux_sym_10146
      obtain ⟨b, rfl⟩ := aux_sym_3380 p r _ w (aux_sym_9858 _ q) (fun _ g => g ▸ a2 c1 _ q) c2 (α := mk α fun g => aux_sym_436 (up K a)
        (aux_sym_10146.symm.trans (by rw [g, zero_pow p.ne_zero]))) (aux_eq_lem_15539 ((aux_eq_lem_4865 _ _).trans aux_sym_10146)) y
      exact ⟨0, zero_mem _, .single (aux_sym_9054 F w) b, aux_sym_8342.2 fun v t => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem t q), by simp⟩
    obtain ⟨M, _, _, Y, n, χ, aux_sym_2778, aux_sym_9946⟩ := ih (right_ne_zero_of_mul z) K _ j (aux_lem_28566 _ s1)
    exact ⟨M, _, _, Y, n, _, aux_sym_2778, by simpa only [mul_one, mul_comm e] using ((m1.comp (aux_lem_26674 s2)).comp aux_sym_1112).comp aux_sym_9946⟩

variable (K) in
theorem aux_sym_377 : ∃ f : ℤ[X], f.Monic ∧ ∀ p : ℕ, p.Prime → (f.map (Int.castRingHom (ZMod p))).Splits → ∀ w : aux_sym_360 K,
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
theorem aux_lem_24314 [IsTotallyComplex L] {m : ℕ} (z : 0 < m) : ∃ (N : ℕ) (f : ℤ[X]), 0 < N ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    (f.map (Int.castRingHom (ZMod p))).Splits → ∀ v : aux_sym_360 L, (p : 𝓞 L) ∈ v.asIdeal →
      ∃ a, Ideal.span {a} = v.asIdeal ∧ (m : 𝓞 L) ∣ a - 1 := by
  have m0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  have s := (aux_sym_3308 (mk _ m0)).hasFiniteSupport
  obtain ⟨k, d⟩ := aux_sym_242 s fun v => aux_sym_1735 (v := v) m0
  obtain ⟨h, h0, c⟩ := aux_sym_78 L
  obtain ⟨K, _, _, T, i, φ, t, o⟩ := aux_decl_178 _ (mul_ne_zero (aux_lem_100 s k) h0) L _ k s
  obtain ⟨f, f1, f2⟩ := aux_sym_377 K
  refine ⟨∏ w ∈ t.toFinset, w.asIdeal.absNorm, f, Finset.prod_pos fun w _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot), f1, fun p q n r v a => ?_⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := o.c v
  have e := f2 p q r w (aux_sym_3055 p a)
  obtain ⟨y, aux_sym_2778, g, g1, b⟩ := o.b (.single w 1) (aux_sym_8342.2 fun x j => Finsupp.single_eq_of_ne fun i =>
    n (e ▸ Finset.dvd_prod_of_mem _ (t.mem_toFinset.2 (i ▸ j))))
  obtain ⟨x, j⟩ := c g
  rw [(aux_sym_2416 (e ▸ q)).2, mul_smul, ← j, ← map_nsmul, ← map_add] at b
  have y2 := add_mem aux_sym_2778 (AddSubgroup.nsmul_relIndex_mem _ (show x ∈ U _ from fun v i => (DFunLike.congr_fun j v).trans
    ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (aux_sym_8342.1 g1 v i)))))
  generalize y + (_ : ℕ) • x = y at b y2
  have b : ∀ t, aux_sym_2124 t (u y) = if v = t then exp (-1) else 1 := fun t => by
    rw [aux_lem_611, ← aux_eq_lem_9086, ← b, Finsupp.single_apply]; split_ifs <;> rfl
  obtain ⟨α, i⟩ := mem_integers_of_valuation_le_one L (u y) fun t => (b t).trans_le (by split_ifs; exacts [aux_sym_8751 1, le_rfl])
  have aux_sym_4684 : ∀ β γ : 𝓞 L, aux_sym_3336 β ≠ 0 → (∀ t, aux_sym_2124 t (aux_sym_3336 γ) ≤ aux_sym_2124 t (aux_sym_3336 β)) → β ∣ γ := fun β γ n q =>
    (mem_integers_of_valuation_le_one L (aux_sym_3336 γ / aux_sym_3336 β) fun t => (map_div₀ _ _ _).trans_le
      ((div_le_one₀ (zero_lt_iff.2 (aux_sym_1735 n))).2 (q t))).imp fun δ r => RingOfIntegers.coe_injective (by
        rw [map_mul, r, mul_div_cancel₀ _ n])
  refine ⟨α, le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (pow_one v.asIdeal ▸ aux_sym_10539.1 (i ▸ ((b v).trans (if_pos rfl)).le)))
    fun γ g => Ideal.mem_span_singleton.2 (aux_sym_4684 _ _ (i ▸ aux_sym_436 y) fun t => ?_), aux_sym_4684 _ _ m0 fun t => ?_⟩
  · rw [i, b]
    split_ifs with q
    exacts [(aux_sym_10539 (k := 1)).2 (by rwa [pow_one, ← q]), aux_sym_6371 γ]
  · by_cases q : aux_sym_61 t (mk _ m0) = 0
    · exact (aux_sym_6371 _).trans (aux_sym_8267.1 q).ge
    · rw [map_sub, map_one, i]; exact (y2 t q).le.trans (d t q)

end aux_sym_6671.AuxNs465
