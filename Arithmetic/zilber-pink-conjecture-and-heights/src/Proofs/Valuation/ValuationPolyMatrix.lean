import Proofs.Valuation.ValuationPolyMatrixEq2
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_1455
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}

theorem aux_lem_397 (u0 : aux_sym_7338) (aux_sym_5325 : auxDef_9884) (aux_sym_8261 : aux_sym_2654) (sub : auxDef_6731) (aux_sym_10676 : auxDef_3783) (aux_sym_9438 : ringHomComplexCoeffDef_4) (aux_sym_7048 : finsetSumDef_22) (new : ringHomDef_24) : detComplexCoeffDef := by
  intro T m V p G s g Φ x I τ A π S₀ aux_sym_1028 mp x1 dt o le aux_sym_6690 pi hS
  obtain ⟨⟨c, aux_sym_5026⟩, ⟨pb, fx⟩, fr⟩ := aux_sym_1028
  obtain ⟨γ, g1, g2⟩ := aux_sym_9676 aux_sym_5325 T
  obtain ⟨k, hk, n⟩ := aux_ne_zero_lem_220 c
  obtain ⟨lt, h_step_47251, h_step_31248⟩ := aux_lem_32747 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have aux_sym_5581 := (aux_sym_9438 T m V p G x I τ c).1 aux_sym_5026
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ aux_sym_4014 := ⟨V.toSubring ⊓ aux_sym_4014.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_6682 (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) aux_mem_lem_1767)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[aux_sym_4014] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, aux_sym_2187, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, aux_sym_2187]; rfl
  have aux_sym_6077 : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have h_step_15089 : ∀ {f}, aux_sym_4592 V (τ f) → τ' f ∈ aux_sym_2308 S _ := fun {f} h => hτ f ▸ aux_sym_1247 _ (coeff_iff_lem_4.2 fun a => (hs _).2 ⟨h a, aux_sym_5581 f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      aux_decl_266 u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, aux_sym_7160, aux_sym_6077]) (fun a => by simp only [AddMonoidHom.mk'_apply, alg_hom_eq_of_complex_lem_2, coeff_eq_zero_of_complex_lem_4]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, coeff_eq_zero_of_complex_lem_4]
    simp [tb, coeff_eq_zero_of_complex_lem_4, complex_coeff_eq_lem_4]
  obtain ⟨h', h1, h2⟩ := aux_eq_lem_11620 (h_step_15089 (fr (I 0)).1) (by rw [aux_sym_6077, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, aux_sym_6077, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ aux_sym_2308 S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, aux_sym_6544⟩ : ∃ N ∈ aux_sym_2308 S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), aux_sym_1247 _ (coeff_iff_lem_4.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (aux_sym_5581 _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have aux_sym_1186 := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) aux_sym_6544
    simp only [map_mul, map_sub, map_pow, map_natCast, aux_sym_6077, ex, x1, map_one] at aux_sym_1186
    simp only [map_mul, map_sub, map_pow, t0, tb] at aux_sym_6544
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ aux_sym_2308 S (Fin T.n) := aux_mem_lem_2139 ((hs _).2 ⟨c.1.1 _, aux_sym_5026 _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : aux_sym_2308 S (Fin T.n)) ⟨_, aux_mem_lem_1767 b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (aux_mem_lem_2139 (a := constantCoeff N) (coeff_iff_lem_4.1 n1 0))) (mul_mem (mul_mem a1 (aux_mem_lem_1767 b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * aux_sym_6544 - aux_sym_1186 - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ aux_sym_1323 aux_sym_1492 using hψ
  have aux_sym_4257 : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [aux_sym_1492, map_sub, map_mul, aux_sym_6077, ex, h3, constantCoeff_C, mul_one, sub_self]
  have aux_sym_9620 : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • aux_sym_3558 x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (aux_sym_1492 b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      coeff_eq_zero_of_complex_lem_4, aux_sym_7160, aux_sym_6077, ex, h3, t1, nsmul_eq_mul] at a
    rw [aux_sym_7160, aux_sym_6077, ex, x1, h3, t1, ← map_one C, coeff_eq_zero_of_complex_lem_4] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [aux_sym_3558, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, aux_sym_7858⟩ := new V p T.n π ψ S₀ (aux_sym_2308 S _) G.1 lt pi (fun F => coeff_iff_lem_4.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨aux_sym_1323 b, by simpa [G.1.ne_zero] using aux_sym_4257 b, (hS b).1, (hS b).2.1, by simp only [aux_sym_9620]; exact (hS b).2.2⟩)
    (by simp only [aux_sym_9620]; exact dt)
  have aux_sym_5053 : ∀ f ∈ T.aux_sym_35 A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((aux_sym_8261 T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[aux_sym_4014] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := ring_hom_eq_of_subring_lem ((aux_sym_2308 S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap aux_sym_4014 T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : aux_sym_4014) ≠ 0).isUnit.map _) p0 fun f =>
        ((aux_sym_8261 T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => h_step_15089 (aux_sym_6690 f (aux_sym_961 le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := aux_sym_5053 _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, h_step_15089 (aux_sym_6690 _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap aux_sym_4014 T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, alg_hom_eq_of_complex_lem_2]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, h_step_43083, L1, L2, aux_sym_6390⟩ := aux_sym_6682 aux_sym_4257 fun b => add_mem (pow_mem (aux_mem_lem_1767 b) p) (nsmul_mem (aux_sym_1323 b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra aux_sym_4014 B] (b : T.R →ₐ[aux_sym_4014] B) (t : B) j u, T.aux_sym_235 j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.aux_sym_235 j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (aux_sym_6077 f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (aux_sym_6077 _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.aux_sym_7014 _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, aux_sym_6390, aux_sym_1492, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have aux_sym_4640 : ∀ j, ∀ u ∈ m.B V A, T.aux_sym_235 j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ aux_sym_2308 S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (h_step_15089 (fr _).1) j) (L2 _ (h_step_15089 (aux_sym_6690 u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← aux_sym_6077]
    exact e2 _ ⟨_, h_step_15089 (aux_sym_6690 u b)⟩ ((key j u d).trans (h_step_43083 _))
  have aux_sym_8706 := fun i => aux_sym_4640 1 _ (aux_sym_961 le (aux_sym_5491 m V i).2) (m.aux_sym_7014 i)
  have h_step_32677 : t ≠ 0 := fun z => by
    have := (aux_sym_8706 (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have aux_sym_2003 : t ∈ aux_sym_4014 := by
    have := aux_lem_11204 aux_sym_8261 G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.aux_sym_7014 i)).trans (aux_sym_8706 i)) (aux_sym_5026 i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (aux_lem_25852 (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.aux_sym_1126, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.aux_sym_7014 _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have aux_sym_6480 : ∀ f, a f ∈ aux_sym_4014 := fun f => Φ.apply_symm_apply f ▸ aux_lem_11204 aux_sym_8261 G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 h_step_32677) (aux_sym_8706 i)) (div_mem (aux_sym_5026 i) (pow_mem aux_sym_2003 1))) (Φ.symm f)
  have aux_sym_6827 : ∀ f, aux_sym_4592 V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, aux_sym_6077, t1] using aux_sym_7858 ⟨_, h_step_15089 h⟩ (ha f _ ▸ aux_sym_6480 f)
  obtain ⟨y, hy⟩ := (aux_sym_10676 T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := aux_sym_6690 (m.aux_sym_176 d) (aux_sym_961 le (prod_mem fun i _ => pow_mem (aux_sym_5491 m V i).2 _))
    have := aux_lem_2140 h_step_31248 (add_mem (aux_lem_8408 (aux_sym_6827 _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ h_step_47251, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have aux_sym_2778 : ∀ f ∈ T.aux_sym_35 A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have aux_sym_3597 := fun f => ((aux_sym_7048 T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t h_step_32677 * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => aux_sym_2778 _ (aux_sym_3597 _ (aux_sym_961 le (aux_sym_5491 m V i).2)).1 ▸ aux_sym_6480 _, fun f h i => aux_sym_2778 f h ▸ aux_sym_6827 f i⟩
  obtain ⟨j, hj⟩ := aux_sym_5053 f h
  obtain ⟨N, u, u1, aux_sym_8753⟩ := ((aux_sym_7048 T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t h_step_32677 * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [aux_sym_8753, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← aux_sym_4640 i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact aux_sym_10978 aux_sym_5325 pb (by simpa [mul_assoc] using (aux_sym_3597 _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end aux_sym_6671.aux_sym_3000.aux_sym_1455
