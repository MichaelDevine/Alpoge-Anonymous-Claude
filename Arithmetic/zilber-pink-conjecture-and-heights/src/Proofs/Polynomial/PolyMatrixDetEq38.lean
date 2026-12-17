import Proofs.Matrix.MatrixIdealLocalRing13
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing Polynomial
variable {Λ : AuxStruct24 l} {p : ℕ}

theorem aux_sym_8516 {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : AuxNs5501 p σ) (f : K →+* F) (h : n + 1 < p)
    {M : aux_sym_5046 n K} {z : F} {v} (v0 : v ≠ 0) (aux_sym_6589 : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have aux_sym_9569 : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, aux_sym_6589, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace aux_sym_9569 := aux_sym_9569 (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at aux_sym_9569 e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.aux_sym_81.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, aux_sym_9569, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem eq_of_prime_lem_69 {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (aux_sym_2167 : (p : F) ∈ V.nonunits) {M : aux_sym_5046 n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (aux_sym_6589 : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : aux_sym_5046 n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have aux_sym_9569 : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, aux_sym_6589, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, aux_sym_9569]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have aux_sym_7014 : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, aux_sym_8407, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 aux_sym_8407)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 aux_sym_2167), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [aux_sym_7014] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : aux_sym_8465 H k) (δ : AuxNs1249 H k) (μ : aux_sym_1905 H k) {g g' t t' u : aux_sym_5046 n k}
include γ δ μ
theorem aux_sym_8465.aux_lt_lem_750 (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (p : g' ∈ aux_sym_7328 H k Λ) (p' : g' ∈ aux_sym_7328 H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have aux_sym_1143 : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.aux_sym_5807 δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((aux_sym_7103 H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (aux_sym_1143 r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => aux_eq_lem_7985 (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, aux_sym_2778, -, y2⟩ := γ.aux_lem_3476 (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem aux_sym_2778 (h (i + r + 1))
  rw [← (aux_sym_9970.aux_lem_361 δ (aux_eq_lem_7985 (s i).mon (s i).inv) (s i) (show aux_sym_9970 H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.aux_sym_8325.aux_eq_lem_16246 (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem aux_sym_8465.aux_exists_lem_377 (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ aux_sym_10408 H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, aux_sym_87 H w g := by
  have aux_sym_4428 : ∀ {s s' a : aux_sym_5046 n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ aux_sym_7328 H k {0} := fun {s s' a} p q r e =>
    aux_iff_lem_2092.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 p
      obtain ⟨d, rfl⟩ := aux_eq_lem_6182 q
      have := congrFun₂ e i j
      rw [aux_sym_10.aux_sym_2003, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, aux_sym_10.aux_eq_lem_6508, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.aux_eq_lem_9023 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) hg
    obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_10.aux_eq_lem_13333 ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.aux_lem_11867 a1
    obtain ⟨v', v2, v3, -⟩ := γ.aux_lem_11867 v1
    obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_lem_10361 ht
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_10.aux_eq_lem_13333 aux_sym_1323 v1
    obtain ⟨b, w, aux_sym_8407, -⟩ := mul_mem (aux_sym_10568 ht') s1
    obtain ⟨b', w', aux_sym_6691, -⟩ := mul_mem s1 (aux_sym_10568 ht)
    have f := δ.aux_sym_1626 (γ.aux_le_lem_5300 b).1 (by simpa only [map_zero] using aux_sym_8407.aux_sym_1814 0) b' aux_sym_6691 (mul_mem a2 aux_sym_2778) (mul_mem aux_sym_7014 v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← aux_sym_4257, ← mul_assoc z, ← aux_sym_619]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, aux_sym_1492, one_mul])
    obtain ⟨s2, w, aux_sym_7098, -⟩ := s1
    obtain ⟨d, rfl⟩ := aux_eq_lem_6182 ht
    obtain ⟨d', rfl⟩ := aux_eq_lem_6182 ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.aux_lem_3476 s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (aux_sym_7098 i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.aux_decl_305
  have q := (γ.aux_sym_2245.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.aux_eq_lem_13735 hu h0) fun f => by rw [aux_sym_4428 ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.aux_eq_lem_56 hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (aux_sym_10149 _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.aux_lem_3476 hg
  rw [mul_one] at e
  exact γ.aux_sym_176 μ (γ.aux_le_lem_5300 hg).1 g1 (aux_sym_4428 ht ht' r' e) (aux_sym_4428 ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem aux_sym_4826 (aux_sym_7314 : aux_sym_4504.auxDef_6781) (reg : auxDef_9754) : aux_sym_5162.auxDef_146 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.aux_sym_2030
  obtain ⟨c', -, hr⟩ := aux_le_lem_7946 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, aux_sym_5336, rfl⟩ ⟨t1, -, aux_sym_9222⟩ ⟨-, aux_sym_6691⟩ ⟨aux_sym_7167, aux_sym_4350⟩ aux_sym_725 aux_sym_5151 h_step_51152
  have w := aux_lem_14893 aux_sym_7314 e
  obtain ⟨h_step_10282, h_step_55451, -⟩ := hc e.W (w.aux_sym_303 (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨h_step_25787, r1, r2, aux_sym_1252⟩ := γ.aux_lem_3476 t1
  obtain rfl := inv_eq_right_inv r2
  have aux_sym_4629 : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_step_41123 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← aux_sym_4629]; exact mul_mem (mul_mem t1 (aux_lem_7219 aux_sym_4350)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.aux_sym_3482 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', aux_sym_6704, aux_sym_2033, aux_sym_8014⟩ := γ.aux_lem_3476 (pow_mem h_step_41123 m)
  have p1 : J' ∈ aux_sym_7328 e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_step_51152 _ (by
    rw [mulVec_mulVec, aux_sym_2033, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ aux_sym_7328 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.aux_lem_22736 aux_sym_6704).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, aux_sym_2033, one_mulVec]
  obtain ⟨r, aux_sym_6612, hG⟩ := γ.aux_lt_lem_750 δ μ (γ.aux_le_lem_5300 (pow_mem h_step_41123 m)).1 aux_sym_2033 p1 (γ.aux_sym_1099 (γ.aux_le_lem_5300 aux_sym_6704).1 aux_sym_8014 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_step_50126, h_step_17934, aux_sym_5923⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : aux_sym_5046 _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ aux_sym_7167 a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_step_50126.aux_sym_1344 h_step_17934 (aux_sym_5923 Λ) (AuxNs3190.aux_lem_18527 ⟨h_step_50126, h_step_17934⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', aux_sym_10106, h7, -⟩ := h_step_50126.aux_lem_3476 h1
  have a1 := aux_sym_6413 (algebraMap Ω ℂ) h_step_50126.two h1
  have a2 := aux_sym_6413 (algebraMap Ω ℂ) h_step_50126.two aux_sym_10106
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have aux_sym_6438 : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (aux_lem_12449 le_top a1) t1
  obtain ⟨ω, aux_sym_9368⟩ := γ.aux_exists_lem_377 δ μ (pow_mem aux_sym_4350 (m * r)) (fun i hi z => aux_sym_725 i hi (by
      obtain ⟨d, hd⟩ := aux_eq_lem_6182 aux_sym_4350
      obtain ⟨a, ha⟩ := aux_sym_10.aux_ne_zero_lem_562 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have aux_sym_6589 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← aux_sym_10.aux_eq_lem_11262, mulVec_mulVec, ← hd, aux_sym_4629]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eq_of_prime_lem_69 e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (aux_sym_5151 a b)) v0 aux_sym_6589 (Nat.mul_pos m0 aux_sym_6612).ne' z
      rw [hd, diagonal_apply_eq, aux_sym_8516 w e.K.subtype (by omega) v0 aux_sym_6589 q hq])) (aux_mem_lem_1440 (algebraMap Ω ℂ) h2) (aux_sym_10.aux_lem_13099 (P := (· ∈ aux_sym_10408 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => aux_sym_10.aux_mem_lem_2095 trivial a.2 trivial)
      (fun _ _ => mul_mem) (aux_mem_lem_2209 (algebraMap Ω ℂ) h_step_50126.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (aux_sym_4629 _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 aux_sym_6438 x1 aux_sym_9368
  have aux_sym_9616 := aux_sym_10.aux_eq_lem_16063 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := aux_mem_lem_2386 (Λ := ⊥) (Λ' := ⊥) δ (γ.aux_le_lem_5300 x1).1 aux_sym_9616 aux_sym_9368 (aux_eq_lem_7985 aux_sym_9368 aux_sym_9616) (by simp) (aux_lem_7219 a)
    rw [mul_assoc h, aux_sym_4629, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (aux_sym_2393 fun i p q => (p q).elim) this
  refine ⟨⟨k, aux_sym_10.AuxNs1249.int (O := e.W) h_step_55451 ?_ (aux_mem_lem_2079 (A := e.W.toSubring) h_step_55451.two aux_sym_5336), rfl⟩, h', ⟨a2, aux_sym_6438, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← aux_sym_10.aux_eq_lem_1721 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (AuxNs3190.aux_lem_18527 ⟨h_step_10282.map e.W.subtype, h_step_55451.map e.W.subtype⟩ e.K.subtype ?_) (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _))
    have := mul_mem (mul_mem a2 (aux_lem_7219 (it _ aux_sym_6691))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.aux_mem_lem_177 (aux_sym_9222 τ o)
  have aux_sym_2778 := mul_mem a1 (aux_sym_6413 τ.toRingHom γ.two a2)
  have y2 := (aux_sym_9368.mul v1).mul (of_ring_hom_lem_12 τ.toRingHom (aux_sym_9368.aux_decl_130 aux_sym_9616))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨aux_sym_2778, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toAuxStruct77 aux_sym_2778 a; ⟨i, y2.aux_sym_139 b q⟩⟩

end aux_sym_6671.aux_sym_5566
