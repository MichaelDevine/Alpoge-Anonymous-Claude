module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix17
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def mvpolyFinsetOptionDef_2 {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem mvpoly_eq_of_ring_hom_finset_lem {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (mvpolyFinsetOptionDef_2 E z) = mvpolyFinsetOptionDef_2 E (fun a => f (z a)) := by
  simp [mvpolyFinsetOptionDef_2, map_prod, map_sub, map_sum, map_mul]

private theorem le_of_valuation_finset_lem {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((mvpolyFinsetOptionDef_2 E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (mvpolyFinsetOptionDef_2 E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, mvpolyFinsetOptionDef_2, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (mvpolyFinsetOptionDef_2 E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(mvpolyFinsetOptionDef_2 E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have h_step_16576 : (MvPolynomial.aeval s (mvpolyFinsetOptionDef_2 E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_16576
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem lt_of_valuation_finset_lem_2 {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((mvpolyFinsetOptionDef_2 E x).coeff m - (mvpolyFinsetOptionDef_2 E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (mvpolyFinsetOptionDef_2 E x') = MvPolynomial.map r (mvpolyFinsetOptionDef_2 E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (mvpoly_eq_of_ring_hom_finset_lem O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (mvpoly_eq_of_ring_hom_finset_lem O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (mvpolyFinsetOptionDef_2 E x')) = 0 := by
    rw [mvpoly_eq_of_ring_hom_finset_lem, mvpolyFinsetOptionDef_2, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, mvpoly_eq_of_ring_hom_finset_lem, mvpolyFinsetOptionDef_2, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def matrixZmodDef_10 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem matrix_zmod_ne_zero_lem_5 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def complexDef_531 (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else aux_sym_3180 b.1 p * zmodComplexDef_17 b.1 p b.2 τ

private theorem complex_mem_of_zmod_prime_lem_2 (hE : zmodComplexDef_3) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧ AuxNs6266 p p (complexDef_531 p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : complexDef_531 p b = fun _ => 0 := funext fun τ => by simp [complexDef_531, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : complexDef_531 p b = fun τ => (aux_sym_3180 b.1 p : ℂ) * zmodComplexDef_17 b.1 p b.2 τ :=
      funext fun τ => by simp [complexDef_531, h]
    rwa [hf']

private theorem matrix_zmod_lem_4 (hL : matrixZmodDef_19) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    complexDef_531 p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = complexDef_531 p b τ := by
  by_cases h : b.2 = 0
  · simp [complexDef_531, h]
  · simp only [complexDef_531, h, matrix_zmod_ne_zero_lem_5 g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem aux_lem_20060 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zmodComplexDef_20 p)
    {c : ℂ} (hc : c ∈ aux_sym_540 p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have aux_sym_5102 : zmodComplexDef_20 p ^ p = 1 := by
    rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_step_2415 : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, aux_sym_5102, map_one])
  have aux_sym_6080 : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, h_step_2415, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, aux_sym_6080, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem poly_eval_le_of_valuation_lem {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zmodComplexDef_20 p)
    (c : Polynomial (aux_sym_540 p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (aux_sym_540 p).subtype (ιM t) c := by
  choose d aux_sym_1538 aux_sym_5488 using fun i => aux_lem_20060 v ιM p hζ (c.coeff i).2
  refine ⟨d, aux_sym_1538, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, aux_sym_5488]
  rfl

private theorem sum_le_lem_184 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem sum_lt_of_valuation_finset_lem {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem alg_hom_zmod_ne_zero_of_weierstrass_lem (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_54900 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = zmodComplexDef_20 p)
    (aux_sym_7610 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → aux_sym_9908 A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (h_step_33973 : q.valuation K (aux_sym_4971 W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (h_step_45515 : aux_sym_9908 A τ₀ τ₀) (j₀ : M) (aux_sym_1391 : ιM j₀ = aux_sym_10519 τ₀)
    (h_step_18966 : w'.valuation M (algebraMap L M (algebraMap K L (aux_sym_4971 W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, h_step_25667, -⟩ := id hτ
  set V := w'.valuation M
  set aux_sym_4410 := algebraMap L M (algebraMap K L (aux_sym_4971 W)) with h_step_33857
  have h_step_23762 : ιM aux_sym_4410 = aux_sym_10519 τ := by
    have h1 : ιM aux_sym_4410 = ι (algebraMap K L (aux_sym_4971 W)) := RingHom.congr_fun h_step_54900 _
    have h_step_49070 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, eq_of_weierstrass_complex_lem_7 hT.aux_sym_4549 _ h_step_49070 Λ hΛ τ h_step_25667]
    simp [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_step_2478 : V aux_sym_4410 ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [h_step_33857, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' h_step_33973 _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = aux_sym_4410 - (aux_sym_4410 - j₀) by ring]
    exact V.map_sub_le h_step_2478 h_step_18966.le
  let _ := matrixZmodDef_10 p
  obtain ⟨H, hH⟩ := hT.symmetric (aux_sym_540 p) (Fin 3 × (Fin 2 → ZMod p)) p p (complexDef_531 p)
    (Fact.out : p.Prime).pos (complex_mem_of_zmod_prime_lem_2 hT.fld_1800 p)
    (fun g b τ => matrix_zmod_lem_4 hT.fld_2885 p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with h_step_41183
  have h_step_4209 : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let aux_sym_1878 : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (weierstrassAlgHomDef_6 b.1 p W (e b.2))
  have hxv : ∀ b, ιM (aux_sym_1878 b) = complexDef_531 p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [aux_sym_1878, complexDef_531, h]
    · simp only [aux_sym_1878, complexDef_531, h, ite_false]
      rw [← eq_of_weierstrass_number_field_lem_3 ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun h_step_54900 _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = complexDef_531 p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [complexDef_531, h]⟩
    · obtain ⟨y, hy⟩ := aux_sym_7610 τ₀ A hA h_step_45515 b.1 b.2 h
      exact ⟨y, by simp [complexDef_531, h, hy]⟩
  choose aux_sym_5721 hyv using hy
  have h_step_28034 : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = complexDef_531 p b t) →
      MvPolynomial.map ιM (mvpolyFinsetOptionDef_2 E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 t)) H := by
    intro z t hz
    rw [mvpoly_eq_of_ring_hom_finset_lem]
    simp only [hz, mvpolyFinsetOptionDef_2]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (mvpolyFinsetOptionDef_2 E aux_sym_1878).coeff m = ∑ i ∈ (H.coeff m).support, d i * aux_sym_4410 ^ i ∧
      (mvpolyFinsetOptionDef_2 E aux_sym_5721).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := poly_eval_le_of_valuation_lem V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, h_step_23762, ← MvPolynomial.coeff_map, h_step_28034 aux_sym_1878 τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, aux_sym_1391, ← MvPolynomial.coeff_map, h_step_28034 aux_sym_5721 τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have h_step_17582 := le_of_valuation_finset_lem V E h_step_4209 aux_sym_1878 fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact sum_le_lem_184 V _ d hd h_step_2478
  have h_step_6147 := le_of_valuation_finset_lem V E h_step_4209 aux_sym_5721 fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact sum_le_lem_184 V _ d hd hj0
  obtain ⟨σ, hσ, h_step_10940⟩ := lt_of_valuation_finset_lem_2 V E h_step_4209 aux_sym_1878 aux_sym_5721 h_step_17582 h_step_6147 fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact sum_lt_of_valuation_finset_lem V _ d hd h_step_2478 hj0 h_step_18966
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v aux_sym_6589 => ⟨aux_sym_5721 (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← matrix_zmod_lem_4 hT.fld_2885 p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [complexDef_531, aux_sym_6589]
  · simpa [aux_sym_1878, aux_sym_6589] using h_step_10940 (k, v)

end AuxNs3019
