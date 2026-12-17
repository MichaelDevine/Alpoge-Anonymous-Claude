module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix17
public import Proofs.NumberField.NumberFieldValuationMvpoly16
public import Proofs.NumberField.NumberFieldMatrixDetNeZero6
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
public import Proofs.NumberField.NumberFieldMatrixZmodNeZero
public import Proofs.NumberField.NumberFieldMatrixComplexLe2
public import Proofs.NumberField.NumberFieldMatrixSubringEqZero3
public import Proofs.NumberField.NumberFieldValuationMatrixEq4
public import Proofs.NumberField.NumberFieldValuationMvpolyMem3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private lemma of_number_field_ideal_lem_2 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with aux_sym_10106 | hpd
    · have := Nat.le_of_dvd (by norm_num) aux_sym_10106
      interval_cases l
      · norm_num at aux_sym_10106
      · norm_num at hl
    · exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

private noncomputable def numberFieldValuationRingHomDef_5 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma eq_of_number_field_ring_hom_lem_16 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (k : ιM.fieldRange) :
    numberFieldValuationRingHomDef_5 ιM w' k = WithZeroMulInt.toNNReal (e := 2) two_ne_zero
      (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm k)) := rfl

private lemma eq_of_ring_hom_complex_lem_63 {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma aux_lem_12179 (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (zmodComplexDef_20 p) p := by
  have aux_sym_5406 : ∀ l : ℕ, zmodComplexDef_20 p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma mvpoly_eval_of_ring_hom_lem_7 {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (x : Fin 2 → R) (y : R) :
    f ((Q.map (MvPolynomial.eval x)).eval y) =
      ((Q.map (MvPolynomial.map (f : R →+* S))).map (MvPolynomial.eval (f ∘ x))).eval (f y) := by
  have h : (MvPolynomial.eval (f ∘ x)).comp (MvPolynomial.map (f : R →+* S)) =
      (f : R →+* S).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [Polynomial.map_map, h, ← Polynomial.map_map]
  exact (Polynomial.eval₂_at_apply (f : R →+* S) y).symm.trans (Polynomial.eval_map _ _).symm

open Classical in
theorem mvpoly_poly_eq_zero_of_weierstrass_lem (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, weierstrassComplexDef_10 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_54900 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = zmodComplexDef_20 p)
    (aux_sym_7610 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → aux_sym_9908 A τ₀ τ₀ →
      (∃ x : M, ιM x = aux_sym_10519 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (h_step_19821 : ∀ i, aux_sym_9908 (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (aux_sym_1391 : ∀ i, ιM (j₀ i) = aux_sym_10519 (τ₀ i))
    (h_step_14551 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1)
    (h_step_8903 : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_step_36059 : aux_sym_9908 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_step_34893 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → AuxNs1222 ψ ((k : ℤ) • X₀)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) M)) (aux_sym_8983 : M), Q.Monic ∧
      (∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((Q.coeff i).coeff s) ≤ 1) ∧ w'.valuation M aux_sym_8983 = 1 ∧
      (Q.map (MvPolynomial.eval (fun i => algebraMap L M (algebraMap K L (aux_sym_4971 (W i)))))).eval
        (algebraMap L M ρ * aux_sym_8983) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
        dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![aux_sym_10519 z₁, aux_sym_10519 z₂] ((Q.coeff i).map ιM)‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  obtain ⟨h_step_45437, h_step_49347⟩ := hζ
  have h_step_6784 : 7 ≤ p := by omega
  have h_step_14477 := of_number_field_ideal_lem_2 (Fact.out : p.Prime) hl h_step_20083 aux_sym_2101 q hq w hw w' hw'
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun v z => (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p v z with h_step_53136
  let red : SL(2, ℤ) → SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have h_step_23599 : ∀ γ : SL(2, ℤ), (red γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have h_step_25479 : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ZMod p) (z : ℍ),
      Ξ v (γ • z) = Ξ ((red γ)⁻¹.1.mulVec v) z := by
    intro γ v z
    have h := hT.fld_2885 0 p γ ((red γ)⁻¹.1.mulVec v) z
    rw [← h_step_23599, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
    simp only [h_step_53136, h]
  have h_step_27897 : ∀ (g : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → g.1.mulVec v ≠ 0 := by
    intro g v aux_sym_6589 h
    apply aux_sym_6589
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel g,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h_step_38491 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → MDiff (Ξ v) := fun v aux_sym_6589 =>
    (hT.fld_1800 0 p v aux_sym_6589).choose_spec.2.1
  set S : Finset SL(2, ZMod p) := Finset.univ.filter fun g => g ≠ 1 ∧ g ≠ -1 with hS
  have h_step_52168 : ∀ g ∈ S, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (g⁻¹).1.mulVec a ≠ a ∧ (g⁻¹).1.mulVec a ≠ -a := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    refine matrix_zmod_ne_zero_of_prime_lem_2 g⁻¹ (inv_ne_one.2 hg.2.1) fun h => hg.2.2 ?_
    rw [← inv_inv g, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! a ha using h_step_52168
  set b : SL(2, ZMod p) → Fin 2 → ZMod p := fun g => (g⁻¹).1.mulVec (a g) with hb
  have aux_sym_989 : ∀ g ∈ S, b g ≠ 0 := fun g hg => h_step_27897 _ _ (ha g hg).1
  have h_step_15951 : ∀ i, ∃ h_step_14826 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_step_14826 v) = aux_sym_3180 0 p * zmodComplexDef_17 0 p v (τ₀ i) := by
    intro i
    choose! f hf using (aux_sym_7610 (τ₀ i) (A₀ i) (hA₀ i) (h_step_19821 i)).2 0
    exact ⟨f, hf⟩
  choose h_step_14826 h_step_13106 using h_step_15951
  set μ₀ := N * K₀ with hμ₀
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ g ∈ S, (Ξ (a g) z - ιM (h_step_14826 i (b g))) ^ μ₀ with hT'
  have h_step_49760 : X₀ ≠ 0 := by
    rintro rfl
    simp [aux_sym_9908] at h_step_36059
  have h_step_7265 : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' h_step_49760
  set s : Finset (Matrix (Fin 2) (Fin 2) ℤ) := (Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀ with h_step_18713
  have hscard : s.card = K₀ := by
    rw [h_step_18713, Finset.card_image_of_injective _ h_step_7265, Nat.card_Icc]
    omega
  have hs : ∀ X ∈ s, AuxNs1222 ψ X ∧ aux_sym_9908 X (τ₀ 0) (τ₀ 1) ∧ -X ∉ s := by
    intro X hX
    rw [h_step_18713, Finset.mem_image] at hX
    obtain ⟨k, hk, rfl⟩ := hX
    rw [Finset.mem_Icc] at hk
    refine ⟨h_step_34893 k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      have : (0 : ℤ) < k := by exact_mod_cast hk.1
      exact mul_pos (pow_pos this 2) h_step_36059.1
    · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℂ) * h_step_36059.2
    · rw [h_step_18713, Finset.mem_image]
      rintro ⟨k', hk', h⟩
      rw [Finset.mem_Icc] at hk'
      have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
      rcases smul_eq_zero.1 h' with h'' | h''
      · omega
      · exact h_step_49760 h''
  set AuxNs6851 := ιM.fieldRange
  set v' := numberFieldValuationRingHomDef_5 ιM w' with hv'
  have hKx : ∀ x : M, ιM x ∈ AuxNs6851 := fun x => ιM.mem_fieldRange_self x
  have h_step_1822 : ∀ x : M, v' ⟨ιM x, hKx x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
    intro x
    rw [hv', eq_of_number_field_ring_hom_lem_16, eq_of_ring_hom_complex_lem_63]
  have h_step_13079 : ∀ x : M, v' ⟨ιM x, hKx x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := fun x => by
    rw [h_step_1822]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  have aux_sym_9549 : numberFieldValuationRingHomDef ιM w' AuxNs6851 hKx v' := by
    intro x hx
    rw [h_step_1822]
    apply NNReal.coe_injective
    rw [eq_of_number_field_lem_16 w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]
  set A : Subring ℂ := v'.integer.map AuxNs6851.subtype
  have h_step_51612 : ∀ z ∈ A, ∃ h : z ∈ AuxNs6851, v' ⟨z, h⟩ ≤ 1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩
  have h_step_30498 : ∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A := fun x hx =>
    Subring.mem_map.2 ⟨⟨ιM x, hKx x⟩, (h_step_13079 x).2 hx, rfl⟩
  have aux_sym_5406 : h_step_45437 ^ p = 1 :=
    ιM.injective (by rw [map_pow, h_step_49347, (aux_lem_12179 p).pow_eq_one, map_one])
  have h_step_30234 : (aux_sym_540 p : Set ℂ) ⊆ A := by
    have h_step_37412 : w'.valuation M h_step_45437 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, aux_sym_5406, map_one])
    have hmem : zmodComplexDef_20 p ∈ A := h_step_49347 ▸ h_step_30498 h_step_45437 h_step_37412
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  have hprim : IsPrimitiveRoot h_step_45437 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ιM) (by rw [h_step_49347]; exact aux_lem_12179 p)
      ιM.injective
  have h_step_21305 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : red γ = 1 := Subtype.ext (by rw [h_step_23599, hγ]; rfl)
    simp only [hT', h_step_25479, h1, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have aux_sym_4200 : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), AuxNs6518 p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ AuxNs6851, v' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := complex_prod_mem_of_subring_lem_2 hT.fld_1800 A h_step_30234 S
      (fun g => (red γ)⁻¹.1.mulVec (a g)) (fun g hg => h_step_27897 _ _ (ha g hg).1)
      (fun g => ιM (h_step_14826 i (b g))) (fun g hg => h_step_30498 _ (le_of_number_field_matrix_lem_2 hT ιM p w' hl
        (τ₀ i) (A₀ i) (hA₀ i) (h_step_19821 i) 0 (b g) (aux_sym_989 g hg) _ (h_step_13106 i _ (aux_sym_989 g hg)))) μ₀
    refine ⟨B, φ, ?_, fun k => h_step_51612 _ (hφ k)⟩
    convert hE using 2 with z
    simp only [hT']
    simp only [h_step_25479]
    rfl
  have h_step_41736 : ∀ i (γ : SL(2, ℤ)),
      (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ i ≠ γ • τ₀ i) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₀ i) ≤ ε →
        ‖T i z‖ ≤ C * ε ^ (N * s.card) := by
    intro i γ hγ
    have h_step_2469 : red γ ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hγ γ ?_ rfl, fun h => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_step_23599, h]
        rfl
      · have hneg : red (-γ) = -red γ := by
          ext i j
          simp [red]
        rw [← h_step_23599, hneg, h, neg_neg]
        rfl
    obtain ⟨ha0, -, -⟩ := ha _ h_step_2469
    set g := red γ
    set f : ℍ → ℂ := fun z => Ξ (a g) z - ιM (h_step_14826 i (b g))
    have aux_sym_706 : f (γ • τ₀ i) = 0 := by
      show Ξ (a g) (γ • τ₀ i) - ιM (h_step_14826 i (b g)) = 0
      rw [h_step_25479, sub_eq_zero, h_step_13106 i _ (aux_sym_989 g h_step_2469)]
    obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ :=
      dist_norm_le_of_complex_lem_6 ((h_step_38491 _ ha0).sub mdifferentiable_const) (γ • τ₀ i)
    set h_step_39856 : ℍ → ℂ := fun z => ∏ g' ∈ S.erase g, (Ξ (a g') z - ιM (h_step_14826 i (b g'))) ^ μ₀
    have h_step_44942 : Continuous h_step_39856 := continuous_finsetProd _ fun g' hg' =>
      ((h_step_38491 _ (ha g' (Finset.mem_of_mem_erase hg')).1).continuous.sub continuous_const).pow _
    obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 h_step_44942 (γ • τ₀ i) 1 one_pos
    refine ⟨(max C₁ 0) ^ μ₀ * (‖h_step_39856 (γ • τ₀ i)‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
    have aux_sym_6653 : 0 ≤ dist z (γ • τ₀ i) := dist_nonneg
    have hz₁ : dist z (γ • τ₀ i) < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
    have hz₂ : dist z (γ • τ₀ i) < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
    have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
      calc ‖f z‖ = ‖f z - f (γ • τ₀ i)‖ := by rw [aux_sym_706, sub_zero]
        _ ≤ C₁ * dist z (γ • τ₀ i) := hC₁ z hz₁
        _ ≤ max C₁ 0 * dist z (γ • τ₀ i) := mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_6653
        _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
    have h_step_10338 : ‖h_step_39856 z‖ ≤ ‖h_step_39856 (γ • τ₀ i)‖ + 1 := by
      have h := hR₂ z hz₂
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le (h_step_39856 z) (h_step_39856 (γ • τ₀ i))]
    have hsplit : T i z = f z ^ μ₀ * h_step_39856 z :=
      (Finset.mul_prod_erase S (fun g' => (Ξ (a g') z - ιM (h_step_14826 i (b g'))) ^ μ₀) h_step_2469).symm
    rw [hscard, ← hμ₀, hsplit, norm_mul, norm_pow]
    calc ‖f z‖ ^ μ₀ * ‖h_step_39856 z‖ ≤ (max C₁ 0 * ε) ^ μ₀ * (‖h_step_39856 (γ • τ₀ i)‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_step_10338 (norm_nonneg _)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (aux_sym_6653.trans hz)) _)
      _ = (max C₁ 0) ^ μ₀ * (‖h_step_39856 (γ • τ₀ i)‖ + 1) * ε ^ μ₀ := by rw [mul_pow]; ring
  obtain ⟨Q, h_step_30683, h_step_8600, h_step_51154, h_step_28980⟩ := mvpoly_poly_eq_zero_of_valuation_lem hT.fld_514 hprim hR ψ hψ AuxNs6851 hKx v'
    aux_sym_9549 s hs (h_step_21305 0) (h_step_21305 1) (aux_sym_4200 0) (aux_sym_4200 1) (h_step_41736 0) (h_step_41736 1)
  have h_step_39851 : ∀ i, aux_sym_10519 (τ i) = ιM (algebraMap L M (algebraMap K L (aux_sym_4971 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, h_step_25667, -⟩ := hτ i
    rw [eq_of_weierstrass_complex_lem_7 hT.aux_sym_4549 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) h_step_25667,
      ← RingHom.comp_apply ιM, h_step_54900, aux_sym_4971, aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  set t : Fin 2 → M := fun i =>
    ∏ g ∈ S, (algebraMap L M (weierstrassAlgHomDef_6 0 p (W i) (e i (a g))) - h_step_14826 i (b g)) ^ μ₀ with ht
  have h_step_3491 : ∀ i, ιM (t i) = T i (τ i) := by
    intro i
    simp only [ht, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun g hg => ?_
    rw [← RingHom.comp_apply ιM, h_step_54900,
      eq_of_weierstrass_number_field_lem_3 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) 0 (a g) (ha g hg).1]
  have htu : ∀ i, w'.valuation M (t i) = 1 := by
    intro i
    simp only [ht, map_prod, map_pow]
    refine Finset.prod_eq_one fun g hg => ?_
    obtain ⟨ha0, aux_sym_8036, hne'⟩ := ha g hg
    obtain ⟨x, hx, hxv⟩ := h_step_8903 i 0 (a g) ha0
    have hxe : x = h_step_14826 i (a g) := ιM.injective (by rw [hx, h_step_13106 i _ ha0])
    have hsep := eq_of_number_field_ring_hom_lem_4 hT ιM p h_step_6784 w' h_step_14477 (τ₀ i) (j₀ i) (aux_sym_1391 i) (h_step_14551 i).1
      (h_step_14551 i).2 (h_step_14826 i) (h_step_13106 i) (a g) (b g) ha0 (aux_sym_989 g hg) (Ne.symm aux_sym_8036)
      (fun h => hne' (neg_eq_iff_eq_neg.2 h).symm)
    rw [hxe] at hxv
    have hd : algebraMap L M (weierstrassAlgHomDef_6 0 p (W i) (e i (a g))) - h_step_14826 i (b g) =
        (h_step_14826 i (a g) - h_step_14826 i (b g)) - (h_step_14826 i (a g) - algebraMap L M (weierstrassAlgHomDef_6 0 p (W i) (e i (a g)))) := by
      ring
    rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv), hsep,
      one_pow]
  set aux_sym_3783 := ιM.rangeRestrictFieldEquiv
  have h_step_51394 : ∀ k : AuxNs6851, ιM (aux_sym_3783.symm k) = k := fun k => ιM.rangeRestrictFieldEquiv_apply_symm_apply k
  have aux_sym_8921 : (Q.map (MvPolynomial.map (aux_sym_3783.symm : AuxNs6851 →+* M))).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ aux_sym_3783.symm.injective) Q
  refine ⟨Q.map (MvPolynomial.map (aux_sym_3783.symm : AuxNs6851 →+* M)), t 0 * t 1, h_step_30683.map _, fun i s' => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    have h := h_step_8600 i s'
    rwa [hv', eq_of_number_field_ring_hom_lem_16, WithZeroMulInt.toNNReal_le_one_iff one_lt_two] at h
  · have h₁ : ∀ i, aux_sym_10519 (τ i) ∈ AuxNs6851 := fun i => by
      rw [h_step_39851 i]
      exact hKx _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ AuxNs6851 := by
      rw [← h_step_3491 0, ← h_step_3491 1, ← hρ, ← h_step_54900, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact hKx _
    have hx : (fun i => algebraMap L M (algebraMap K L (aux_sym_4971 (W i)))) =
        aux_sym_3783.symm ∘ ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩] := by
      funext i
      apply ιM.injective
      fin_cases i <;> simp [h_step_51394, h_step_39851]
    have hyv : algebraMap L M ρ * (t 0 * t 1) = aux_sym_3783.symm ⟨_, hy⟩ := by
      apply ιM.injective
      rw [h_step_51394]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, h_step_3491 0, h_step_3491 1, ← RingHom.comp_apply ιM, h_step_54900, hρ, mul_assoc]
    rw [hx, hyv, ← mvpoly_eval_of_ring_hom_lem_7, h_step_28980 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  · obtain ⟨C, r₀, hr₀, aux_sym_7917⟩ := h_step_51154 i
    refine ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    have aux_sym_5060 : ((Q.map (MvPolynomial.map (aux_sym_3783.symm : AuxNs6851 →+* M))).coeff i).map ιM =
        MvPolynomial.map AuxNs6851.subtype (Q.coeff i) := by
      rw [Polynomial.coeff_map, MvPolynomial.map_map]
      rw [show ιM.comp (aux_sym_3783.symm : AuxNs6851 →+* M) = AuxNs6851.subtype from RingHom.ext fun k => h_step_51394 k]
    rw [aux_sym_5060, aux_sym_8921, hμ₀, ← hscard]
    exact aux_sym_7917 z₁ z₂ ε hε h₁ h₂

end AuxNs3019
