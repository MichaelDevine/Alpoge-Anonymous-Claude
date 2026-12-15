module

public import Proofs.PolynomialRings.PolynomialRingsBezoutNs2MvpolyPoly1122
public import Proofs.PolynomialRings.ArtinGaloisNs1256BoundedMvpolyPolyLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.CoreArithmeticNs2822

open MvPolynomial Arithmetic2.V.EffectiveForm ArtinGaloisNs1256.MatrixLinearNs158

section ConvexMeasureNs2232
variable {σ : Type}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_572 {g : ℕ} {φ : MvPolynomial σ ℤ} (h : Bounded2 g φ) (j : ℕ) :
    Bounded2 g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs


end ConvexMeasureNs2232

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def sum_exists_lem_8 (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem coeff_eq_of_mvpoly_poly_lem_2 (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (sum_exists_lem_8 κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [sum_exists_lem_8, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem poly_eq_of_mvpoly_lem (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (sum_exists_lem_8 κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [sum_exists_lem_8, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous m N)]
  ring

def mvpolyPolyCoeffDef_18 (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), sum_exists_lem_8 κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem poly_eq_of_mvpoly_lem_130 (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (mvpolyPolyCoeffDef_18 κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, mvpolyPolyCoeffDef_18, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, poly_eq_of_mvpoly_lem, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def IsMvpolyPolyCoeffLePred (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem coeff_le_of_mvpoly_poly_lem_68 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (IsMvpolyPolyCoeffLePred wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [IsMvpolyPolyCoeffLePred, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem coeff_eq_of_mvpoly_poly_lem_320 (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (IsMvpolyPolyCoeffLePred wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((mvpolyPolyCoeffDef_18 κ c wt Q).coeff j) := by
  classical
  have hcoeff : (mvpolyPolyCoeffDef_18 κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, mvpolyPolyCoeffDef_18, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, coeff_eq_of_mvpoly_poly_lem_2]
  rw [hcoeff, IsMvpolyPolyCoeffLePred, Polynomial.eval₂_finsetSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open PolynomialRingsNs1946


theorem polynomial_rings_eq_lem_1786 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (forms ℓ ρ θ u x j) = forms ℓ ρ θ u (φ ∘ x) j := by
  simp [forms, schemesCurvesDef_318, map_sum, map_mul, map_pow, map_intCast]

theorem polynomial_rings_eq_lem_1910 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    mvpolyPolyDef_1122 C j = T * algebraMap K L (forms C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := polynomial_rings_eq_lem_1786 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, mvpolyPolyDef_1122, forms, forms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [schemesCurvesDef_318, IsCardAbsSumLePred2, Function.comp, Option.elim, map_one]
  ring

end Cone


theorem artin_galois_eq_lem_6694 {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : AlgOfSize g y x) :
    AlgOfSize g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, core_arithmetic_eq_lem_15176⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (combinatorics_graph_eq_lem_6106 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [core_arithmetic_eq_lem_15176, map_zero]

section Span
variable {L : Type} [Field L] [CharZero L]

theorem submodule_nat_deg_mem_of_mvpoly_poly_lem (K' : IntermediateField ℚ L) {y x : L} {F : Polynomial K'} {d : ℕ} (hF : F.Monic)
    (hd : F.natDegree = d) (hy : Polynomial.aeval y F = 0) (hx : x ∈ IntermediateField.adjoin K' {y}) :
    x ∈ Submodule.span K' (Set.range fun i : Fin d => y ^ (i : ℕ)) := by
  subst hd
  have hint : IsIntegral K' y := ⟨F, hF, by rwa [Polynomial.aeval_def] at hy⟩
  have hx' : x ∈ Algebra.adjoin K' {y} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have val_fld_1424 : F ≠ 1 := by rintro rfl; simp at hy
  change Polynomial.aeval y p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (p := p) hy,
    Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_modByMonic_lt p hF val_fld_1424),
    ← Fin.sum_univ_eq_sum_range (fun i => (p %ₘ F).coeff i • y ^ i)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Span

section Common
variable {σ : Type}

theorem CoreArithmeticStruct82 {O L : Type} [Fintype O] [DecidableEq O] [Field L] {d b : ℕ} (t : σ → L) (y : L)
    (x : O → L) (a : O → Fin d → L) (p q : O → Fin d → MvPolynomial σ ℤ)
    (hp : ∀ o j, Bounded2 b (p o j)) (hq : ∀ o j, Bounded2 b (q o j)) (polynomial_rings_eq_lem_1442 : ∀ o j, aeval t (q o j) ≠ 0)
    (hpq : ∀ o j, aeval t (q o j) * a o j = aeval t (p o j)) (hx : ∀ o, x o = ∑ j, a o j * y ^ (j : ℕ)) :
    ∃ (D : MvPolynomial σ ℤ) (num : O → Polynomial (MvPolynomial σ ℤ)),
      Bounded2 ((Fintype.card O * d + 1) * b + d) D ∧
      (∀ o, PolynomialRingsNs1488 ((Fintype.card O * d + 1) * b + d) (num o)) ∧ D ≠ 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t D * x o := by
  classical
  set S : Finset (O × Fin d) := Finset.univ with hS
  have hcard : S.card = Fintype.card O * d := by simp [hS]
  have hle : Fintype.card O * d * b ≤ (Fintype.card O * d + 1) * b + d :=
    le_trans (Nat.mul_le_mul_right b (Nat.le_succ _)) (Nat.le_add_right _ _)
  have h_abs_hyp_36 : ∀ o j, Bounded2 (b + Fintype.card O * d * b) (p o j * ∏ k ∈ S.erase (o, j), q k.1 k.2) := by
    intro o j
    have h1 := ((combinatorics_graph_eq_lem_6106 σ (O × Fin d) b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (S.erase (o, j))
      (fun k => q k.1 k.2) fun k _ => hq k.1 k.2).2
    refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hp o j) h1)
    have : (S.erase (o, j)).card ≤ Fintype.card O * d := hcard ▸ Finset.card_erase_le
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b this) b
  refine ⟨∏ k ∈ S, q k.1 k.2, fun o => ∑ j : Fin d, Polynomial.monomial (j : ℕ)
    (p o j * ∏ k ∈ S.erase (o, j), q k.1 k.2), ?_, fun o => ⟨?_, fun k => ?_⟩, ?_, fun o => ?_⟩
  · have h1 := ((combinatorics_graph_eq_lem_6106 σ (O × Fin d) b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S
      (fun k => q k.1 k.2) fun k _ => hq k.1 k.2).2
    rw [hcard] at h1
    exact mvpoly_poly_le_lem_296 hle h1
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs with h_le_hyp_8252
    · have := j.2
      omega
    · rfl
  · rw [Polynomial.finsetSum_coeff]
    have h2 := ((combinatorics_graph_eq_lem_6106 σ (Fin d) (b + Fintype.card O * d * b) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ : Finset (Fin d)) (fun j => (Polynomial.monomial (j : ℕ)
        (p o j * ∏ k ∈ S.erase (o, j), q k.1 k.2)).coeff k) fun j _ => by
          rw [Polynomial.coeff_monomial]; split_ifs
          · exact h_abs_hyp_36 o j
          · exact mvpoly_poly_le_lem_90 _).1
    refine mvpoly_poly_le_lem_296 (le_of_eq ?_) h2
    simp only [Finset.card_univ, Fintype.card_fin]
    ring
  · intro h
    have h1 := congrArg (aeval t) h
    rw [map_prod, map_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun k _ => polynomial_rings_eq_lem_1442 k.1 k.2) h1
  · rw [hx o, Finset.mul_sum, Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_prod]
    rw [← Finset.mul_prod_erase S (fun k => aeval t (q k.1 k.2)) (Finset.mem_univ (o, j))]
    simp only
    rw [← hpq]
    ring

theorem tot_deg_ne_zero_of_mvpoly_poly_lem_8 {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.2 hP)
    fun m => m.sum fun _ e => e
  intro h
  have IsPolyCoeffNatDegLePred6 : Finsupp.degree a = P.totalDegree := by
    rw [totalDegree, hsup, Finsupp.degree_apply]
    rfl
  have h1 : (homogeneousComponent P.totalDegree P).coeff a = (0 : MvPolynomial σ ℤ).coeff a := by rw [h]
  rw [coeff_homogeneousComponent] at h1
  simp only [IsPolyCoeffNatDegLePred6, ↓reduceIte] at h1
  exact (mem_support_iff.1 ha) (h1.trans (by simp))

theorem artin_galois_prop_of_mvpoly_poly_lem_188 {g wt j : ℕ} {Q : Polynomial (MvPolynomial σ ℤ)} (hQ : PolynomialRingsNs1488 g Q) :
    PolynomialRingsNs1488 g (IsMvpolyPolyCoeffLePred wt j Q) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_le_of_mvpoly_poly_lem_68, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQ.1; omega)]
    simp
  · rw [coeff_le_of_mvpoly_poly_lem_68]
    split_ifs
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_572 (hQ.2 i) _
    · exact mvpoly_poly_le_lem_90 _

end Common

section PolynomialRingsNs1824
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] {T : L}

theorem artin_galois_eq_of_mvpoly_poly_lem_108 (hT : Transcendental K T) (κ : σ → K) (c lam : K) (wt δ m : ℕ) (D₀ : MvPolynomial σ ℤ)
    (Q : Polynomial (MvPolynomial σ ℤ))
    (h : Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) =
      aeval (fun j => T * algebraMap K L (κ j)) D₀ * (T ^ δ * algebraMap K L lam)) :
    (IsMvpolyPolyCoeffLePred wt (m + δ) Q).eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom
        (algebraMap K L c * T ^ wt) =
      aeval (fun j => T * algebraMap K L (κ j)) (homogeneousComponent m D₀) * (T ^ δ * algebraMap K L lam) := by
  have h2 : mvpolyPolyCoeffDef_18 κ c wt Q = sum_exists_lem_8 κ D₀ * Polynomial.C lam * Polynomial.X ^ δ := by
    rw [← sub_eq_zero]
    refine transcendental_iff.1 hT _ ?_
    rw [map_sub, poly_eq_of_mvpoly_lem_130, h, map_mul, map_mul, poly_eq_of_mvpoly_lem, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, sub_eq_zero]
    ring
  rw [coeff_eq_of_mvpoly_poly_lem_320, h2, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, coeff_eq_of_mvpoly_poly_lem_2,
    polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous m D₀), map_mul, pow_add]
  ring

end PolynomialRingsNs1824

section Equation
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

theorem poly_nat_deg_eq_zero_lem_2 (C : PolynomialRingsNs1946.Cone s ρ w θ u T n) : ∃ F' : Polynomial (gen (mvpolyPolyDef_1122 C)),
    F'.Monic ∧ F'.natDegree = C.F.natDegree ∧ Polynomial.aeval C.y F' = 0 := by
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* gen (mvpolyPolyDef_1122 C) :=
    (aeval fun j => (⟨mvpolyPolyDef_1122 C j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : gen (mvpolyPolyDef_1122 C))).toRingHom
  have hφ : (algebraMap (gen (mvpolyPolyDef_1122 C)) L).comp φ = (aeval (mvpolyPolyDef_1122 C)).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ => by simp [φ]) (fun j => by simp [φ])
  refine ⟨C.F.map φ, C.monic.map φ, C.monic.natDegree_map φ, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]
  exact (C.minimal C.F).2 dvd_rfl

end Equation

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.CoreArithmeticNs2822
