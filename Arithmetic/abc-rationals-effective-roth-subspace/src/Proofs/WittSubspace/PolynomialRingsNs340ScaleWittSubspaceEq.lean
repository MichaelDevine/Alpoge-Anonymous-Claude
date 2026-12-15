import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2
import Proofs.WittSubspace.ExplicitBoundsWittLt2
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι φ : Type} {s : ℕ}

section core_arithmetic_eq_lem_6186

variable {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_eq_of_witt_lem_42 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : ArtinGaloisNs1088 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : CoreArithmeticNs16 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_442 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ}
    (z : ArtinGaloisNs1088 p ι' K) (R : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (P : CoreArithmeticNs16 K dep) :
    ev K h_step_hyp_6540 z (ev K dep R P) = ev K dep (ArtinGaloisNs1088.map (ev K h_step_hyp_6540 z).toRingHom R) P := by
  change (ev K h_step_hyp_6540 z).comp (aeval fun v : ConvexMeasureNs106 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, ArtinGaloisNs1088.map, WittVector.map_coeff]
  rfl

end core_arithmetic_eq_lem_6186

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def absDef_512 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K) :
    ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ absDef_540 n k τ v) * x v

private theorem coeff_eq_lem_686 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K)
    (v : PolynomialRingsStruct210 ι φ s) (j : ℕ) :
    (absDef_512 n k τ c x v).coeff j = c⁻¹ ^ (absDef_540 n k τ v * p ^ j) * (x v).coeff j := by
  rw [absDef_512, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, ← pow_mul]

private theorem witt_subspace_eq_lem_2354 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K) (b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) (r : K) :
    ev K _ (absDef_512 n k τ c x) (monomial b r) =
      c⁻¹ ^ matrixDef_272 p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, coeff_eq_lem_686, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (absDef_540 n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ matrixDef_272 p n k τ b := by
    simp only [matrixDef_272, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem witt_subspace_eq_of_supp_lem_24 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))
    (hF : ∀ a ∈ F.support, matrixDef_272 p n k τ a ≤ N) :
    ev K _ (absDef_512 n k τ c x) (wittSubspaceDef_804 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (wittSubspaceDef_804 p K n k hn τ N F) := by
  rw [wittSubspaceDef_804, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : matrixDef_272 p n k τ (a + Finsupp.single (wittSubspaceDef_796 n hn) (N -
      matrixDef_272 p n k τ a)) = N := by
    rw [matrixDef_272, map_add, ← matrixDef_272, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [witt_subspace_eq_lem_2354, hw]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_coeff_lem_14 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K) (hx : (x polynomialRingsDef_282).coeff 0 = 1)
    (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    ev K _ x (wittSubspaceDef_804 p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [wittSubspaceDef_804, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x polynomialRingsDef_282).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section primeDef_188

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_prop_of_coeff_lem_4 {n : ℕ} (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K)
    (hx : (x polynomialRingsDef_282).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x polynomialRingsDef_282) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x polynomialRingsDef_282).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [IsWittLtPred2, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [IsWittLtPred2, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [IsWittLtPred2, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, witt_eq_zero_lem]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem witt_exists_of_coeff_lem_8 {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : ArtinGaloisNs1088 p (PolynomialRingsStruct210 ι φ s) K) (hx : (x polynomialRingsDef_282).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l) *
          wittSumDef (ι := ι) (φ := φ) (s := s) p K n (mvpolyPolyDef_696 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x polynomialRingsDef_282) ^ mvpolyPolyDef_696 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := witt_prop_of_coeff_lem_4 (n := n) x hx
  refine ⟨_, ?_, h1 ▸ sum_mem_lem_1222 hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [wittSumDef, map_sum, map_mul, map_intCast, map_pow]

end primeDef_188

private theorem witt_subspace_le_of_prime_lem_42 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n))
    (h : deg_ne_lem p (IsSuppLePred2 n k τ) a ≤ E) : matrixDef_272 p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (matrixDef_272 p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * deg_ne_lem p (IsSuppLePred2 n k τ) a := by
    simp only [matrixDef_272, deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [IsSuppLePred2, absDef_540, val_iff_lem_160]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem witt_subspace_prop_of_mvpoly_poly_lem_252 {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)}
    (hP : mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (IsSuppLePred2 (s := s) n k τ) E)
    {z' : PolynomialRingsStruct210 ι φ s → ℤ}
    (hz' : IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) (absMvpolyPolyDef_6 n k q J z u) (mvpolyPolyDef_1046 n k q J τ z u) z')
    (h0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z')
      (wittSubspaceDef_532 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ E (mvpolyPolyDef_1212 (s := s) p
        (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P = 0 := by
  set K := MatrixLinearNs370.AlgClosureLoc6 p
  set I := mvpolyPolyLogDef n k q J
  have ht : (q : ℤ) ^ I * z' polynomialRingsDef_282 ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' polynomialRingsDef_282
  set c : K := (z' polynomialRingsDef_282 : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := wittDef_82 p K z'
  set x' := absDef_512 n k τ c x
  have hx' : (x' polynomialRingsDef_282).coeff 0 = 1 := by
    have hx0 : (x polynomialRingsDef_282).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' polynomialRingsDef_282)
    rw [coeff_eq_lem_686, hx0]
    simp [absDef_540, polynomialRingsDef_282, hc]
  have hF0 : ev K _ x' (mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← witt_subspace_eq_of_coeff_lem_14 hn k τ (p ^ (n - 1) * E) x' hx',
      witt_subspace_eq_of_supp_lem_24 hn k τ _ c x (mvpolyPolyDef_1212 p K n k τ P) fun a ha =>
        witt_subspace_le_of_prime_lem_42 hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [mvpolyPolyDef_1212, witt_subspace_eq_of_mvpoly_poly_lem_442, witt_subspace_eq_of_witt_lem_42 (w := wittDef_82 p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := witt_exists_of_coeff_lem_8 k τ x' hx' l
  have absDef_164 : z' (Sum.inl l) ≡ z l * z' polynomialRingsDef_282 ^ mvpolyPolyDef_696 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * mvpolyPolyDef_696 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ mvpolyPolyDef_696 n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' polynomialRingsDef_282) ^ mvpolyPolyDef_696 n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * mvpolyPolyDef_696 n k τ l) * z' (Sum.inl l) *
          z' polynomialRingsDef_282 ^ mvpolyPolyDef_696 n k τ l := by ring
      _ ≡ z l * z' polynomialRingsDef_282 ^ mvpolyPolyDef_696 n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' polynomialRingsDef_282) ^ mvpolyPolyDef_696 n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ mvpolyPolyDef_696 n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' polynomialRingsDef_282 : WittVector p K)) ^ mvpolyPolyDef_696 n k τ l
    rw [map_mul, map_mul, witt_eq_lem_18 n absDef_164, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end ExplicitBounds.PolynomialRingsNs340
