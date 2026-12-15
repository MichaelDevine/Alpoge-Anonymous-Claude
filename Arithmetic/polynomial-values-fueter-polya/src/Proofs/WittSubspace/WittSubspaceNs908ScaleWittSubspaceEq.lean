import Proofs.WittSubspace.WittSubspaceNs908BinomialWittLt2

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section core_arithmetic_eq_lem_6186

theorem witt_subspace_eq_of_witt_lem_42 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : ArtinGaloisNs1088 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : CoreArithmeticNs16 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : ConvexMeasureNs106 (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem witt_subspace_eq_of_mvpoly_poly_lem_442 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} (z : ArtinGaloisNs1088 p ι' K)
    (R : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (P : CoreArithmeticNs16 K dep) :
    ev K h_step_hyp_6540 z (ev K dep R P) = ev K dep (ArtinGaloisNs1088.map (ev K h_step_hyp_6540 z).toRingHom R) P := by
  change (ev K h_step_hyp_6540 z).comp (aeval fun v : ConvexMeasureNs106 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, ArtinGaloisNs1088.map, WittVector.map_coeff]
  rfl

end core_arithmetic_eq_lem_6186

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def wittTeichmullerCoeffDef (n k : ℕ) (τ : ι → ℝ) (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K) : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ absDef_346 n k τ v) * x v

theorem coeff_eq_lem_228 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K) (v : PolynomialRingsStruct44 ι φ s) (j : ℕ) :
    (wittTeichmullerCoeffDef n k τ c x v).coeff j = c⁻¹ ^ (absDef_346 n k τ v * p ^ j) * (x v).coeff j := by
  rw [wittTeichmullerCoeffDef, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, ← pow_mul]

theorem witt_subspace_eq_lem_2564 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K)
    (b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (r : K) :
    ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) (wittTeichmullerCoeffDef n k τ c x) (monomial b r) =
      c⁻¹ ^ IsWittSubspaceLePred124 p n k τ b * ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, coeff_eq_lem_228, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (absDef_346 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ IsWittSubspaceLePred124 p n k τ b := by
    simp only [IsWittSubspaceLePred124, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem witt_subspace_eq_lem_364 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) (m : ℕ) :
    IsWittSubspaceLePred124 p n k τ (a + Finsupp.single (absDef_12 n hn) m) = IsWittSubspaceLePred124 p n k τ a + m := by
  rw [IsWittSubspaceLePred124, IsWittSubspaceLePred124, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [absDef_12, absDef_346, coreArithmeticDef_1746]

theorem witt_subspace_eq_of_supp_lem {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K)
    (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) (hF : ∀ a ∈ F.support, IsWittSubspaceLePred124 p n k τ a ≤ N) :
    ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) (wittTeichmullerCoeffDef n k τ c x) (ConvexMeasureNs2026 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x (ConvexMeasureNs2026 p K n k hn τ N F) := by
  simp only [ConvexMeasureNs2026, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [witt_subspace_eq_lem_2564, witt_subspace_eq_lem_364, Nat.add_sub_cancel' (hF a ha)]

theorem witt_subspace_eq_of_coeff_lem {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K)
    (hx : (x coreArithmeticDef_1746).coeff 0 = 1) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x (ConvexMeasureNs2026 p K n k hn τ N F) = ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [ConvexMeasureNs2026, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x (monomial (Finsupp.single (absDef_12 n hn) (N - IsWittSubspaceLePred124 p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x coreArithmeticDef_1746).coeff 0) ^ (N - IsWittSubspaceLePred124 p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem witt_eq_of_coeff_lem_8 [CharP K p] {n : ℕ} (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K) (hx : (x coreArithmeticDef_1746).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x coreArithmeticDef_1746) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x coreArithmeticDef_1746).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [IsWittLtPred4, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [IsWittLtPred4, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [IsWittLtPred4, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, witt_eq_zero_lem]

theorem witt_exists_of_coeff_lem_4 [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) K)
    (hx : (x coreArithmeticDef_1746).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) * wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n (ackermannBound n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x coreArithmeticDef_1746) ^ ackermannBound n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := witt_eq_of_coeff_lem_8 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((ackermannBound n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : PolynomialRingsStruct44 ι φ s => n) x).toRingHom
        (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittSumDef_2, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact sum_mem_lem_1222 hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem witt_subspace_le_lem_1254 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n))
    (h : deg_ne_lem p (absDef_130 n k τ) a ≤ E) : IsWittSubspaceLePred124 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : PolynomialRingsStruct44 ι φ s, absDef_130 n k τ t = (absDef_346 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [absDef_130, absDef_346]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (IsWittSubspaceLePred124 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * deg_ne_lem p (absDef_130 (m + 1) k τ) a := by
    simp only [IsWittSubspaceLePred124, deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, val_iff_lem_160]
    field_simp
    ring
  have h' : (IsWittSubspaceLePred124 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : IsWittSubspaceLePred124 p (m + 1) k τ a ≤ p ^ m * E)


theorem witt_subspace_eq_lem_1574 : MvpolyPolyPrimeStruct50 := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep witt_subspace_eq_zero_lem_174
  have ht : (q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * z' coreArithmeticDef_1746 ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep coreArithmeticDef_1746
  have hl : ∀ l, (q : ℤ) ^ (mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : MatrixLinearNs370.AlgClosureLoc6 p := ((z' coreArithmeticDef_1746 : ℤ) : MatrixLinearNs370.AlgClosureLoc6 p) with h_step_hyp_53444
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' coreArithmeticDef_1746 := (CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * z' coreArithmeticDef_1746 :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : ArtinGaloisNs1088 p (PolynomialRingsStruct44 ι φ s) (MatrixLinearNs370.AlgClosureLoc6 p) := wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z' with h_step_hyp_6264
  have hx0 : (x coreArithmeticDef_1746).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) (z' coreArithmeticDef_1746)
    simp only [h_step_hyp_6264, wittDef_82, h_step_hyp_53444]
    exact h
  set x' := wittTeichmullerCoeffDef n k τ c x with h_step_hyp_40498
  have hx' : (x' coreArithmeticDef_1746).coeff 0 = 1 := by
    rw [h_step_hyp_40498, coeff_eq_lem_228, hx0]
    simp [absDef_346, coreArithmeticDef_1746, hc]
  have hF : ∀ a ∈ (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P).support, IsWittSubspaceLePred124 p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => witt_subspace_le_lem_1254 hn k τ E a (((Finsupp.mem_supported (MatrixLinearNs370.AlgClosureLoc6 p) _).mp hP) ha)
  have hF0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x' (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) = 0 := by
    rw [← witt_subspace_eq_of_coeff_lem hn k τ (p ^ (n - 1) * E) x' hx', h_step_hyp_40498, witt_subspace_eq_of_supp_lem hn k τ _ c x _ hF]
    have h0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * E)
        (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0 := witt_subspace_eq_zero_lem_174
    rw [h0, mul_zero]
  rw [show ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x' (wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x').toRingHom
        (fun l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl l) *
          wittSumDef_2 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l))) P from witt_subspace_eq_of_mvpoly_poly_lem_442 x' _ P] at hF0
  rw [witt_subspace_eq_of_witt_lem_42 (w := wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := witt_exists_of_coeff_lem_4 k τ x' hx' l
  have absDef_164 : z' (Sum.inl l) ≡ z l * z' coreArithmeticDef_1746 ^ ackermannBound n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' coreArithmeticDef_1746 ^ ackermannBound n k τ l)
    have h2 := (ht.pow (ackermannBound n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l) * z' (Sum.inl l) * z' coreArithmeticDef_1746 ^ ackermannBound n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * z' coreArithmeticDef_1746) ^ ackermannBound n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) *
        WittVector.truncate n ((z' coreArithmeticDef_1746 : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) ^ ackermannBound n k τ l := by
    rw [witt_eq_lem_18 n absDef_164]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) *
      WittVector.truncate n (x' coreArithmeticDef_1746) ^ ackermannBound n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ ackermannBound n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ ackermannBound n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) = _
      rw [map_pow]
    have e2 : x' coreArithmeticDef_1746 = WittVector.teichmuller p c⁻¹ * ((z' coreArithmeticDef_1746 : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' coreArithmeticDef_1746 : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end Arithmetic2.E.WittSubspaceNs908
