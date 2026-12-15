import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm

namespace CoreArithmeticNs1424

variable {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)}

def absDef_240 {g k : ℕ} (X : PolynomialRingsNs1366 g k Γ) (σ : Γ) : AddSubgroup (V (Fin g) × V (Fin g)) :=
  AddSubgroup.ofSub {q | X.IsArtinGaloisExistsPred326 σ q.1 q.2}
    (let ⟨a', h⟩ := matrix_linear_eq_lem_1464 matrix_linear_eq_lem_5830 g k Γ X σ 0; ⟨(0, a'), h⟩)
    fun x hx y hy => by
      change X.IsArtinGaloisExistsPred326 σ (x + -y).1 (x + -y).2
      simp only [← sub_eq_add_neg]
      exact matrix_linear_eq_lem_10620 matrix_linear_eq_lem_5830 (matrix_linear_eq_lem_1464 matrix_linear_eq_lem_5830) (matrix_linear_eq_lem_13430 matrix_linear_eq_lem_5830) g k Γ X σ _ _ _ _ hx hy

theorem core_arithmetic_iff_lem_230 {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} {q : V (Fin g) × V (Fin g)} :
    q ∈ absDef_240 X σ ↔ X.IsArtinGaloisExistsPred326 σ q.1 q.2 :=
  Iff.rfl

theorem core_arithmetic_ne_zero_lem_8 (X : PolynomialRingsNs1366 g k Γ) (a : PolynomialRingsStruct384 (Fin g)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • (a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = 0 := by
  obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
  refine ⟨k * m, mul_ne_zero X.ne_zero m₀, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
  exact X.exponent _ hm

variable {X : PolynomialRingsNs1366 g k Γ} {W : PolynomialRingsNs1366 G 1 Γ} {ψ : Fin 8 → Hom X W} {χ : Hom W X} {i₀ : Fin 8}

theorem core_arithmetic_mem_lem_630 (χ : Hom W X) {x : V (Fin G)} (h : x ∈ W.matrixMatrixDef_12) : χ.real x ∈ X.matrixMatrixDef_12 := by
  obtain ⟨a, ha, rfl⟩ := (PolynomialRingsNs1366.matrix_iff_lem_8 (X := W)).1 h
  exact (PolynomialRingsNs1366.matrix_iff_lem_8 (X := X)).2 ⟨χ.nat_deg_ne_zero_of_coeff_lem a, χ.lattice a ha, (χ.prop_fld_2090 a).symm⟩

theorem sum_eq_lem_2144 (σ : Γ) (a : Fin 8 → PolynomialRingsStruct384 (Fin g))
    (h : ∀ i, X.action σ (a i : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = a i) :
    W.action σ ((∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (a i) : PolynomialRingsStruct384 (Fin G)) : PolynomialRingsStruct384 (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (a i) : PolynomialRingsStruct384 (Fin G)) := by
  rw [QuotientAddGroup.mk_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (ψ i).action σ _ _ (h i)


theorem core_arithmetic_prop_lem_2396 (hs : ConvexMeasureNs1172 ψ χ i₀) (σ : Γ) {b b' : V (Fin G)} (h : W.IsArtinGaloisExistsPred326 σ b b') :
    X.IsArtinGaloisExistsPred326 σ (χ.real b) (χ.real b') := by
  obtain ⟨d, -, hd⟩ := hs.scalar
  obtain ⟨a, rfl⟩ := hs.real b
  choose a' ha' using fun i => matrix_linear_eq_lem_1464 matrix_linear_eq_lem_5830 _ _ _ X σ (a i)
  have un := matrix_linear_eq_lem_13430 matrix_linear_eq_lem_5830
  have hW : W.IsArtinGaloisExistsPred326 σ (∑ i, (ψ i).real (a i)) (∑ i, (ψ i).real (a' i)) := by
    have := core_arithmetic_iff_lem_230.1 (sum_mem fun i _ =>
      core_arithmetic_iff_lem_230.2 (ConvexMeasureNs1498.polynomial_rings_eq_lem_6800 (hs.embedding i) (ha' i)) :
        ∑ i, ((ψ i).real (a i), (ψ i).real (a' i)) ∈ absDef_240 W σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have hX : X.IsArtinGaloisExistsPred326 σ (∑ i, d i • a i) (∑ i, d i • a' i) := by
    have := core_arithmetic_iff_lem_230.1 (sum_mem fun i _ => zsmul_mem (core_arithmetic_iff_lem_230.2 (ha' i)) (d i) :
        ∑ i, d i • (a i, a' i) ∈ absDef_240 X σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have e : ∀ c : Fin 8 → V (Fin g), χ.real (∑ i, (ψ i).real (c i)) = ∑ i, d i • c i := fun c => by
    simp [map_sum, hd]
  have hp := core_arithmetic_mem_lem_630 χ (((un _ _ _ W σ).1 _ _ _ _ hW (by rw [sub_self]; exact zero_mem _)).1 h)
  rw [map_sub, e] at hp
  rw [e]
  exact ((un _ _ _ X σ).1 _ _ _ _ hX (by rw [sub_self]; exact zero_mem _)).2 hp

theorem core_arithmetic_eq_lem_18966 (hs : ConvexMeasureNs1172 ψ χ i₀) {e : AlgebraicNumbers →+* ℂ} (h : IsAbelianHeightsExistsPred264 X e) : IsAbelianHeightsExistsPred264 W e := by
  intro n n₀
  let v : Bool × Fin G → PolynomialRingsStruct384 (Fin G) := fun t =>
    if t.1 then (Pi.single t.2 (n : ℚ)⁻¹, 0) else (0, Pi.single t.2 (n : ℚ)⁻¹)
  choose a ha using fun t => hs.nat_deg_ne_zero_of_coeff_lem (v t)
  choose m m₀ hm using fun q : (Bool × Fin G) × Fin 8 => core_arithmetic_ne_zero_lem_8 X (a q.1 q.2)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h (∏ q, m q) (Finset.prod_ne_zero_iff.2 fun q _ => m₀ q)
  refine ⟨Z, fun σ hσ y hy => ?_⟩
  have fix : ∀ t, W.action σ (v t : PolynomialRingsStruct384 (Fin G) ⧸ W.lattice) = v t := fun t => by
    rw [ha t]
    refine sum_eq_lem_2144 σ _ fun i => IsConvexMeasureExistsPred82 σ hσ _ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (t, i))
    rw [hc, mul_comm, mul_smul, hm, smul_zero]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨l, hl⟩ := CoreArithmeticNs2794.polynomial_rings_iff_lem_140.1
    (W.le ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy)))
  have n₁ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have hc : c = ∑ t, (if t.1 then l.1 t.2 else l.2 t.2) • v t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun (congrArg Prod.fst hl) i
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.fst_sum, Pi.single_apply, ← this]
      field_simp
    · have := congrFun (congrArg Prod.snd hl) i
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ← this]
      field_simp
  rw [hc, QuotientAddGroup.mk_sum, map_sum]
  simp only [QuotientAddGroup.mk_zsmul, map_zsmul, fix]

theorem matrix_linear_prop_of_prime_lem_8 (hs : ConvexMeasureNs1172 ψ χ i₀) {σ : Γ} {p : ℕ} (hp : p.Prime) (h : X.IsAbelianHeightsEqZeroPred12 σ p) :
    W.IsAbelianHeightsEqZeroPred12 σ p := by
  intro n y hn hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a, rfl⟩ := hs.nat_deg_ne_zero_of_coeff_lem c
  choose m m₀ hm using fun i => core_arithmetic_ne_zero_lem_8 X (a i)
  set M := ∏ i, m i
  have hM : ∀ i, M • (a i : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = 0 := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = m i * c from hc, mul_comm, mul_smul, hm, smul_zero]
  have M₀ : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => m₀ i
  have n₀ : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set u := (p ^ M.factorization p) ^ n.totient
  have hu : u • ((∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (a i) : PolynomialRingsStruct384 (Fin G)) : PolynomialRingsStruct384 (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (a i) : PolynomialRingsStruct384 (Fin G)) :=
    (nsmul_eq_nsmul_iff_modEq.2 ((Nat.ModEq.pow_totient (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hy))).trans (one_nsmul _)
  have fix : ∀ i, X.action σ ((u • a i : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = (u • a i : PolynomialRingsStruct384 (Fin g)) := by
    intro i
    refine h (M / p ^ M.factorization p) _ ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp M₀)) ?_
    obtain ⟨r, hr⟩ : p ^ M.factorization p ∣ u := dvd_pow_self _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero n₀)).ne'
    have hu' : M / p ^ M.factorization p * u = r * M := by
      calc M / p ^ M.factorization p * u = r * (p ^ M.factorization p * (M / p ^ M.factorization p)) := by
            rw [hr]; ring
        _ = r * M := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [QuotientAddGroup.mk_nsmul, ← mul_smul, hu', mul_smul, hM, smul_zero]
  have e : (u • ∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (a i) : PolynomialRingsStruct384 (Fin G)) = ∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (u • a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm
  rw [← hu, ← QuotientAddGroup.mk_nsmul, e, sum_eq_lem_2144 σ _ fix]

end CoreArithmeticNs1424

theorem core_arithmetic_eq_lem_12216 : CoreArithmeticNs1424 := fun _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun _ => CoreArithmeticNs1424.core_arithmetic_eq_lem_18966 hs, fun _ =>
    ⟨fun _ _ => CoreArithmeticNs1424.core_arithmetic_prop_lem_2396 hs _, fun _ hp => CoreArithmeticNs1424.matrix_linear_prop_of_prime_lem_8 hs hp⟩⟩

end CoreArithmeticNs2522.RelativeForm
