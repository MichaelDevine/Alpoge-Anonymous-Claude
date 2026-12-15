import Proofs.PolynomialRings.KPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270 AbelianHeightsNs314 PolynomialRingsNs1260 polynomial_rings_le_lem_1078)
open MatrixLinearNs2372.ComplexAnalyticNs108.I (card_prod_mem_lem_46)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem artin_galois_exists_of_mvpoly_poly_lem_62 {F : Type} [Field F] {I : MatrixLinearNs1768 g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : MatrixLinearSizeNs2 g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : MatrixLinearNs1270 Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (tensorLiouvilleDef_74 g r M) ≤ D)
    (b : Bool) : ∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, ∃ f, MatrixLinearNs1270 f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := MatrixLinearNs1270.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (card_prod_mem_lem_46 (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using polynomial_rings_le_lem_1078 D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, h_dvd_hyp_98, h_eq_hyp_32⟩, -⟩ := h
    refine ⟨U, h_dvd_hyp_98, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 h_eq_hyp_32 hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((AbelianHeightsNs314.submoduleDef_184 X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have matrix_linear_eq_lem_9940 : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, matrix_linear_eq_lem_9940, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have matrix_linear_eq_lem_662 : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [matrix_linear_eq_lem_662]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem abs_le_lem_2154 {L : ℕ} {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : suppCoeffDef o j = 1 ∨ suppCoeffDef o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem abs_sum_le_lem_232 {L : ℕ} {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => abs_le_lem_2154 h j
theorem artin_galois_eq_lem_9080 {L : ℕ} {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 L a) (q : ℕ) : MatrixLinearNs2108 (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F} (S : SumStruct60 h ζ u) (d d' : ℤ)
    {a b : ArtinGaloisFramesNs (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ card_abs_prod_le_lem a i - card_abs_prod_le_lem b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := witt_subspace_ne_lem_30 S d k (b + (2 * h) • matrix_det_eq_lem (d' • η))
  refine ⟨n, 2 * h * d' * sumDef_8 η + coreArithmeticDef_62 (matrix_det_eq_lem η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine core_arithmetic_eq_lem_6052 (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [card_abs_prod_le_lem, low, Pi.single_apply, core_arithmetic_eq_lem_25188, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [card_abs_prod_le_lem, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.convex_measure_exists_lem_240, ← mul_assoc, ← S.pure.core_arithmetic_le_lem_4540, CoreArithmeticInjNs.matrix_linear_eq_lem_13994, core_arithmetic_eq_lem_2944, CoreArithmeticInjNs.matrix_linear_eq_lem_5892]
    congr 2; ring

abbrev CoreArithmeticNs3880 (g r L : ℕ) := (artinGaloisDef_1040 g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def absDef_20 {L : ℕ} (d : CoreArithmeticNs3880 g r L) : ArtinGaloisFramesNs (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + matrix_det_eq_lem fun i => ((d.1 i : ℕ) : ℤ)
theorem artin_galois_exists_lem_910 {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F} (S : SumStruct60 (2 * (L : ℤ)) ζ u)
    {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 L a) : ∃ (d : CoreArithmeticNs3880 g r L) (k : ℤ), MatrixLinearNs2108 L (absDef_20 d) ∧ u a = ζ k * u (absDef_20 d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ card_abs_prod_le_lem a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (card_abs_prod_le_lem a i) h0.ne'
    have q := Int.emod_lt_of_pos (card_abs_prod_le_lem a i) h0
    refine ⟨⟨(card_abs_prod_le_lem a i % (4 * L)).toNat, by omega⟩, card_abs_prod_le_lem a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (card_abs_prod_le_lem a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (abs_le_lem_2154 h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = absDef_20 (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [absDef_20, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [absDef_20, up, card_abs_prod_le_lem] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev PolynomialRingsNs64 (g r M l : ℕ) := Fin (8 * M ^ 2) × (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → Fin (32 * l ^ 2))
open Classical in
def absDef_436 {l : ℕ} (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (d : PolynomialRingsNs64 g r M l) (a : ArtinGaloisFramesNs (g + r)) : ℂ := MatrixLinearNs1842.hasDerivDef_8 M ^ d.1.1 *
  matrix_linear_le_lem_562 l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem artin_galois_eq_lem_5278 (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) {l : ℕ} (lv : Lw g M) (convexMeasureDef_642 : 0 < l) {c₀ : MatrixLinearNs1568 g M} {T : ArtinGaloisNs1088 (g + r)}
    (h : T ∈ absDef_574 g r) (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M)
    (hr : ∀ c, σ (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) :
    ∃ d : PolynomialRingsNs64 g r M l, ∀ a, σ (matrix_linear_le_lem_562 l c₀ T a) = absDef_436 c₀ T d a := by
  classical
  have M0 := polynomial_rings_lt_lem_180 lv
  have core_arithmetic_le_lem_5828 : 0 < 8 * M ^ 2 := by positivity
  have contDef_4 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := artin_galois_eq_lem_6502 g r M lv σ c₀ T h T h n0 z hr
  have matrix_linear_mem_lem_1776 : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := by rw [MatrixLinearNs1842.hasDerivDef_8]; exact_mod_cast (CoreArithmeticNs1376.artin_galois_eq_lem_9808 core_arithmetic_le_lem_5828).pow_eq_one
  replace hk := (hk l _ contDef_4 dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have matrix_linear_eq_lem_4104 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (matrix_linear_eq_lem_4104 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k core_arithmetic_le_lem_5828⟩, d), fun a => ?_⟩
  rw [hk, absDef_436, ← pow_eq_pow_mod k matrix_linear_mem_lem_1776]
  have cg := CoreArithmeticNs1376.core_arithmetic_dvd_lem_166 (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (matrix_linear_eq_lem_4104 _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, card_abs_prod_le_lem, card_abs_prod_le_lem, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [core_arithmetic_eq_lem_25188])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, CoreArithmeticInjNs.abs_eq_lem_578 (core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ h n0).pure, matrix_card_exists_lem convexMeasureDef_642, one_mul]

theorem artin_galois_eq_lem_4462 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (tr : ArtinGaloisNs3102) (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (aut : F.IsArtinGaloisExistsPred448) : IsFinrankExistsPred162 := by
  intro g r M m n lv
  classical
  have M0 := polynomial_rings_lt_lem_180 lv
  obtain ⟨E, hE⟩ := polynomial_rings_exists_lem_352 IsMatrixSumEqPred2 tr r
  let artinGaloisDef_670 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (tensorLiouvilleDef_74 g r M) + g + X) * E
  let q := Fintype.card (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))
  have coreArithmeticDef_1234 : PolynomialRingsNs1260 artinGaloisDef_670 := ((((((((PolynomialRingsNs1260.const 2).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6)).add ((PolynomialRingsNs1260.const 2).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6)).add (PolynomialRingsNs1260.const 1)).add
    (PolynomialRingsNs1260.const _)).add (PolynomialRingsNs1260.const g)).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul (PolynomialRingsNs1260.const E))
  have mvpoly_poly_eq_lem_1986 := (PolynomialRingsNs1260.const 32).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow 2)
  have polynomial_rings_eq_lem_4406 := (PolynomialRingsNs1260.const (8 * M ^ 2)).mul (mvpoly_poly_eq_lem_1986.pow q)
  obtain ⟨c, hc⟩ := (((((coreArithmeticDef_1234.add (PolynomialRingsNs1260.const 1)).add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul coreArithmeticDef_1234)).add ((((PolynomialRingsNs1260.const 2).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).add (PolynomialRingsNs1260.const 3)).mul
    coreArithmeticDef_1234)).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6).add (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.mul (mvpoly_poly_eq_lem_1986.mul (polynomial_rings_eq_lem_4406.mul polynomial_rings_eq_lem_4406)))).add ((PolynomialRingsNs1260.const (m + 1)).add ((PolynomialRingsNs1260.const 2).mul
      ((((PolynomialRingsNs1260.const 4).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).pow (g + g)).mul ((((PolynomialRingsNs1260.const 8).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).add (PolynomialRingsNs1260.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨PolynomialRingsNs1210, mvpolyPolyDef_182, ⟨Q, sQ, coreArithmeticDef_482⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, polynomial_rings_not_lem_24, complexAnalyticDef_58, norm_sum_le_lem_4⟩, ok⟩
  have c1 := hc X PolynomialRingsNs1210
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have convexMeasureDef_642 := odd.pos
  obtain ⟨IsMvpolyPolyCoeffNeZeroPred, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have polynomial_rings_lt_lem_158 : w ≠ 0 ∧ CoreArithmeticNs1650 T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨mvpolyPolyDef_182.basis.1.ne_zero 0, CoreArithmeticNs1650.polynomialRingsDef_42 0⟩, ⟨one_ne_zero, CoreArithmeticNs1650.mvpoly_poly_eq_lem.mono zero_le_one le_rfl⟩]
  let U : Bool → ArtinGaloisFramesNs (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have artin_galois_le_lem_2234 : ∀ b, cond b G.T' G.T ∈ absDef_574 g r ∧ OptimalSubvarieties.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = matrix_linear_le_lem_562 l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (norm_sum_le_lem_4 c).1, fun a => (sU a).1⟩, ⟨s2, polynomial_rings_not_lem_24, fun c => (norm_sum_le_lem_4 c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : MatrixLinearNs2108 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (artin_galois_le_lem_2234 b).1 (artin_galois_le_lem_2234 b).2.1 _ L T ξ G.j
    _ w N X _ (artinGaloisDef_670 X) (artin_galois_le_lem_2234 b).2.2.1 mvpolyPolyDef_182.pos mvpolyPolyDef_182.le mvpolyPolyDef_182.hs polynomial_rings_lt_lem_158.1 polynomial_rings_lt_lem_158.2 (by omega)
    (by simpa only [← coreArithmeticDef_482] using artin_galois_exists_of_mvpoly_poly_lem_62 ty sQ le_rfl b) le_rfl l a _ convexMeasureDef_642 (abs_sum_le_lem_232 ha) ((artin_galois_le_lem_2234 b).2.2.2 a)
  generalize artinGaloisDef_670 X = Y at hU c1
  have abelianHeightsDef_106 : ∀ k, G.ζ l k ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun k => CurveReduction.artin_galois_iff_lem_48.2 fun O _ => by
    obtain ⟨O, rfl⟩ := CoreArithmeticInjNs.artin_galois_eq_lem_3026 G.j O
    exact ValuationSubring.mem_comap.2 (IsMvpolyPolyCoeffNeZeroPred k ▸ val_mem_lem_84 convexMeasureDef_642 k O)
  have int : ∀ b a, MatrixLinearNs2108 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (CurveReduction.artin_galois_mem_lem_346 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (CoreArithmeticNs98 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | MatrixLinearNs2108 l a} ∪ G.U' l '' {a | MatrixLinearNs2108 l a})
  have IsTensorLiouvilleLePred : ∀ E : IntermediateField (CoreArithmeticNs98 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, CurveReduction.artin_galois_mem_lem_278 T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have MatrixLinearNs996 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 mvpolyPolyDef_182.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × CoreArithmeticNs3880 g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if MatrixLinearNs2108 l (absDef_20 p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (absDef_20 p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, CoreArithmeticNs1376.artin_galois_eq_lem_6108, CoreArithmeticNs1376.artin_galois_eq_lem_6108, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, MatrixLinearNs2108 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := artin_galois_exists_lem_910 convexMeasureDef_642 (core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ (artin_galois_le_lem_2234 b).1 (artin_galois_le_lem_2234 b).2.1) ha
        rw [← IsMvpolyPolyCoeffNeZeroPred, ← (artin_galois_le_lem_2234 b).2.2.2, ← (artin_galois_le_lem_2234 b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero polynomial_rings_lt_lem_158.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero MatrixLinearNs996)))
          (pow_ne_zero _ polynomial_rings_lt_lem_158.1)) (mul_assoc w _ _ ▸ IsTensorLiouvilleLePred E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ MatrixLinearNs996 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (IsTensorLiouvilleLePred (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have fd : FiniteDimensional (CoreArithmeticNs98 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨abelianHeightsDef_106, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have contDef_4 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨contDef_4.ne'⟩
    have pr := CoreArithmeticNs1376.artin_galois_eq_lem_9808 contDef_4
    have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have artinGaloisDef_1328 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (CoreArithmeticNs98 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | MatrixLinearNs2108 l a} ∪ G.U' l '' {a | MatrixLinearNs2108 l a})
    have e : G.K l T ξ = K.restrictScalars (CoreArithmeticNs98 T) := by
      rw [IntermediateField.adjoin_adjoin_left, CoreArithmeticNs3620.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have h_finite_hyp_108 : FiniteDimensional (CoreArithmeticNs98 T) K := fd
    have abelianHeightsDef_568 : FiniteDimensional E K := Module.Finite.right (CoreArithmeticNs98 T) E K
    have rk := CoreArithmeticNs1376.mvpoly_poly_finrank_exists_lem (D := Fin (32 * l ^ 2) × PolynomialRingsNs64 g r M l × PolynomialRingsNs64 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = absDef_436 c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = absDef_436 c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := CoreArithmeticNs1376.artin_galois_eq_lem_6674 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := artin_galois_eq_lem_5278 artin_galois_eq_lem_6502 IsMatrixSumEqPred2 lv convexMeasureDef_642 s1 n1 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := artin_galois_eq_lem_5278      artin_galois_eq_lem_6502 IsMatrixSumEqPred2 lv convexMeasureDef_642 s2 polynomial_rings_not_lem_24 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, IsMvpolyPolyCoeffNeZeroPred, CoreArithmeticNs1376.artin_galois_eq_lem_6108, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (CoreArithmeticNs98 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have mvpoly_poly_eq_lem_1986 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have polynomial_rings_eq_lem_4406 : Fintype.card (PolynomialRingsNs64 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mvpoly_poly_eq_lem_1986 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (mvpolyPolyDef_182.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul mvpoly_poly_eq_lem_1986 (Nat.mul_le_mul polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406)))
  · intro l' hl'
    obtain ⟨core_arithmetic_ne_zero_lem_186, h_step_hyp_51746⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right convexMeasureDef_642
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [IsMvpolyPolyCoeffNeZeroPred, core_arithmetic_ne_zero_lem_186, coreArithmeticDef_2886, coreArithmeticDef_2886]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, artin_galois_eq_lem_9080 ha p, G.j.injective (by rw [(sU _).1, (h_step_hyp_51746 _).1, core_arithmetic_eq_lem_5574 p0])⟩))
    · exact sub _ (.inr ⟨_, artin_galois_eq_lem_9080 ha p, G.j.injective (by rw [(sU _).2, (h_step_hyp_51746 _).2, core_arithmetic_eq_lem_5574 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (mvpolyPolyDef_182.hs i).mono (by omega) ((AbelianHeightsNs314.submoduleDef_184 X).le (by omega))
    · refine CoreArithmeticNs1650.mono (D := 0) (B := 1) ⟨abelianHeightsDef_106 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (polynomial_rings_le_lem_1078 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← CurveReduction.artin_galois_eq_zero_lem_8 φ (CurveReduction.artin_galois_mem_lem_1018 (abelianHeightsDef_106 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, IsMvpolyPolyCoeffNeZeroPred, matrix_card_exists_lem convexMeasureDef_642, map_one]), CurveReduction.tensor_liouville_eq_zero_lem_2]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((AbelianHeightsNs314.submoduleDef_184 _).le (by omega))
      · exact CoreArithmeticNs1650.mvpoly_poly_eq_lem_20 (by positivity)

end OptimalSubvarieties.MatrixLinearNs1842.K
