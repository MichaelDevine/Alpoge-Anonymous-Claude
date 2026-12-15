import Proofs.SchemesCurves.CoreArithmeticNs2466TensorLiouvilleIff
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEqPart2
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 MvPowerSeries
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : ArtinGaloisNs1828 n l} {μ ν : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {g u x : CoreArithmeticNs1920 n A}
theorem det_eq_lem_66 (r : IsRegular (p : A)) (h : CoreArithmeticNs3786 p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  matrix_eq_lem_2352 (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem det_exists_lem_2 (r : IsRegular (p : A)) (h : CoreArithmeticNs3786 p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  matrix_eq_lem_2352 (det_eq_lem_190 r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem core_arithmetic_eq_lem_6060 (r : IsRegular (p : A)) (h : CoreArithmeticNs3786 p H Λ N x) (k : CoreArithmeticNs3786 p H Λ N (g * x)) : L.MatrixLinearNs2814 H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine matrix_eq_lem_2352 (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc] using det_eq_lem_66 r h this
theorem conj (P : MatrixLinearNs1720 p A) (h : CoreArithmeticNs3786 p H ⊤ (2 * N) x) (a : MatrixLinearNs34 H.L u) (c : LinearRecurrenceNatNs8 p (4 * N + 1) u 1) : ∃ g, MatrixLinearNs34 H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := det_exists_lem_2 P.1 h
  choose v core_arithmetic_eq_lem_15176 using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext core_arithmetic_eq_lem_15176)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (schemes_curves_eq_lem_1380 P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), core_arithmetic_eq_lem_6060 P.1 h (k ▸ schemes_curves_eq_lem_1120 h (core_arithmetic_eq_lem_7518 (polynomial_rings_exists_lem_10 a)))⟩, k⟩
theorem core_arithmetic_eq_of_abs_lem_52 (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : CoreArithmeticNs3786 p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine convexMeasureDef_422 (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem core_arithmetic_le_of_abs_lem_2 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : CoreArithmeticNs3786 p H ⊤ (2 * N) (cont_eq_lem_108 p H μ N ν A) :=
  core_arithmetic_eq_of_abs_lem_52 (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem core_arithmetic_eq_lem_15012 (h : g ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) ⊤) : CoreArithmeticNs3732 H μ g :=
  (sup_le (c := (⟨⟨{g | CoreArithmeticNs3732 H μ g}, matrix_linear_le_lem_816⟩, CoreArithmeticNs3984.witt_subspace_eq_lem_3268⟩ : Submonoid (CoreArithmeticNs1920 n A))) (fun _ t => (abs_exists_lem_176 t).elim fun d e => e ▸ schemes_curves_eq_lem_3642 d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : CoreArithmeticNs3732 H μ (ad H.L A (Pi.single i 1)) := matrix_linear_iff_of_matrix_lem_60.2 (LinearRecurrenceNs128.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [MatrixLinearNs1452.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, matrix_linear_le_lem_816 f f j k q, CoreArithmeticNs3984.witt_subspace_eq_lem_3268 j k q, smul_zero, add_zero]))) h
end
def IsCoreArithmeticExistsPred516 : Prop := IsMatrixLinearPropPred30 fun {p} e _ => (∀ g ∈ MatrixLinearNs1452.G e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) (⊤ : Subring e.W), MatrixLinearNs34 e.H.L g) ∧
  (∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, ∃ g' ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, g * g' = 1) ∧ ∀ N, ∀ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, CoreArithmeticNs3786 p e.H ⊤ (2 * N) x ∧ CoreArithmeticNs3732 e.H e.μ x
theorem core_arithmetic_eq_lem_16674 (w : IsNcardAbsExistsPred22) (rel : MatrixLinearNs1452.MvpolyPolyStruct108) : IsCoreArithmeticExistsPred516 := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (schemes_curves_eq_lem_1380 (core_arithmetic_eq_lem_20546 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨schemes_curves_eq_lem_1120 (core_arithmetic_le_of_abs_lem_2 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) q) (core_arithmetic_eq_lem_7518 (polynomial_rings_exists_lem_10 (r g m.1).1)), matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (core_arithmetic_eq_lem_15012 m.1)⟩⟩

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {α β : CoreArithmeticNs1920 D.n ℚ} {d k M N : ℕ}
theorem core_arithmetic_eq_of_coprime_norm_lem {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : primeDef_186 p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, val_iff_lem_160⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine norm_lt_lem_68 (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ val_iff_lem_160
  · exact val_iff_lem_160.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (norm_le_lem_1184 _ _) (norm_nonneg _) (u _)
theorem core_arithmetic_eq_of_coprime_lem (c : d.Coprime p) (h : ArtinGaloisNs3002 D D (d * k) α) (u : matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p M) : ArtinGaloisNs3002 D D k α := by
  have v := core_arithmetic_iff_lem_468.1 u.2.2
  rw [norm_lt_lem_98 h] at v
  obtain ⟨a, b, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := complex_analytic_iff_lem_66.1 h
  exact complex_analytic_iff_lem_66.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, artin_galois_iff_lem_806.1 fun i j => core_arithmetic_eq_of_coprime_norm_lem c (artin_galois_iff_lem_806.2 matrix_linear_eq_lem_12938 i j) fun q => core_arithmetic_mem_lem_518 u i j,
    artin_galois_iff_lem_806.1 fun i j => core_arithmetic_eq_of_coprime_norm_lem c (artin_galois_iff_lem_806.2 combinatoricsGraphDef_634 i j) fun q => v q i j⟩
theorem IsSubmoduleIffPred (D : PolynomialRingsNs280) (L j : ℕ) : ∃ κ : CoreArithmeticNs1920 D.n (ZMod L) → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), (∀ i, κ i ∈ matrix_linear_exists_lem_1216 D p 3) ∧
    ∀ α, ArtinGaloisNs3002 D D (p ^ j) α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → ∃ i, IsNormLePred52 L (matrix_linear_prop_lem_860 p α) (κ i) := by
  have : ∀ i : CoreArithmeticNs1920 D.n (ZMod L), ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ α B, PolynomialRingsNs1684.matrixMatrixDef_106 B = ((p ^ j : ℕ) : ℚ) • α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → B.map Int.cast = i →
      IsNormLePred52 L (matrix_linear_prop_lem_860 p α) κ := fun i => by
    by_cases h : ∃ α B, PolynomialRingsNs1684.matrixMatrixDef_106 B = ((p ^ j : ℕ) : ℚ) • α ∧ matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h
      refine ⟨_, polynomial_rings_eq_lem_4406, fun α B a1 _ a3 => core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (polynomial_rings_eq_lem_3516.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← mvpoly_poly_eq_lem_1986]
      exact Matrix.ext fun r s => by simpa [PolynomialRingsNs1684.matrixMatrixDef_106] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, core_arithmetic_mem_lem_1244, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (complex_analytic_iff_lem_66.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def IsCoreArithmeticExistsPred412 {L : ℕ} {a : CoreArithmeticNs3552 e L} (N : ℕ) (a' : CoreArithmeticNs3552 e L) (κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : ArtinGaloisNs1350 e) : Prop :=
  ∃ α y, AbsVariant e N α y ∧ CoreArithmeticNs1322 e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def CoreArithmeticNs3954 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {L _ U _} I => U.AbelianHeightsNs490 → ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, U.CoreArithmeticNs3878 {z | ∃ x' g, MatrixLinearNs34 e.H.L g ∧ IsCoreArithmeticExistsPred412 N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem sum_eq_lem_26 (w : IsNcardAbsExistsPred22) (witt_subspace_eq_lem_2366 : IsCoreArithmeticExistsPred516) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) (polynomial_rings_eq_lem_4404 : IsMatrixLinearMemPred16) (matrixLinearDef_1292 : IsMatrixLinearExistsPred648) : CoreArithmeticNs3954 := schemes_curves_eq_lem_2998 (toE witt_subspace_eq_lem_2366) <| schemes_curves_eq_lem_2998 IsMvpolyPolyCoeffNeZeroPred <| schemes_curves_eq_lem_2998 polynomial_rings_eq_lem_4404 <| schemes_curves_eq_lem_2998 matrixLinearDef_1292 <|
    abelianHeightsDef_230 fun D C p _ e _ h3 _ matrixLinearDef_1292 _ polynomial_rings_eq_lem_4404 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ witt_subspace_eq_lem_2366 N M c a m U φ I l nb matrixLinearDef_510 _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := witt_subspace_eq_lem_2366.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, linear_recurrence_eq_lem_228⟩ := e.val_fld_2590.fin M c
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsSubmoduleIffPred (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (sum_le_of_card_lem_18 matrixLinearDef_510 (polynomial_rings_eq_lem_4404 _ E₀ IsMvpolyPolyCoeffNeZeroPred M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × CoreArithmeticNs1920 D.n (ZMod (3 * M)) => {z | ∃ x' g, MatrixLinearNs34 e.H.L g ∧
    IsCoreArithmeticExistsPred412 N i.1.1 (κ i.2) (z.comp I.x) x' (g * (cont_eq_lem_108 p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, linear_recurrence_eq_lem_486 i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, matrix_linear_eq_lem_662, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨τ, s, hs, ⟨h, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩, v⟩ := f.ty2 N ν hν
  have k := complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 polynomial_rings_le_lem_1078 (abs_eq_lem_482 f.del.1 f.del.2 N).1) (core_arithmetic_eq_lem_25606 hb)
  obtain ⟨d', β', h_step_hyp_36872, hb', matrixLinearDef_800⟩ := (matrixLinearDef_1292.2.2.1 _ (prime_mem_lem_40 k)).2
  rw [norm_lt_lem_98 hb', ← matrix_eq_lem_1392] at matrixLinearDef_800
  replace hb' := core_arithmetic_eq_lem_25606 hb'
  generalize β'⁻¹ = β' at hb' matrixLinearDef_800
  have core_arithmetic_le_lem_1704 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, core_arithmetic_eq_lem_21856 hb, mul_one]
  have ha : ArtinGaloisNs3002 D D (p ^ (2 * N)) _ := core_arithmetic_eq_of_coprime_lem (h_step_hyp_36872.mul_left cd) (by convert complex_analytic_prop_lem_10 hb' k using 1; ring) matrixLinearDef_800
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at core_arithmetic_le_lem_1704 ha matrixLinearDef_800
  obtain ⟨a', m', val_fld_48, E', u'⟩ := linear_recurrence_eq_lem_228 _ (e.IsMvpolyPolyCardExistsPred10 _ _ _ ha (matrix_linear_eq_lem_3546 u))
  obtain ⟨i, hi⟩ := linear_recurrence_eq_lem_500 α ha matrixLinearDef_800
  obtain ⟨x, ε₀, -, e2, -, matrix_linear_eq_lem_9940, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (inj_eq_lem_368 e.toLoc)) (matrix_linear_mem_lem_1272 u (show mvpolyPolyDef_574 e ε₀ * E = mvpolyPolyDef_574 e ε * E by
    simpa only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one] using congrArg (fun x : ArtinGaloisNs1316 e => x * coeff_deg_sum_mem_lem β⁻¹) (matrix_linear_eq_lem_9940.trans matrix_linear_eq_lem_662.symm)))
  obtain ⟨x', ε', rfl, f2, -, linear_recurrence_eq_lem_836, -⟩ := r M c a' (f1 m') β' val_fld_48 E' ⟨d', h_step_hyp_36872, hb'⟩ (schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ u')
  have b := linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (witt_subspace_eq_lem_2366.1 _ m₀.1)) (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 I.fr.1.1) z)
  obtain ⟨g, g2, coreArithmeticDef_2204⟩ := conj (core_arithmetic_eq_lem_20546 w _).2.1 (core_arithmetic_le_of_abs_lem_2 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) hν) (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 e2) (linear_recurrence_eq_lem_872 b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (det_eq_of_matrix_lem_126 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact MatrixLinearNs1352.card_norm_le_of_matrix_lem_2 (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 f2)) (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (witt_subspace_eq_lem_2366.1 s (Submonoid.mem_sup_left hs.1))) (polynomial_rings_exists_lem_10 g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_step_hyp_36872, mul_one β ▸ complex_analytic_prop_lem_10 hb (matrix_iff_lem_14 hb'.1), one_mul β' ▸ complex_analytic_prop_lem_10 (matrix_iff_lem_14 hb.1) hb', rfl, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (cont_eq_lem_108 p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * cont_eq_lem_108 p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (det_eq_of_matrix_lem_126 b), mul_assoc s, ← mul_assoc (cont_eq_lem_108 _ _ _ _ _ _), ← coreArithmeticDef_2204]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := abs_exists_lem_176 ht
  obtain ⟨s, rfl⟩ := abs_exists_lem_176 hs.1
  have cm : diagonal t * mvpolyPolyDef_574 e (diagonal s * cont_eq_lem_108 p e.H e.μ N ν e.W) = mvpolyPolyDef_574 e (diagonal s * cont_eq_lem_108 p e.H e.μ N ν e.W) * diagonal t := by
    rw [cont_eq_lem_108, diagonal_mul_diagonal, show mvpolyPolyDef_574 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : mvpolyPolyDef_574 e ε'⁻¹ * mvpolyPolyDef_574 e ε' = 1 := by
    rw [← matrix_eq_lem_114, nonsing_inv_mul _ (core_arithmetic_le_lem_1128 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = mvpolyPolyDef_574 e _ * E
  rw [← mul_one α, ← core_arithmetic_eq_lem_13728 hb, ← mul_assoc, core_arithmetic_le_lem_1704, ← Matrix.one_mul E', ← i, matrix_eq_lem_2252, matrix_eq_lem_2252, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), linear_recurrence_eq_lem_836, Matrix.mul_assoc _ (mvpolyPolyDef_574 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, matrix_eq_lem_114 _ F, ← Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), cm, Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), ← matrix_linear_eq_lem_662, matrix_eq_lem_114 ε'⁻¹, matrix_eq_lem_114 _ ε₀]
  simp only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one]

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
