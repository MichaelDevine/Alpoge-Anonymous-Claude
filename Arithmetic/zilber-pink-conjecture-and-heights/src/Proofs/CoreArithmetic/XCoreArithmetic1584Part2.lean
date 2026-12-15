import Proofs.CoreArithmetic.XCoreArithmetic1584
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.XCoreArithmeticNs2774
import Proofs.CoreArithmetic.XCoreArithmeticEqPart5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L M N d : ℕ} {r : PolynomialRingsNs1660 e.toLoc} {𝔞 : MatrixLinearNs2008 r N} {P P' Q Q' : ArtinGaloisNs1088 e}
namespace CoreArithmeticNs2774
open PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1742
variable (κ : CoreArithmeticNs2774 e)
include κ
theorem core_arithmetic_prop_lem_1584 (core_arithmetic_eq_lem_1400 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred36 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (core_arithmetic_eq_lem_15832 : IdealStruct8 e) (core_arithmetic_eq_lem_10620 : ArtinGaloisNs1148 e) (core_arithmetic_eq_lem_18448 : IsCoreArithmeticExistsPred300 e) (f : MatrixLinearNs718 P 𝔞.h 𝔞.b)
    {a a' : ComplexAnalyticNs64 e.w 𝒞 e.s 3} {x x'} (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) : MatrixLinearNs718 Q (e.mvpolyPolyMvpolyDef_246 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.core_arithmetic_mem_lem_1290 core_arithmetic_eq_lem_1400 f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, h_eq_hyp_7248, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.matrix_linear_exists_lem_470 r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.ArtinGaloisNs2444 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (matrix_linear_iff_lem_1092.1 F).1
  have A' := (matrix_linear_iff_lem_1092.1 F').1
  have wf := κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := core_arithmetic_eq_lem_18448 _ α _ _ hk (core_arithmetic_mem_lem_1208 (L := 1) hk c (matrix_mem_lem_130 m' (coprime_exists_lem_14 κ.core_arithmetic_eq_lem_106 m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.val_fld_2590.sum_eq_lem_2258 _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := core_arithmetic_eq_lem_17118 (core_arithmetic_mem_lem_738 (κ.core_arithmetic_eq_lem_6600 core_arithmetic_eq_lem_15832 b).1 (r.φ₁ ^ N)) (matrix_abs_eq_lem_40 (φ := r.φ₁) (κ.core_arithmetic_eq_lem_6600 core_arithmetic_eq_lem_15832 b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := κ.core_arithmetic_mem_of_ideal_lem_2 core_arithmetic_eq_lem_15832 (polynomial_rings_prop_lem_392 A _) (polynomial_rings_prop_lem_392 A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, artinGaloisDef_346, w₃⟩ := matrix_linear_exists_lem_968 κ.core_arithmetic_eq_lem_106 t₃ m
      obtain ⟨g, coreArithmeticDef_2634, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 _ _ a ha c₃ t₃.1 _ _ _ _ _ _ h_eq_hyp_7248 artinGaloisDef_346
      exact κ.core_arithmetic_mem_lem_816 j (combinatorics_graph_mem_lem_60 e.K.subtype IsCoreArithmeticEqPred2 (fun _ _ => trivial) wf.2.1.1) ((matrix_linear_eq_of_ideal_lem h_eq_hyp_7248 ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (nat_deg_eq_lem _ _ _) ▸ mul_mem (combinatorics_graph_mem_lem_60 e.K.subtype IsCoreArithmeticEqPred2 (fun _ _ => trivial) u) coreArithmeticDef_2634))
  obtain ⟨IsAbsLePred194, abelianHeightsDef_244⟩ := κ.core_arithmetic_dvd_lem_104 ha' R.pd n ty
  have h_eq_hyp_8108 : (Y.map ev).map e.w.V.subtype ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := κ.core_arithmetic_mem_of_ideal_lem_2 core_arithmetic_eq_lem_15832 (polynomial_rings_prop_lem_392 IsAbsLePred194 _) (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_854 ev)
    (fun s s' => map_sub ev _ _ ▸ ideal_le_lem_20 ev (R.ev t ev v).1 (abelianHeightsDef_244 s s') : ∀ s s', ev (Y s s') - ev ((1 : CoreArithmeticNs1920 _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := matrix_linear_eq_of_ideal_lem o q
  simp only [Matrix.map_mul] at q
  rw [show (((abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have h_eq_hyp_3154 := κ.core_arithmetic_mem_of_ideal_lem_2 core_arithmetic_eq_lem_15832 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 A') (e.ι.comp constantCoeff)) (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 A') (ev.comp i)) (fun _ _ => witt_subspace_eq_lem_3536 (R.ev t ev v).2.2 _)
    (κ.core_arithmetic_mem_lem_758 j m₃ (κ.core_arithmetic_mem_lem_758 j m₄ (κ.core_arithmetic_mem_lem_816 j h_eq_hyp_8108 (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, mvpoly_poly_le_of_submodule_lem, A₀, B₀, G₁, fb, cm⟩ := matrix_linear_prop_lem_2404 F' constantCoeff (core_arithmetic_eq_lem_21494 r)
  have h_eq_hyp_5618 := combinatorics_graph_mem_lem_60 e.W.subtype (κ.absDef_436 (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.core_arithmetic_mem_lem_816 (.id _) (h := k'.map constantCoeff)
    (core_arithmetic_eq_lem_10620 _ (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 A') constantCoeff).1 h_eq_hyp_3154) (by rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 A'), nonsing_inv_mul _ (det_eq_of_matrix_lem_126 A₀)]; exact one_mem _))
  have wf := matrix_abs_eq_lem_44 b wf.2.2 N
  exact ⟨_, h_eq_hyp_5618, IsCoreArithmeticEqPred1214 B₀ _, mul_mem wf.1 (artinGaloisDef_1138 h_eq_hyp_5618), a', _, ⟨ha', ⟨W'.elim fun _ h => polynomial_rings_eq_of_inj_lem_26 h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, mvpoly_poly_le_of_submodule_lem, fb,
    core_arithmetic_eq_lem_10190 wf.2.2 (core_arithmetic_eq_lem_13710 r _ N ▸ cm)⟩
theorem core_arithmetic_eq_lem_1028 (h : 𝔞.ArtinGaloisNs1958 M P Q) {k} (m : k ∈ matrix_linear_exists_lem_1216 D p (3 * M ^ 2)) : 𝔞.ArtinGaloisNs1958 M P (Q.core_arithmetic_eq_lem_134 k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, schemes_curves_eq_lem_1472 t k, κ.core_arithmetic_eq_lem_10746 w m⟩
variable (exs : IsCoreArithmeticEqPred1524 (rfl : IsCoprimeExistsPred = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (f : MatrixLinearNs718 P 𝔞.h 𝔞.b) (m : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (c : M.Coprime p)
include exs f m c
theorem artin_galois_exists_lem_962 : ∃ Q : ArtinGaloisNs1088 e, Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ 𝔞.ArtinGaloisNs1958 M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.val_fld_2590.cover _ _ (c.pow_left 2) (core_arithmetic_eq_lem_22374 f).1
  obtain ⟨x, -, rfl, -⟩ := κ.core_arithmetic_exists_of_coprime_lem_6 f (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.mvpolyPolyIdealDef_138 N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ matrix_linear_exists_lem_1216 D p 3)
include m'
theorem ideal_prime_eq_zero_lem (c' : d.Coprime p) (h : 𝔞.ArtinGaloisNs1958 (M * d) P Q) {α α' θ} (k : ArtinGaloisNs3002 D D d α) (k' : ArtinGaloisNs3002 D D d α') (n : P'.a ∈ matrix_linear_exists_lem_1216 D p 3)
    (n' : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3) (u : P'.y = mvpoly_poly_eq_lem_4 α P.y ∧ P'.a = matrix_linear_prop_lem_860 p α * P.a * θ ∧ P'.E * coeff_deg_sum_mem_lem α = P.E)
    (v : Q'.y = mvpoly_poly_eq_lem_4 α' Q.y ∧ Q'.a = matrix_linear_prop_lem_860 p α' * Q.a * θ ∧ Q'.E * coeff_deg_sum_mem_lem α' = Q.E) : 𝔞.ArtinGaloisNs1958 M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.val_fld_2590.cover _ _ cp (e.IsMvpolyPolyCardExistsPred10 _ _ _ k (core_arithmetic_eq_lem_22374 f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.val_fld_2590.cover _ _ cp (e.IsMvpolyPolyCardExistsPred10 _ _ _ k' (core_arithmetic_eq_lem_14036 h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := matrix_linear_exists_of_coprime_lem_4 (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((core_arithmetic_eq_lem_22374 f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := matrix_linear_exists_of_coprime_lem_4 (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((core_arithmetic_eq_lem_14036 h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.core_arithmetic_exists_of_coprime_lem_16 exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.core_arithmetic_prop_of_coprime_lem_4 t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem core_arithmetic_eq_lem_23122 {M₀} (l : M₀ ∣ M) (h : 𝔞.ArtinGaloisNs1958 M P Q) : 𝔞.ArtinGaloisNs1958 M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : ArtinGaloisNs3002 D D d 1 := matrix_iff_lem_14 (artin_galois_eq_lem_4242 c.coprime_mul_left)
  exact κ.ideal_prime_eq_zero_lem (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' core_arithmetic_eq_lem_21584 core_arithmetic_eq_lem_21584
theorem core_arithmetic_exists_lem_1074 (h : 𝔞.ArtinGaloisNs1958 M P Q) : ∃ a a' x x', 𝔞.CoreArithmeticNs24 (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.val_fld_2590.cover _ _ (c.pow_left 2) (core_arithmetic_eq_lem_22374 f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.val_fld_2590.cover _ _ (c.pow_left 2) (core_arithmetic_eq_lem_14036 h).1
  obtain ⟨x, x', -, -, t⟩ := κ.core_arithmetic_exists_of_coprime_lem_16 exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem core_arithmetic_prop_lem_2310 (h : 𝔞.ArtinGaloisNs1958 M P Q) (n : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3) (h' : 𝔞.ArtinGaloisNs1958 M P Q') {γ} (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (y : Q'.y = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) Q.y) :
    IsNormLePred52 M (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.core_arithmetic_exists_lem_1074 exs f m c m' h
  obtain ⟨_, o⟩ := (core_arithmetic_exists_lem_1228 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.val_fld_2590.cover _ _ (c.pow_left 2) (core_arithmetic_eq_lem_14036 h').1
  obtain ⟨_, z, q, -, t⟩ := κ.core_arithmetic_exists_of_coprime_lem_16 exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.core_arithmetic_exists_lem_616 (c.pow_left 2) s (core_arithmetic_eq_lem_12256 q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := schemes_curves_prop_lem_1308 κ.core_arithmetic_eq_lem_106 t m' (matrix_mem_lem_130 n (matrix_linear_mem_lem_2758 mk (dvd_mul_right _ _)))
  have := ncard_supp_eq_zero_of_lin_indep_lem κ.core_arithmetic_eq_lem_106 (core_arithmetic_eq_lem_14036 h).1 (mul_mem (inv_mem u) v) (by
    rw [core_arithmetic_eq_lem_18252, core_arithmetic_eq_lem_9512, ← y', ← core_arithmetic_eq_lem_376]; exact (matrix_linear_lt_lem_48 (matrix_linear_mem_lem_924 u)).symm.trans (congrArg _ y.symm))
  rw [core_arithmetic_eq_lem_18252, ← core_arithmetic_eq_lem_376] at this
  rw [matrix_linear_iff_lem_722 κ.core_arithmetic_eq_lem_106 (matrix_mem_lem_130 (matrix_linear_mem_lem_112 u) m') n, right_inv_eq_right_inv (core_arithmetic_eq_lem_21856 (matrix_linear_mem_lem_924 u)) this, ← w, ArtinGaloisNs1088.core_arithmetic_eq_lem_134, ← mul_assoc, core_arithmetic_mem_lem_1310 κ.core_arithmetic_eq_lem_106 n.1, one_mul]
  exact matrix_linear_mem_lem_2758 mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem polynomial_rings_eq_lem_92 (h : 𝔞.ArtinGaloisNs1958 1 P Q) (n : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3) (h' : 𝔞.ArtinGaloisNs1958 1 P Q') : ∃ k ∈ matrix_linear_exists_lem_1216 D p 3, Eq Q (Q'.core_arithmetic_eq_lem_134 k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.core_arithmetic_exists_lem_1074 exs f m c m' h
  obtain ⟨_, o⟩ := (core_arithmetic_exists_lem_1228 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.val_fld_2590.cover _ _ (c.pow_left 2) (core_arithmetic_eq_lem_14036 h').1
  obtain ⟨_, z, q, -, t⟩ := κ.core_arithmetic_exists_of_coprime_lem_16 exs c f h' m n s.1 hb o o'
  obtain rfl := core_arithmetic_eq_lem_12256 q
  obtain ⟨k, mk, t⟩ := κ.core_arithmetic_exists_lem_616 (c.pow_left 2) s t
  exact ⟨k, matrix_linear_mem_lem_2758 mk (dvd_mul_right _ _), t⟩
omit m'
theorem sum_eq_lem_2308 : ∃ Q : ArtinGaloisNs1088 e, Q.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.ArtinGaloisNs1958 M P Q := by
  obtain ⟨Q, m', h⟩ := κ.artin_galois_exists_lem_962 exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ matrix_linear_exists_lem_1216 D p 3, 𝔞.ArtinGaloisNs1958 M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.artin_galois_exists_lem_962 exs f m c
    obtain ⟨k, mk, t⟩ := κ.polynomial_rings_eq_lem_92 exs f m n (κ.core_arithmetic_eq_lem_23122 exs f m c n (one_dvd M) h') m' h
    exact ⟨_, matrix_mem_lem_130 m' mk, core_arithmetic_eq_lem_7456 h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 := matrix_eq_lem_350
  obtain ⟨a, ha⟩ := K.convexMeasureDef_2 combinatorics_graph_prop_lem_2 u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, convex_measure_eq_lem_3208, one_mul] using κ.core_arithmetic_prop_lem_2310 exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.core_arithmetic_eq_lem_23122 exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, matrix_linear_ne_zero_lem_240])
  have i := coprime_exists_lem_14 κ.core_arithmetic_eq_lem_106 m
  have n := matrix_mem_lem_130 (core_arithmetic_mem_of_coprime_lem_6 κ.core_arithmetic_eq_lem_106 (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.core_arithmetic_exists_lem_1074 exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := core_arithmetic_ne_zero_lem_418 (fun z => r.core_arithmetic_dvd_lem_44.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, norm_le_lem_270.2 fun q => ((norm_le_lem_270.1 t q).mono (ideal_dvd_lem_2 q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((norm_le_lem_270.1 (ha M (artin_galois_eq_lem_4242 c) c) q).matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_mem_lem_518 (mu M c)) (core_arithmetic_mem_lem_518 i)),
      core_arithmetic_mem_lem_1208 k t (matrix_mem_lem_130 (mu M c) i)⟩) m
  rw [mul_assoc, core_arithmetic_mem_lem_1310 κ.core_arithmetic_eq_lem_106 m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (matrix_linear_eq_lem_12938 κ.core_arithmetic_eq_lem_106).mul_left (c.pow_left 2)
  have := κ.core_arithmetic_eq_lem_1028 (κ.core_arithmetic_eq_lem_23122 exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((matrix_linear_iff_lem_722 κ.core_arithmetic_eq_lem_106 n (mu _ c')).1 (norm_le_lem_270.2 fun q => (norm_le_lem_270.1 (ha _ (artin_galois_eq_lem_4242 c') c') q).symm))
  rwa [ArtinGaloisNs1088.core_arithmetic_eq_lem_134, ← mul_assoc, core_arithmetic_mem_lem_406 κ.core_arithmetic_eq_lem_106 (mu _ c').1, one_mul] at this
omit m
theorem tow (core_arithmetic_eq_lem_1400 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred36 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (core_arithmetic_eq_lem_15832 : IdealStruct8 e) (core_arithmetic_eq_lem_10620 : ArtinGaloisNs1148 e) (core_arithmetic_eq_lem_18448 : IsCoreArithmeticExistsPred300 e) :
    (∃ Q, 𝔞.AbelianHeightsNs16 P Q) ∧ ∀ Q Q', 𝔞.AbelianHeightsNs16 P Q → 𝔞.AbelianHeightsNs16 P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := core_arithmetic_exists_lem_1330 f
  have f' := convex_measure_eq_of_zmod_lem_38 t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.sum_eq_lem_2308 exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.core_arithmetic_exists_lem_1074 exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.core_arithmetic_prop_lem_1584 core_arithmetic_eq_lem_1400 core_arithmetic_eq_lem_15832 core_arithmetic_eq_lem_10620 core_arithmetic_eq_lem_18448 f' (a := a) (a' := a') s, fun M c => core_arithmetic_eq_lem_7456 (h M c) (schemes_curves_eq_lem_1018 t) eq_refl⟩
  obtain ⟨T, u, n⟩ := core_arithmetic_exists_lem_1330 s.2.1
  obtain ⟨T', u', n'⟩ := core_arithmetic_exists_lem_1330 s'.2.1
  obtain ⟨k, mk, v⟩ := κ.polynomial_rings_eq_lem_92 exs f' m n (core_arithmetic_eq_lem_7456 (s.2.2 1 c) t u) n' (core_arithmetic_eq_lem_7456 (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := schemes_curves_prop_lem_1308 κ.core_arithmetic_eq_lem_106 v n (matrix_mem_lem_130 n' mk)
  exact schemes_curves_eq_lem_24 u (schemes_curves_eq_lem_24 (matrix_linear_eq_lem_358 (Q := T') g ⟨y, (matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 κ.core_arithmetic_eq_lem_106 fun M l => κ.core_arithmetic_prop_lem_2310 exs f' m l.2.2 n (core_arithmetic_eq_lem_7456 (s.2.2 M l.2.2) t u) n'
    (core_arithmetic_eq_lem_7456 (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (schemes_curves_eq_lem_1018 u'))
omit f
theorem core_arithmetic_prop_of_coprime_lem_6 (red : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred260 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred36 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (gi : e.IsAbsExistsPred234 ⊆ MatrixLinearNs806 D p)
    (sum_exists_of_lin_indep_lem : ∀ a ∈ MatrixLinearNs806 D p, ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ (matrix_linear_prop_lem_860 p α)⁻¹ * a ∈ matrix_linear_exists_lem_1216 D p 3) (s : 𝔞.AbelianHeightsNs16 P Q) {θ} (u : θ ∈ e.IsAbsExistsPred234) :
    𝔞.AbelianHeightsNs16 (P.core_arithmetic_eq_lem_134 θ) (Q.core_arithmetic_eq_lem_134 θ) := ⟨κ.core_arithmetic_eq_lem_22444 red core_arithmetic_eq_lem_1400 s.1 u, κ.core_arithmetic_eq_lem_22444 red core_arithmetic_eq_lem_1400 s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := core_arithmetic_exists_lem_1330 s.1
  obtain ⟨Q', t', m'⟩ := core_arithmetic_exists_lem_1330 s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := sum_exists_of_lin_indep_lem _ (core_arithmetic_mem_lem_1212 m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := sum_exists_of_lin_indep_lem _ (core_arithmetic_mem_lem_1212 m'.1 (gi u))
  rw [norm_lt_lem_98 k] at n
  rw [norm_lt_lem_98 k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := matrix_linear_eq_lem_7518 (core_arithmetic_eq_lem_25606 k) k'.1
  have l' := mul_comm d' d ▸ matrix_linear_eq_lem_7518 (core_arithmetic_eq_lem_25606 k') k.1
  exact core_arithmetic_eq_lem_7456 (κ.ideal_prime_eq_zero_lem (P' := matrix_linear_eq_lem_120 _ (P'.core_arithmetic_eq_lem_134 θ)) (Q' := matrix_linear_eq_lem_120 _ (Q'.core_arithmetic_eq_lem_134 θ)) exs (convex_measure_eq_of_zmod_lem_38 t s.1) m c m' c₃ (core_arithmetic_eq_lem_7456 (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, matrix_coprime_eq_lem_2 l⟩ ⟨rfl, (mul_assoc _ _ _).symm, matrix_coprime_eq_lem_2 l'⟩)
    (schemes_curves_eq_lem_1018 (schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1472 t θ) (core_arithmetic_iff_lem_804 l c₃))) (schemes_curves_eq_lem_1018 (schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1472 t' θ) (core_arithmetic_iff_lem_804 l' c₃)))⟩
end CoreArithmeticNs2774
theorem core_arithmetic_eq_lem_12356 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 10)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e => IsInjAbsLePred4 e → CoreArithmeticNs2774 e) (exs : IsCoprimeExistsPred) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (core_arithmetic_eq_lem_15832 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) IdealStruct8) (core_arithmetic_eq_lem_10620 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) ArtinGaloisNs1148) (core_arithmetic_eq_lem_18448 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 7)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) IsCoreArithmeticExistsPred300) : IsCoreArithmeticExistsPred240 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2820.up (
  (k.core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 exs (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_1400 (core_arithmetic_eq_lem_15832.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_10620.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_18448))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ mvpolyPolyIdealDef_138 _ _ _ f => (κ mvpolyPolyIdealDef_138).tow a f b c d g)
theorem core_arithmetic_eq_lem_15064 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 10)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e => IsInjAbsLePred4 e → CoreArithmeticNs2774 e) (exs : IsCoprimeExistsPred) (red : IsCoreArithmeticExistsPred260) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (grp : IsPrimeCoprimeAbsExistsPred2) : IsCoreArithmeticExistsPred246 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2820.up (
  (k.core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 exs (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 red (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_1400 (core_arithmetic_exists_of_prime_lem_8 grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ mvpolyPolyIdealDef_138 _ _ _ _ s =>
    ⟨fun _ => (κ mvpolyPolyIdealDef_138).core_arithmetic_prop_of_coprime_lem_6 a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => core_arithmetic_eq_lem_1452 (κ mvpolyPolyIdealDef_138).toWittSubspaceNs754 c s⟩)
end PureShimura.CoreArithmeticNs1734.X
