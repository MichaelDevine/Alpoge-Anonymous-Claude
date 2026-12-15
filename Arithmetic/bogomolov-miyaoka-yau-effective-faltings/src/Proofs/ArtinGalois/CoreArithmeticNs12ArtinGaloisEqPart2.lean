import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1304

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}

theorem artin_galois_eq_lem_1302 (hM : CoreArithmeticNs2878 b M) (β : S.CoreArithmeticNs3758) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 h1.2.1]
  intro h0
  rw [h0, Place.artin_galois_eq_zero_lem_4] at h2
  exact zero_ne_one h2

theorem core_arithmetic_ne_zero_lem_678 (hM : CoreArithmeticNs2878 b M) (β : S.CoreArithmeticNs3758) : M.par β ≠ 0 := by
  intro h0
  have h := artin_galois_eq_lem_1302 hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem artin_galois_eq_lem_6090 (hM : CoreArithmeticNs2878 b M) {β : S.CoreArithmeticNs3758} {c : Ω}
    (hc : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c) :
    M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) = b c := by
  have e1 := congrArg (M.v (S.matrix_linear_eq_lem_3368 β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.toCoreArithmeticNs1792.ext, artin_galois_eq_lem_1302 hM (S.matrix_linear_eq_lem_3368 β), mul_one] at e1
  rw [map_mul, hM.toCoreArithmeticNs1792.ext, artin_galois_eq_lem_1302 hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem artin_galois_ne_zero_lem_14 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : x = y :=
  le_antisymm ((log_iff_lem_6 hy hx).mp h.ge) ((log_iff_lem_6 hx hy).mp h.le)

theorem coreArithmeticDef_22 (hM : CoreArithmeticNs2878 b M) (s : S.ι → Ω) (k : S.CoreArithmeticNs3758 → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.convexMeasureDef_14, matrixLinearDef_900 (b (s (S.matrix_linear_eq_lem_3368 β).1)) - matrixLinearDef_900 (b (s β.1)) = k β * M.mvpolyPolySuppDef β)
    {β : S.CoreArithmeticNs3758} (hβ : β ∈ S.convexMeasureDef_14) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c) :
    k (S.matrix_linear_eq_lem_3368 β) = -k β ∧ b (s (S.matrix_linear_eq_lem_3368 β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := artin_galois_eq_lem_6090 hM hc
  have polynomial_rings_eq_lem_496 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have val_fld_1682 : M.mvpolyPolySuppDef β = matrixLinearDef_900 (b c) := by unfold ComplexAnalyticNs64.mvpolyPolySuppDef; rw [e1]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : M.mvpolyPolySuppDef (S.matrix_linear_eq_lem_3368 β) = matrixLinearDef_900 (b c) := by unfold ComplexAnalyticNs64.mvpolyPolySuppDef; rw [S.prop_fld_1118, e2]
  have hpos : 0 < matrixLinearDef_900 (b c) := (log_iff_lem_10 polynomial_rings_eq_lem_496).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.matrix_linear_eq_lem_3368 β) (S.artin_galois_ne_zero_lem_92.mpr hβ)
  rw [S.prop_fld_1118, polynomial_rings_mem_of_mvpoly_poly_lem_170] at h2
  rw [val_fld_1682] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.matrix_linear_eq_lem_3368 β) + k β : ℤ) : ℝ) * matrixLinearDef_900 (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.matrix_linear_eq_lem_3368 β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.matrix_linear_eq_lem_3368 β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.matrix_linear_eq_lem_3368 β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine artin_galois_ne_zero_lem_14 hj (mul_ne_zero hi (zpow_ne_zero _ polynomial_rings_eq_lem_496)) ?_
    rw [artin_galois_le_lem_1172 hi (zpow_ne_zero _ polynomial_rings_eq_lem_496), log_iff_lem_4]
    linarith

theorem artin_galois_eq_lem_3182 (Kv : M.toCoreArithmeticNs3360.ArtinGaloisNs206 b) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.idealIdealDef Ω β (a ^ n) = n * M.idealIdealDef Ω β a := by
  have h1 : M.idealIdealDef Ω β 1 = 0 := by simpa using Kv.combinatorics_graph_lt_lem_382 β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.idealIdealDef Ω β (a ^ m) = m * M.idealIdealDef Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.matrix_eq_lem_2122 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.matrix_eq_lem_2122 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section CoreArithmeticNs3794

variable {s : S.ι → Ω} {k : S.CoreArithmeticNs3758 → ℤ} {G : S.CoreArithmeticNs3758 → F}

theorem polynomial_rings_ne_zero_lem_268 (hM : CoreArithmeticNs2878 b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) (β : S.CoreArithmeticNs3758) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (core_arithmetic_ne_zero_lem_678 hM β)
  · exact one_ne_zero

theorem artin_galois_eq_lem_5410 (hM : CoreArithmeticNs2878 b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) (β : S.CoreArithmeticNs3758) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834]
  split_ifs
  · rw [map_zpow₀, artin_galois_eq_lem_1302 hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem artin_galois_eq_zero_lem_314 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs2878 b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) {x : Place Ω F}
    {β : S.CoreArithmeticNs3758} (hx : M.Over x β) : x.nat_deg_exists_lem (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.matrix_linear_eq_lem_3368 β)).1.1 x (M.core_arithmetic_iff_lem_572.mpr hx)
    rw [x.matrix_linear_iff_lem_570 (core_arithmetic_ne_zero_lem_678 hM β)] at g1
    rw [x.matrix_linear_iff_lem_570 (core_arithmetic_ne_zero_lem_678 hM (S.matrix_linear_eq_lem_3368 β))] at g2
    have e := congrArg x.nat_deg_exists_lem hc
    rw [hC.val_eq_lem_308 Ω F x _ _ (core_arithmetic_ne_zero_lem_678 hM _) (core_arithmetic_ne_zero_lem_678 hM _), hC.val_fld_270 Ω F x c hc0] at e
    rw [x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (core_arithmetic_ne_zero_lem_678 hM β)]
    have h0 : x.nat_deg_exists_lem (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308

theorem matrix_linear_eq_zero_lem_436 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs2878 b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.convexMeasureDef_14, matrixLinearDef_900 (b (s (S.matrix_linear_eq_lem_3368 β).1)) - matrixLinearDef_900 (b (s β.1)) = k β * M.mvpolyPolySuppDef β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) (β : S.CoreArithmeticNs3758) :
    G (S.matrix_linear_eq_lem_3368 β) / G β ∈ M.CoreArithmeticNs16 β := by
  by_cases hβ : β ∈ S.convexMeasureDef_14
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨h_step_hyp_49120, hbs⟩ := coreArithmeticDef_22 hM s k hs hk hβ hc0 hc1 hc
    have hp := core_arithmetic_ne_zero_lem_678 hM β
    have hq : M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.matrix_linear_eq_lem_3368 β) / G β = algebraMap Ω F (s (S.matrix_linear_eq_lem_3368 β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.matrix_linear_eq_lem_3368 β), hG β, ite_eq_left (S.artin_galois_ne_zero_lem_92.mpr hβ), ite_eq_left hβ, h_step_hyp_49120, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β (le_of_eq ?_)
    have polynomial_rings_eq_lem_496 : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ polynomial_rings_eq_lem_496), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.core_arithmetic_iff_lem_156.mp hβ
    rw [ho, div_self (polynomial_rings_ne_zero_lem_268 hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β (by rw [map_one])

theorem artin_galois_mem_lem_354 (hM : CoreArithmeticNs2878 b M) (Kv : M.toCoreArithmeticNs3360.ArtinGaloisNs206 b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) (β : S.CoreArithmeticNs3758) :
    M.idealIdealDef Ω β (G β) = if β ∈ S.convexMeasureDef_14 then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.matrix_eq_lem_2122 β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (core_arithmetic_ne_zero_lem_678 hM β)),
      Kv.combinatorics_graph_lt_lem_382 β _ (hs _), zero_add, artin_galois_eq_lem_3182 Kv β (core_arithmetic_ne_zero_lem_678 hM β)]
    have h1 : M.idealIdealDef Ω β (M.par β) = 1 := by
      rw [Kv.matrix_linear_eq_of_ideal_lem_72 β (M.par β) 1 (by rw [one_smul]; exact artin_galois_eq_lem_1302 hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.combinatorics_graph_lt_lem_382 β _ (hs _)]

theorem sum_mem_lem_1070 (hM : CoreArithmeticNs2878 b M) (Kv : M.toCoreArithmeticNs3360.ArtinGaloisNs206 b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) (i : S.ι) :
    artinGaloisDef_464 M G i = -∑ β ∈ S.convexMeasureDef_14 with β.1 = i, k β := by
  set T := S.convexMeasureDef_14.filter (fun β : S.CoreArithmeticNs3758 => β.1 = i) with hT
  have hf : ∀ P, -M.idealIdealDef Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 then k ⟨i, P⟩ else 0) := fun P => by
    rw [artin_galois_mem_lem_354 hM Kv hs hG]
  have hsub : Function.support (fun P => -M.idealIdealDef Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => Place L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.idealIdealDef Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => Place L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have core_arithmetic_eq_lem_15176 : ∀ P, artinGaloisDef_404 M G i P = -(if (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 then k ⟨i, P⟩ else 0) :=
    fun P => by unfold artinGaloisDef_404; rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hfin, hf]
  have hsupp : (artinGaloisDef_404 M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => Place L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, core_arithmetic_eq_lem_15176, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => Place L (S.K j)) i)
        sigma_mk_injective.injOn,
      artinGaloisDef_404 M G i P = (fun β : S.CoreArithmeticNs3758 => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [core_arithmetic_eq_lem_15176, ite_eq_left hP.1]
  unfold artinGaloisDef_464 SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.CoreArithmeticNs3758 => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem artin_galois_eq_lem_8812 (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs2878 b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.convexMeasureDef_14 then M.par β ^ k β else 1) (i : S.ι) :
    artinGaloisDef_732 M G i = b (s i) := by
  have := hC.val_fld_5518 L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => artin_galois_eq_lem_5410 hM hG ⟨i, P⟩
  unfold artinGaloisDef_732
  simp only [h]
  exact ciSup_const

end CoreArithmeticNs3794

end ArtinGaloisNs1304

theorem ArtinGaloisNs1304 : CombinatoricsGraphValNs := by
  intro matrix_linear_eq_lem_7804 _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have Kv := matrix_linear_eq_lem_7804.artin_galois_prop_lem_12 hB hM
  have hz : ∀ x : Place Ω F, -x.nat_deg_exists_lem (G (M.sp x)) = 0 := fun x => by
    rw [ArtinGaloisNs1304.artin_galois_eq_zero_lem_314 hC hM hs hG (M.core_arithmetic_iff_lem_880 x), neg_zero]
  refine ⟨⟨ArtinGaloisNs1304.polynomial_rings_ne_zero_lem_268 hM hs hG, ArtinGaloisNs1304.matrix_linear_eq_zero_lem_436 hC hM hs hk hG,
    fun i P P' => (ArtinGaloisNs1304.artin_galois_eq_lem_5410 hM hG ⟨i, P⟩).trans (ArtinGaloisNs1304.artin_galois_eq_lem_5410 hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (ArtinGaloisNs1304.artin_galois_eq_zero_lem_314 hC hM hs hG (M.core_arithmetic_iff_lem_880 x))⟩,
    ?_, fun i => ⟨ArtinGaloisNs1304.artin_galois_eq_lem_8812 hC hM hG i, ArtinGaloisNs1304.sum_mem_lem_1070 hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : Place Ω F => -x.nat_deg_exists_lem (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold log_height_le_lem_26
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ hfin, hz]
  simp

end Arithmetic2.Parshin.CoreArithmeticNs12
