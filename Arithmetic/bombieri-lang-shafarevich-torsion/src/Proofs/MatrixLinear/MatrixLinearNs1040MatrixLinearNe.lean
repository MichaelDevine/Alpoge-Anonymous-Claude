import Proofs.MatrixLinear.MatrixLinearNs1040MatrixLinearNs708
import Proofs.MatrixLinear.MatrixLinearNs1040LocalRingIdeal32
import Proofs.MatrixLinear.MatrixLinearNs1040LinIndepExists

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ArtinGaloisNs80 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem matrix_linear_ne_zero_of_ideal_prime_lem {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem submodule_eq_lem_100 (D : CoreArithmeticNs244 Y₀ Y g d b₀) :
    submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ 0 = Submodule.span (Y.artin_galois_eq_lem_7100 0) (Set.range D.ν) := by
  rw [D.prop_fld_1682 0]
  simp [Y.x_zero]

theorem submodule_eq_lem_114 (D : CoreArithmeticNs244 Y₀ Y g d b₀) :
    formsOn Y₀ Y g d b₀ 0 = Submodule.span (Y.artin_galois_eq_lem_7100 0) (Set.range D.ω) := by
  rw [D.prop_fld_1230 0]
  simp [Y.x_zero]

theorem ideal_prime_exists_lem_16 [CharZero k] (hS : MatrixLinearNs708 Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 0)) (v : Module.Basis (Fin (n + 1)) K (SchemesCurvesStruct252 k K)),
      (∀ m, ∃ t : Y.artin_galois_eq_lem_7100 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.localRing 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.artin_galois_eq_lem_7100 0)
  obtain ⟨z, a, l, hloc⟩ := hS.mvpoly_poly_exists_of_ideal_prime_lem_4 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    matrix_linear_exists_lem_1378 hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem sum_eq_lem_1392 [CharZero k] (hS : MatrixLinearNs708 Y₀ Y g d n b₀)
    (D : CoreArithmeticNs244 Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := ideal_prime_exists_lem_16 hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [submodule_eq_lem_100 D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.artin_galois_eq_lem_7100 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (matrix_linear_ne_zero_of_ideal_prime_lem ht), one_smul] at h2
  have hE : ((E, 0) : SchemesCurvesStruct252 k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem matrix_linear_eq_zero_lem_1248 [CharZero k] (hS : MatrixLinearNs708 Y₀ Y g d n b₀) (D : CoreArithmeticNs244 Y₀ Y g d b₀)
    (w : SchemesCurvesStruct252 k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := ideal_prime_exists_lem_16 hS
  have hden : ∀ i m, ∃ s : Y.artin_galois_eq_lem_7100 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.artin_galois_eq_lem_7100 0 :=
    fun i m => hreg _ (by rw [submodule_eq_lem_100 D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ h_step_hyp_47972 using hden
  have det_exists_lem_30 : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (SchemesCurvesStruct252 k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.artin_galois_eq_lem_7100 0 := ∏ i, σ i m
  have h_ideal_hyp_96 : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.artin_galois_eq_lem_7100 0).val _ _
  have hφ : (S : K) • v.coord m ∈ formsOn Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.artin_galois_eq_lem_7100 0
    intro w' hw'
    rw [submodule_eq_lem_100 D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.artin_galois_eq_lem_7100 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (h_step_hyp_47972 i m)
  have h_step_hyp_18098 : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.artin_galois_eq_lem_7100 0) K _ (by rw [← submodule_eq_lem_114 D]; exact hφ)
  have h0 := det_exists_lem_30 h_step_hyp_18098
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (matrix_linear_ne_zero_of_ideal_prime_lem h_ideal_hyp_96)

theorem matrix_linear_exists_of_lin_indep_lem_8 [CharZero k] (hS : MatrixLinearNs708 Y₀ Y g d n b₀) (D : CoreArithmeticNs244 Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, mvpolyPolyMvpolyDef (schemesCurvesDef_146 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : SchemesCurvesStruct252 k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact matrix_linear_eq_zero_lem_1248 hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (IsLinIndepExistsPred10 E) := by
    have h_eq_hyp_9734 :
        (fun j => ((E j, 0) : SchemesCurvesStruct252 k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold IsLinIndepExistsPred10
    rw [linearIndependent_finCons]
    refine ⟨h_eq_hyp_9734 ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : SchemesCurvesStruct252 k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : schemesCurvesDef_146 (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ IsLinIndepExistsPred10 E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [schemesCurvesDef_146, IsLinIndepExistsPred10, L]
  rw [hB]
  exact matrix_linear_ne_zero_of_lin_indep_lem_8 _ (hrows.map' L hL)

theorem val_eq_of_prime_lem_38 {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.artin_galois_eq_lem_7100 b₁ ≤ Y.artin_galois_eq_lem_7100 b)
    (hch : ∀ w ∈ Y.artin_galois_eq_lem_7100 b, w ∈ O) (h_mem_hyp_2008 : ∀ w ∈ Y.localRing b q, w ∈ O)
    (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₁ b q z a l) (hoff : OffBoundary g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have h_mem_hyp_2608 : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (submodule_abs_mem_lem_46 Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) h_mem_hyp_2608
  have hz : ∀ i, z i ∈ O := fun i => h_mem_hyp_2008 _ (hloc.1 i).1
  have nat_deg_lt_fld_2 : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := h_mem_hyp_2008 _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have h_prod_mem_hyp_4 : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 h_prod_mem_hyp_4)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) nat_deg_lt_fld_2, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem matrix_linear_mem_of_val_lem_12 (D : CoreArithmeticNs244 Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.artin_galois_eq_lem_7100 b, w ∈ O) {w : SchemesCurvesStruct252 k K} {t : Y.artin_galois_eq_lem_7100 b}
    (ht : O.valuation (t : K) = 1) (h_step_hyp_57022 : (t : K) • w ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ formsOn Y₀ Y g d b₀ b := by
    rw [D.prop_fld_1230 b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.artin_galois_eq_lem_7100 b :=
    (show ∀ w' ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.artin_galois_eq_lem_7100 b from hω)
      _ h_step_hyp_57022
  rw [map_smul, smul_eq_mul] at h1
  have matrix_linear_exists_lem_1318 : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ matrix_linear_exists_lem_1318 (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem matrix_linear_eq_lem_1170 [CharZero k] (hS : MatrixLinearNs708 Y₀ Y g d n b₀) (D : CoreArithmeticNs244 Y₀ Y g d b₀) :
    IsMvpolyPolyPropPred116 Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => matrix_linear_exists_of_lin_indep_lem_8 hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.artin_galois_eq_lem_7100 b, w ∈ O := fun w hw => matrix_linear_mem_lem_762 hO hb hw
  obtain ⟨q, h_dvd_hyp_212, hq⟩ := ideal_val_eq_of_prime_lem hch
  have h_mem_hyp_2008 : ∀ w ∈ Y.localRing b q, w ∈ O := fun w hw => matrix_linear_mem_of_ideal_prime_lem_8 hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.mvpoly_poly_exists_of_ideal_prime_lem_4 b q h_dvd_hyp_212
  obtain ⟨F, v, -, -, core_arithmetic_eq_lem_15176, h_step_hyp_27416, hgen, -⟩ :=
    matrix_linear_exists_lem_1378 hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.localRing b q ∧
      u⁻¹ ∈ Y.localRing b q := fun m => matrix_linear_ne_zero_of_prime_lem (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        val_eq_of_prime_lem_38 (hS.artin_galois_le_lem_702 b) hch h_mem_hyp_2008 hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        val_eq_lem_48 (h_mem_hyp_2008 _ (hu i).2.2.1) (h_mem_hyp_2008 _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have h_det_mem_hyp_6 : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact matrix_linear_mem_of_val_lem_12 D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have diff_det_eq_of_matrix_lem_6 : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [diff_det_eq_of_matrix_lem_6]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) h_det_mem_hyp_6,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact h_mem_hyp_2008 _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [core_arithmetic_eq_lem_15176]
        rfl
      rw [matrix_det_eq_lem_158 v D.ω E α, matrix_det_eq_lem_52 v h0 E]
      have artin_galois_le_lem_3434 : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / logDef_18 z a m := by
        ext j m
        simp [(h_step_hyp_27416 (E j) 0).2 m]
      rw [artin_galois_le_lem_3434, matrix_det_prod_eq_lem_22 E z (logDef_18 z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [logDef_18, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [logDef_18, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
