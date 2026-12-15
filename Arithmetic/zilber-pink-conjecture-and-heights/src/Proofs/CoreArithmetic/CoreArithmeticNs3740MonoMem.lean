import Proofs.CoreArithmetic.CoreArithmeticNs3740CoreArithmeticNs1746
import Proofs.CoreArithmetic.ArtinGaloisNs1838NormIffPred2
import Proofs.MatrixLinear.MatrixLinearNs1352WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PureShimura.SchemesCurvesNs588 (CoreArithmeticNs2678 matrix_linear_eq_lem_3778 core_arithmetic_prop_of_ideal_lem_10 combinatorics_graph_eq_lem_798 ideal_le_lem_62 matrix_linear_le_lem core_arithmetic_eq_of_prime_lem_26 core_arithmetic_eq_lem_6920 SchemesCurvesNs856 ideal_exists_lem_74)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : CoreArithmeticNs1920 n A}
  {Z Z' : IsPolynomialRingsEqPred490 n A}
open MvPowerSeries

variable (p m A) in
abbrev IsMonoMemPred : Ideal (MatrixLinearNs1250 m A) := span (insert (p : MatrixLinearNs1250 m A) (Set.range X))
theorem ideal_mem_lem_122 : (p : MatrixLinearNs1250 m A) ∈ IsMonoMemPred m p A := Ideal.subset_span (.inl rfl)
theorem ideal_mem_lem_144 (i) : X i ∈ IsMonoMemPred m p A := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem ideal_exists_lem_102 (f : MatrixLinearNs1250 m A →+* B) {I : Ideal B} (h : (p : B) ∈ I) (h' : ∀ i, f (X i) ∈ I) {u} (e : u ∈ IsMonoMemPred m p A) : f u ∈ I :=
  (Ideal.span_le.2 (Set.insert_subset (show f p ∈ I by rwa [map_natCast]) (Set.range_subset_iff.2 h')) : _ ≤ I.comap f) e
theorem sum_exists_lem_8 (ok : a.ConvexMeasureSitesNs2 p H μ Λ) (P : MatrixLinearNs1720 p A) (c : IsAdicComplete (IsMonoMemPred m p A) (MatrixLinearNs1250 m A)) (x : R →+* A) : ∃ θ : R →+* MatrixLinearNs1250 m A,
    TensorLiouvilleNs16 (IsMonoMemPred m p A) (C.comp x) θ ∧ constantCoeff.comp θ = x ∧ ∀ i, θ (a.t i) = C (x (a.t i)) + X i := by
  have := P.2
  obtain ⟨θ, ⟨h, t⟩, -⟩ := ok.measurableDef_2 _ _ c ideal_mem_lem_122 (C.comp x) (fun i => C (x (a.t i)) + X i) fun i => by simpa using ideal_mem_lem_144 i
  exact ⟨θ, h, SchemesCurvesNs856.ext ok.measurableDef_2 (mem_span_singleton_self (p : A)) (fun f => by
    simpa using ideal_exists_lem_102 constantCoeff (mem_span_singleton_self (p : A)) (by simp) (h f)) fun i => by simp [t], t⟩

theorem matrix_linear_mem_of_tendsto_lem_2 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (core_arithmetic_eq_lem_9548 : IsIdealExistsPred44) (core_arithmetic_eq_lem_3202 : IsIdealExistsPred54) : IsNormIffPred2 := fun s => by
  obtain ⟨c1, c0, K⟩ := mvpolyPolyDef_32 s.hH.1
  obtain ⟨c2, -, core_arithmetic_eq_lem_9548⟩ := core_arithmetic_eq_lem_9548 _ _ s.H s.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_3202⟩ := core_arithmetic_eq_lem_3202 s
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok matrix_linear_le_lem_2338 ⟨hm, -, -, p1, p2, core_arithmetic_ne_zero_lem_70⟩ g1 g2 fl fb polynomialRingsDef_124 fj h_step_hyp_62320 core_arithmetic_prop_lem_1676 core_arithmetic_eq_lem_19886 h_step_hyp_59436
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have core_arithmetic_eq_lem_9548 := core_arithmetic_eq_lem_9548 ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, ArtinGaloisNs444, -, h_le_hyp_12734, ⟨-, sσ⟩, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  obtain ⟨h_ne_hyp_174, h_step_hyp_9190, IsMatrixLinearLePred76, sat⟩ := r.core_arithmetic_dvd_lem_44
  obtain ⟨-, l1, MatrixLinearNs1270, -⟩ := mvpolyPolyIdealDef_138 p 1 _ _ hp ArtinGaloisNs444 h_le_hyp_12734
  obtain ⟨⟨Φ, h_le_hyp_6694, -⟩, h_step_hyp_3234, PB, -, un, -, artinGaloisDef_92, -⟩ := mvpolyPolyIdealDef_138 p m _ _ hp MatrixLinearNs1270 (l1 _ r.tensorPower.1)
  obtain ⟨⟨Ψ, h_step_hyp_21252, -⟩, h_step_hyp_23792, PQ, -, -, -, IsZmodLePred10, -⟩ := mvpolyPolyIdealDef_138 p m _ _ hp h_ne_hyp_174 h_step_hyp_9190
  obtain ⟨θ, h_le_hyp_7984, h_step_hyp_47404, h_step_hyp_20378⟩ := sum_exists_lem_8 I.ok.1 MatrixLinearNs1270 artinGaloisDef_92 f
  obtain ⟨F', PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176⟩ := sum_exists_lem_8 I'.ok.1 h_ne_hyp_174 IsZmodLePred10 F
  obtain ⟨β, hβ⟩ : ∃ β : MatrixLinearNs1250 m _ →+* MatrixLinearNs1250 m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ IsZmodLePred10 (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (ideal_mem_lem_144 i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, h_step_hyp_21252.2.2.2], fun i => by simp [hβ, h_step_hyp_21252.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, h_le_hyp_6694.2.2.2, r.tensorPower.2.1], fun i => by simp [hβ, h_le_hyp_6694.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : CoreArithmeticNs1920 e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have coreArithmeticDef_1672 : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.coreArithmeticDef_1672 i).2, (I'.coreArithmeticDef_1672 i).2, hm.2]
  have h_step_hyp_62320 : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun h_step_hyp_62320
  have h_step_hyp_3768 : F'.comp π = β.comp θ := SchemesCurvesNs856.ext I.ok.1.measurableDef_2 ideal_mem_lem_122 (fun u => by
    simpa [hβ, h_step_hyp_62320] using sub_mem (PolynomialRingsNs1186 (π u)) (ideal_exists_lem_102 β ideal_mem_lem_122 (fun i => by simpa [hβ] using ideal_mem_lem_144 i) (h_le_hyp_7984 u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_step_hyp_20378, coreArithmeticDef_1672, PolynomialRingsNs2176, ← coreArithmeticDef_1672, h_step_hyp_62320, hβ, map_add, map_C, map_X]
  have h_step_hyp_40102 : θ.comp U.j = C.comp C := (core_arithmetic_mem_of_ideal_lem_12 ideal_mem_lem_122 (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (h_le_hyp_12734 b))
    (x := (C.comp f).comp U.j) fun c => h_le_hyp_7984 _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, linear_recurrence_eq_lem_96, -⟩ := K.core_arithmetic_exists_lem_128 I.ok.1 PB (h_step_hyp_3234 _ h_le_hyp_6694) θ
  obtain ⟨up, T, t1, t2⟩ := K.core_arithmetic_exists_lem_528 I.ok.1 PB I.ok.2.2 linear_recurrence_eq_lem_96 (Nat.lt_succ_self _) ArtinGaloisNs444 (j := θ.comp U.j) (by
    rw [h_step_hyp_40102]; exact RingHom.ext fun c => (h_le_hyp_6694.2.2.2 _).trans (congrArg C (r.tensorPower.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.core_arithmetic_exists_lem_128 I'.ok.1 PQ (h_step_hyp_23792 _ h_step_hyp_21252) F'
  obtain ⟨G₂, f2, -⟩ := K.core_arithmetic_exists_lem_128 ok PQ (h_step_hyp_23792 _ h_step_hyp_21252) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [ConvexMeasureCellNs6] using K.core_arithmetic_prop_lem_2650 I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [IsSumEqPred30, artin_galois_le_lem_1080, zero_add, one_mul, mul_one]; simp only [coreArithmeticDef_1672, core_arithmetic_ne_zero_lem_70]; rfl) (K.core_arithmetic_eq_lem_25810 I.ok.1 V.pad p1) (by simp [ConvexMeasureCellNs6, p2]) f1
      (h_step_hyp_3768 ▸ core_arithmetic_eq_lem_666 linear_recurrence_eq_lem_96 β eβ)
  have matrix_linear_eq_lem_12938 : ConvexMeasureCellNs6 Ψ (T.map β) G₂ (g.map F') := by
    have c := K.core_arithmetic_prop_lem_2650 I'.ok.1 PQ ok (fun i => fl _) fb polynomialRingsDef_124 f1 f2
    obtain ⟨_, q⟩ := (core_arithmetic_eq_lem_1586 up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun h_step_hyp_3768 _, ConvexMeasureCellNs6, Matrix.map_mul, mul_assoc, ← show _ = _ from wittSubspaceDef_846 t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact det_eq_lem_66 (PQ.1.pow _) q c
  subst MatrixLinearNs1124
  have diffOnDiffProdDef := polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 g1) F'
  obtain ⟨f', k, ⟨linear_recurrence_eq_lem_486, -, G₃, linear_recurrence_eq_lem_228, combinatoricsGraphDef_290⟩, t⟩ := core_arithmetic_eq_lem_3202 p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok matrix_linear_le_lem_2338 core_arithmetic_prop_lem_1676 core_arithmetic_eq_lem_19886 h_step_hyp_59436
    (polynomial_rings_prop_lem_392 diffOnDiffProdDef constantCoeff).1 (prime_eventually_lem_4 t1 _) (core_arithmetic_eq_lem_666 f2 _ (core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 hp h_step_hyp_21252).symm) (mm T ▸ wittSubspaceDef_846 matrix_linear_eq_lem_12938 _ (core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 hp h_step_hyp_21252).symm)
  obtain ⟨⟨z, κ⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ⟨h_step_hyp_58272, linear_recurrence_eq_lem_836, polynomial_rings_prop_lem_1164⟩, Y, t', zmodDef_270⟩, -⟩ := core_arithmetic_eq_lem_9548 _ m _ Φ f' G₃ T k h_le_hyp_6694 ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (IsMatrixLinearLePred76.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ matrix_linear_le_lem r.ι h))))) linear_recurrence_eq_lem_228 t1 linear_recurrence_eq_lem_486 combinatoricsGraphDef_290
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (core_arithmetic_eq_lem_9548 _ m _ Ψ _ _ _ _ h_step_hyp_21252 inferInstance (core_arithmetic_eq_lem_666 linear_recurrence_eq_lem_228 r.ι r.tensorPower.2.1) (prime_eventually_lem_4 t1 β)
    (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 r.ι) ((mm T).symm ▸ wittSubspaceDef_846 combinatoricsGraphDef_290 r.ι r.tensorPower.2.1)).unique ⟨linear_recurrence_eq_lem_872 diffOnDiffProdDef, det_eq_lem (IsCoreArithmeticEqPred1214 g2 _) (det_eq_of_matrix_lem_126 diffOnDiffProdDef), ⟨_, f2, matrix_eq_lem_2070 matrix_linear_eq_lem_12938 (det_eq_of_matrix_lem_126 diffOnDiffProdDef)⟩, _, t, by
      rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 diffOnDiffProdDef)]; exact nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 diffOnDiffProdDef _))⟩ ⟨polynomial_rings_prop_lem_392 mvpoly_poly_eq_lem_1986 β, IsCoreArithmeticEqPred1214 polynomial_rings_eq_lem_4406 β,
      ⟨_, core_arithmetic_eq_lem_666 linear_recurrence_eq_lem_836 β eβ, wittSubspaceDef_846 polynomial_rings_prop_lem_1164 β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ core_arithmetic_prop_of_ideal_lem_10 r.ι (matrix_linear_le_lem _) t', by rw [mm, ← Matrix.map_mul, zmodDef_270]⟩
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, h_step_hyp_40102]; exact RingHom.ext fun c => by simp,
    h_step_hyp_47404 ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.coreArithmeticDef_1672 i).2, RingHom.comp_apply, h_step_hyp_20378, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, h_step_hyp_3768, ?_⟩
  · rw [← map_natCast C p, MatrixLinearNs1352.coeff_iff_lem_80] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun witt_subspace_eq_lem_336 u).symm⟩
  · exact ⟨_, congrFun (congrFun ((sum_iff_lem_76 (det_eq_of_matrix_lem_126 mvpoly_poly_eq_lem_1986) β).trans ((congrArg _ core_arithmetic_exists_lem_182.symm).trans (nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 diffOnDiffProdDef)))) i) j⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
