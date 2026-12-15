import Proofs.SchemesCurves.MatrixLinearNs1352ConvexMeasureNs1340
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs1352
open MvPowerSeries CoreArithmeticNs1734 CoreArithmeticNs1734.MatrixLinearNs1352 TensorProduct
open Ideal (span mem_span_singleton)

theorem schemes_curves_eq_zero_lem_40 {S V : Type} [CommRing S] [IsDomain S] [CommRing V] {f : S →+* V} (hf : f.Etale) {h : S} (h0 : h ≠ 0) {x : V}
    (e : f h * x = 0) : x = 0 := by
  algebraize [f]
  exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := V) (mem_nonZeroDivisors_of_ne_zero h0)).right_eq_zero_of_smul e

theorem artin_galois_prop_of_poly_nat_deg_lem {S V : Type} [CommRing S] [IsDomain S] [CommRing V] [Nontrivial V] {f : S →+* V} (hf : f.Etale) (u : V)
    (H : ∀ (T : Type) [CommRing T] (a b : V →+* T), a.comp f = b.comp f → a u = b u) : ∃ h a, h ≠ 0 ∧ f h * u = f a := by
  algebraize [f]
  let K := FractionRing S
  have inj := Algebra.TensorProduct.includeRight_injective (B := V) (IsFractionRing.injective S K)
  obtain ⟨N, _, _, ι, hι, c⟩ : ∃ (N : Type) (_ : CommRing N) (_ : Algebra K N) (ι : V →+* N), Function.Injective ι ∧
      ∀ s, ι (f s) = algebraMap K N (algebraMap S K s) :=
    ⟨K ⊗[S] V, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.toRingHom, inj, fun s =>
      (Algebra.TensorProduct.includeRight.commutes s).trans (IsScalarTower.algebraMap_apply S K _ s)⟩
  haveI := hι.nontrivial
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := N))
  have e : ι u ⊗ₜ[K] (1 : N) = 1 ⊗ₜ ι u := H (N ⊗[K] N) (Algebra.TensorProduct.includeLeftRingHom.comp ι)
    ((Algebra.TensorProduct.includeRight (R := K)).toRingHom.comp ι) (RingHom.ext fun s => by
      show ι (f s) ⊗ₜ[K] (1 : N) = 1 ⊗ₜ ι (f s)
      rw [c, Algebra.algebraMap_eq_smul_one, smul_tmul])
  have := congrArg (fun x => TensorProduct.rid K N (LinearMap.lTensor N l x)) e
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hl, one_smul] at this
  obtain ⟨a, h, h0, e⟩ := IsFractionRing.div_surjective (A := S) (l (ι u))
  refine ⟨h, a, nonZeroDivisors.ne_zero h0, hι ?_⟩
  rw [map_mul, this, ← e, c, c, ← Algebra.algebraMap_eq_smul_one, ← map_mul,
    mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors h0)]

theorem artin_galois_exists_lem_598 (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) : IsTotDegExistsPred4 := fun p W _ m U w V π u₀ hm matrixLinearDef_510 mvpoly_poly_eq_lem_1152 => by
  have measurableDef_2 := (matrix_linear_eq_lem_9940 p W m U w).1 V π hm
  have one : ∀ u, (∀ z ∈ V.CoreArithmeticStepNs2, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.CoreArithmeticStepNs2, PolynomialRingsNs922 π z {u} →
      ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r := by
    rintro u H z hz ⟨B, Q, _, _, θ, r, β, F, a1, a2, -, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩
    obtain ⟨b, hb⟩ := polynomial_rings_le_lem_1056 u rfl
    obtain ⟨X, _, i, y, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := complexAnalyticDef_134 p _ _ V.S π w.1 V.pad measurableDef_2 π V.pad.1
    have c : (p : X) ∣ i u - y u := (e1 p W m (ext V i mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) w).2.2.2.1 (i u - y u) fun (ζ : X →+* W) h _ =>
      (H (ζ.comp i) h (ζ.comp y) (by rw [RingHom.comp_assoc, RingHom.comp_assoc, polynomial_rings_eq_lem_3516])).trans (map_sub ζ _ _).symm.dvd
    obtain ⟨f, f1, f2⟩ := measurableDef_2
    have linear_recurrence_eq_lem_228 : ∀ s, f (mvpolyPolyMvpolyDef_106 p _ s) = mvpolyPolyMvpolyDef_106 p _ (π s) := RingHom.congr_fun f2
    haveI : Nontrivial (V.S ⧸ polynomial_rings_eq_lem_4420 p V.S) := nontrivial_of_ne 1 0 fun e => one_ne_zero (witt_subspace_eq_zero_lem_8 V.pad.2 fun k => ideal_iff_lem_68.2
      (one_pow k (M := V.S) ▸ pow_dvd_pow_of_dvd ((ideal_exists_lem_48.2 1).1 e) k))
    obtain ⟨h, a, h0, e⟩ := artin_galois_prop_of_poly_nat_deg_lem f1 (mvpolyPolyMvpolyDef_106 p _ u) fun T _ a b e => by
      have z : (p : T) = 0 := by rw [← map_natCast a, ideal_exists_lem_48.mvpoly_poly_eq_lem_20, map_zero]
      obtain ⟨g, ⟨g1, g2⟩, -⟩ := polynomial_rings_exists_lem_690 T (a.comp (mvpolyPolyMvpolyDef_106 p _)) (b.comp (mvpolyPolyMvpolyDef_106 p _)) (abs_eq_lem_518 (i := 1) (by rw [pow_one, z]))
        (by rw [RingHom.comp_assoc, RingHom.comp_assoc, ← f2, ← RingHom.comp_assoc, ← RingHom.comp_assoc, e])
      have := map_dvd g c
      rw [map_natCast, z, zero_dvd_iff, map_sub, sub_eq_zero] at this
      exact (RingHom.congr_fun g1 u).symm.trans (this.trans (RingHom.congr_fun g2 u))
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have d := e
    rw [linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_228, ← map_mul, ideal_exists_lem_48.eq] at d
    replace d := map_dvd F d
    have PolynomialRingsNs1186 : ∀ s, F (π s) = β (θ s) := RingHom.congr_fun polynomial_rings_le_lem_1128
    rw [map_natCast, map_sub, map_mul, PolynomialRingsNs1186, PolynomialRingsNs1186, ← hb, ← map_mul, ← map_sub] at d
    obtain ⟨c', hc⟩ := map_dvd r (a2 _ d)
    rw [map_natCast, map_sub, map_mul] at hc
    obtain ⟨s, s1, s2⟩ := (e2 p W m U w z hz).2 _ a1 a h (Ideal.mem_span_pair.2 ⟨-c', r b, by
      show _ + _ * r (θ h) = r (θ a)
      linear_combination hc⟩)
    obtain ⟨x, r', s2⟩ := Ideal.mem_span_pair.1 s2
    refine ⟨s, r', s1, (ideal_exists_lem_48.2 _).1 (schemes_curves_eq_zero_lem_40 f1 h0 ?_)⟩
    have := congrArg (fun t => f (mvpolyPolyMvpolyDef_106 p _ t)) s2
    simp only [map_add, map_mul, map_natCast, (ideal_exists_lem_48 (p := p) (R := V.S)).mvpoly_poly_eq_lem_20, mul_zero, zero_add] at this
    rw [map_sub, map_mul, ← linear_recurrence_eq_lem_228, ← linear_recurrence_eq_lem_228]
    linear_combination f (mvpolyPolyMvpolyDef_106 p _ s) * e - this
  refine ⟨one u₀, fun H H' => ?_⟩
  let G := {u : V.S // (∀ z ∈ V.CoreArithmeticStepNs2, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) ∧ ∀ z ∈ U.CoreArithmeticStepNs2, PolynomialRingsNs922 π z {u}}
  have step : ∀ u : G, ∃ (r : U.S) (v : G), u.1 = π r + p * v.1 := by
    rintro ⟨u, H, H'⟩
    let I : Ideal U.S := ⟨⟨⟨{s | ∃ r, (p : V.S) ∣ π s * u - π r}, fun ⟨r, a⟩ ⟨r', b⟩ => ⟨r + r', by
      convert dvd_add a b using 1; simp only [map_add]; ring⟩⟩, 0, by simp⟩, fun c s ⟨r, a⟩ => ⟨c * r, by
      convert a.mul_left (π c) using 1; simp only [smul_eq_mul, map_mul]; ring⟩⟩
    obtain ⟨r, v, e⟩ : 1 ∈ I := by
      by_contra h
      obtain ⟨M, hM, le⟩ := I.exists_le_maximal (mt (Ideal.eq_top_iff_one _).1 h)
      obtain ⟨z, hz, rfl⟩ := (e1 p W m U w).2.2.1 M hM
      obtain ⟨s, r, a, b⟩ := one u (fun z h z' e => by rw [H z h z' e, sub_self]; exact dvd_zero _) z hz (H' z hz)
      exact w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (le ⟨r, b⟩) a)
    rw [map_one, one_mul, sub_eq_iff_eq_add'] at e
    refine ⟨r, ⟨v, fun z h z' e' => w.2.1.1.left ?_, fun z hz => ?_⟩, e⟩
    · have := H z h z' e'
      simpa only [e, map_add, map_mul, map_natCast, show z (π r) = z' (π r) from RingHom.congr_fun e' r,
        add_right_inj] using this
    · obtain ⟨B, Q, _, _, θ, ρ, β, F, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := H' z hz
      refine ⟨B, Q, _, _, θ, ρ, β, F, a1, a2, a3, polynomial_rings_le_lem_1128, ?_⟩
      rintro v rfl
      obtain ⟨b, hb⟩ := polynomial_rings_le_lem_1056 u rfl
      rw [e, map_add, map_mul, map_natCast, show F (π r) = β (θ r) from RingHom.congr_fun polynomial_rings_le_lem_1128 r, ← sub_eq_iff_eq_add',
        ← map_sub] at hb
      obtain ⟨c, hc⟩ := a2 _ ⟨_, hb⟩
      exact ⟨c, a3.left (by simpa only [hc, map_mul, map_natCast] using hb)⟩
  choose r v core_arithmetic_eq_lem_15176 using step
  obtain ⟨L, hL⟩ := ideal_abs_exists_lem U.pad.2 (fun n => ∑ j ∈ Finset.range n, p ^ j * r (v^[j] ⟨u₀, H, H'⟩)) fun n => ideal_iff_lem_68.2 (by
    rw [Finset.sum_range_succ, sub_add_cancel_left, dvd_neg]; exact dvd_mul_right _ _)
  have a : ∀ n, u₀ = π (∑ j ∈ Finset.range n, p ^ j * r (v^[j] ⟨u₀, H, H'⟩)) + p ^ n * (v^[n] ⟨u₀, H, H'⟩).1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast, Function.iterate_succ_apply']
      linear_combination ih + p ^ n * core_arithmetic_eq_lem_15176 (v^[n] ⟨u₀, H, H'⟩)
  refine ⟨L, (sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 V.pad.2 fun k => ideal_iff_lem_68.2 ?_)).symm⟩
  have := map_dvd π (ideal_iff_lem_68.1 (hL k))
  rw [map_pow, map_natCast, map_sub] at this
  convert dvd_add this (dvd_mul_right _ (v^[k] ⟨u₀, H, H'⟩).1) using 1
  linear_combination a k

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs1352
