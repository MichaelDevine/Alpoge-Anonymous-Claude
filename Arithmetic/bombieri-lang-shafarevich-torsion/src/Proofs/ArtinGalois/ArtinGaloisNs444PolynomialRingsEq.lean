import Proofs.ArtinGalois.ArtinGaloisNs444PolynomialRingsNs2168
import Proofs.ArtinGalois.ArtinGaloisNs444DerivSumEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2890.ArtinGaloisNs444
open MvPolynomial IntermediateField PolynomialRingsNs Matrix ArtinGaloisNs2890.PolynomialRingsNs1370
open ArtinGaloisNs2890.W (witt_subspace_eq_lem_6 mvpoly_poly_prime_eq_lem_8 coeff_eq_of_bij_lem polynomial_rings_eq_lem_376 polynomial_rings_eq_of_mvpoly_poly_lem_64 complexAnalyticDef_134 abelian_heights_eq_lem_336)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : ArtinGaloisNs82 κ 2} {b m : ℕ} {ι : Fin 3 → MatrixLinearNs2040 K 1} {q : MatrixLinearNs2040 K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem polynomial_rings_eq_lem_90 (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (by rw [polyIdealPrimeDef, polyIdealPrimeDef, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem bij_dvd_lem (w : IsBijExistsPred2) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : MatrixLinearNs2040 W 2} (m : IsSumExistsPred2 f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).matrix_linear_exists_lem_20 x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).matrix_linear_exists_lem_20 x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ witt_subspace_eq_lem_6 θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := polynomial_rings_eq_lem_90 (x' := f.matrix_linear_exists_lem_20 x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.inj_eq_lem_200).1 (h.eq_zero_of_aeval_eq_zero _ ((f.matrix_linear_eq_lem_7390 x A).trans z)))
  obtain ⟨l, convexMeasureDef_642, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).matrix_linear_exists_lem_20 x := fun l => by
    induction l with
    | zero => exact (f.abs_eq_lem_822 0 x).symm
    | succ l ih => rw [pow_succ, ArtinGaloisNs82.matrix_linear_eq_lem_7078, ArtinGaloisNs82.matrix_linear_eq_lem_10810, ← ih, artin_galois_eq_lem_8634, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, convexMeasureDef_642, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [artin_galois_eq_lem_8634, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := polynomial_rings_eq_lem_90 h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (artin_galois_eq_lem_8634 _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (witt_subspace_eq_lem_6 (τ : W →ₐ[κ] W)) (hl _ (coeff_eq_of_bij_lem (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, polynomial_rings_eq_lem_376, e, map_zero])).1
  rw [mvpoly_poly_prime_eq_lem_8, show witt_subspace_eq_lem_6 (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (witt_subspace_eq_lem_6 ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : MatrixLinearNs2040 W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem schemes_curves_eq_lem_290 {A B : Fin 3 → MatrixLinearNs2040 W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem artin_galois_exists_lem_232 (A : Fin 2 → MatrixLinearNs2040 W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = IsConvexMeasureExistsPred2 ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem artin_galois_exists_of_abs_lem (I : IsMatrixLinearExistsPred482) (B : IsPolynomialRingsNeZeroPred12) (d2 : 2 ≤ f.d) (p : CoreArithmeticInjNs2 m ι q) (w : PolynomialRingsNs922 f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, PolynomialRingsNs2168 (W := W) (IsConvexMeasureExistsPred2 ι) (f.pow n).matrix_linear_eq_lem_128 := by
  obtain ⟨n, ζ, h_step_hyp_41554, h⟩ := artin_galois_exists_lem_2 (W := W) d2 w 0 one_pos (J := IsConvexMeasureExistsPred2 ι) fun s => by rw [pow_one, ArtinGaloisNs82.abs_eq_lem_822]; rfl
  obtain ⟨Δ, h_ne_zero_hyp_52, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : MatrixLinearNs2040 W 1)) (ι i)) = IsConvexMeasureExistsPred2 ι (z * s) :=
    fun z s => (artin_galois_exists_lem_232 _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine core_arithmetic_eq_lem_236 _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (schemes_curves_eq_lem_290 (κ := κ) fun s => by rw [← artin_galois_eq_lem_8634, ← artin_galois_eq_lem_8634, U, U, h, one_mul]) fun c => h_step_hyp_41554 ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) h_ne_zero_hyp_52) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem ideal_exists_of_prime_lem (I : IsMatrixLinearExistsPred482) (B : IsPolynomialRingsNeZeroPred12) (IsFinrankHasSumSumExistsPred : IsBijExistsPred2) (d2 : 2 ≤ f.d) (p : CoreArithmeticInjNs2 m ι q) (w : PolynomialRingsNs922 f b ι)
    (gen : ∀ G : MatrixLinearNs2040 κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (MatrixLinearNs2040 κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, PolynomialRingsNs232 G ∧ PolynomialRingsNs2168 (W := W) (IsConvexMeasureExistsPred2 ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).matrix_linear_exists_lem_20 y) G = 0 := by
  have hx : AlgebraicIndependent κ (IsConvexMeasureExistsPred2 ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := forms (κ := κ) (cone_2 (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (abelian_heights_eq_lem_336 _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, convexMeasureDef_642, ⟨x₀, h0, e0⟩, hl⟩ := bij_dvd_lem (b := b) IsFinrankHasSumSumExistsPred d2 hx ⟨P0.prime, (sum_eq_lem_32 P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := sum_eq_lem_32 ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((complexAnalyticDef_134 W (f.pow n)).tot_deg_ne_zero_lem_4 this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (polynomial_rings_eq_lem_2670 ι s)).trans
        ((polynomial_rings_eq_of_mvpoly_poly_lem_64 _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := matrix_linear_exists_of_poly_lem e1 t
  have matrix_linear_eventually_of_submodule_lem_4 := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ sum_eq_lem_20 I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := forms (κ := κ) (cone_2 (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : MatrixLinearNs2040 κ 2, (∀ y ∈ IsConvexMeasureExistsPred2 ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ PolynomialRingsNs2168 (W := W) (IsConvexMeasureExistsPred2 ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨n, hn⟩ := artin_galois_exists_of_abs_lem I B d2 p w ht
  refine ⟨l, Z, convexMeasureDef_642, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).matrix_linear_ne_zero_lem_274 (MvPolynomial.funext fun y =>
    (matrix_linear_ne_zero_lem_38 y (by simp [z]) _ hn).trans (map_zero _).symm), matrix_linear_mem_lem_1776, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, mvpolyPolyDef_950, -, prop_fld_68⟩ := matrix_linear_eventually_of_submodule_lem_4 x₀ h0 e0
    exact ((f.pow l).matrix_linear_eq_lem_7390 y G).symm.trans (matrix_linear_ne_zero_lem_38 y h _ ((prop_fld_68 _).1 fun s i z => by
      rw [ArtinGaloisNs82.matrix_linear_eq_lem_7390, mvpolyPolyDef_950]; exact (matrix_linear_mem_lem_1776 G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : MatrixLinearNs2040 W 1)) (ι i)) = IsConvexMeasureExistsPred2 ι (s ^ e) :=
    fun s => (artin_galois_exists_lem_232 _ s).trans (congrArg _ (funext fun k => by simp))
  refine abs_le_of_sum_lem (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => matrix_linear_ne_zero_lem_38 _ h G' fun s i z => ?_
  · obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := matrix_linear_eventually_of_submodule_lem_4 x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, schemes_curves_eq_lem_290 (κ := κ) fun s => (artin_galois_eq_lem_8634 _ _ _).symm.trans ((mvpolyPolyDef_950 s).trans (ξ s).symm), core_arithmetic_eq_lem_9840, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((prop_fld_68 G).2 (matrix_linear_mem_lem_1776 G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := matrix_linear_exists_of_poly_lem e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : IsMatrixLinearExistsPred482) : IsArtinGaloisEqPred1352 := fun _ B IsFinrankHasSumSumExistsPred _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (MatrixLinearNs2040 K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (MatrixLinearNs2040 K 1) _) 
      ((algebraMap (FractionRing (MatrixLinearNs2040 K 1)) _).injective.comp (IsFractionRing.injective (MatrixLinearNs2040 K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := mvpoly_poly_abs_eq_lem G.mvpoly_poly_deriv_eq_lem_24 (not_exists.1 h)
  obtain ⟨l, Z, convexMeasureDef_642, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ideal_exists_of_prime_lem I B IsFinrankHasSumSumExistsPred d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (IsConvexMeasureExistsPred2 (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((matrix_linear_mem_lem_1776 A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z convexMeasureDef_642 z0 (fun A a => (matrix_linear_mem_lem_1776 A a).1) matrix_linear_ne_zero_lem_38 (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end ArtinGaloisNs2890.ArtinGaloisNs444
