module
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

private theorem core_arithmetic_mem_lem_722 {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem core_arithmetic_mem_lem_10 (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  core_arithmetic_mem_lem_722 (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def coreArithmeticDef_442 (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    convexMeasureDef_208 B y →+* convexMeasureDef_208 B' y :=
  RingHom.codRestrict (convexMeasureDef_208 B y).val.toRingHom (convexMeasureDef_208 B' y) fun v => core_arithmetic_mem_lem_10 hβ _ v.2

private theorem core_arithmetic_eq_lem_22430 (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    coreArithmeticDef_442 y hβ (algebraMap B (convexMeasureDef_208 B y) b) = algebraMap B' (convexMeasureDef_208 B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem core_arithmetic_eq_lem_13200 {𝒟 : MatrixLinearStruct340 F B T} (h_step_hyp_26672 : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : convexMeasureDef_208 B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.val_fld_3152 a v := by
  have h := 𝒟.prop_fld_162 a v
  rw [h_step_hyp_26672, h_step_hyp_26672] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem matrix_linear_prop_lem_1300 (π : ConvexMeasureNs1584 F B) (i : Fin g) : IsUnit (π.mvpolyPolyIdealDef i) := by
  unfold ConvexMeasureNs1584.mvpolyPolyIdealDef polynomialRingsDef_886
  split_ifs
  exacts [isUnit_one, π.val_fld_2844]

private theorem polynomial_rings_eq_of_deriv_lem_4 {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : ConvexMeasureNs1584 F B)
    (π' : ConvexMeasureNs1584 F B') (E : Fin g → F.val_fld_2828) (i : Fin g) (f : K) :
    π'.prop_fld_930.field E i f = π.prop_fld_930.field E i f := by
  simp_rw [SchemesCurvesNs168.matrix_det_deriv_eq_lem_20, π.matrix_det_val_iff_lem_2, π'.matrix_det_val_iff_lem_2, π.prop_fld_2108, π'.prop_fld_2108,
    π.deriv_eq, π'.deriv_eq]

theorem core_arithmetic_eq_lem_2098 : IsPolynomialRingsEqPred1398 := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_step_hyp_48896 β j hβ hj hs hs'
  obtain ⟨-, h_step_hyp_26672, hlc, hch, h_step_hyp_59630, -, h_step_hyp_18522⟩ := hs
  obtain ⟨-, h_deg_eq_hyp, h_ne_zero_hyp_1846, h_eq_hyp_3726, h_sum_le_hyp_134, -, h_step_hyp_54896⟩ := hs'
  set incl := coreArithmeticDef_442 F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (convexMeasureDef_208 B F.coord) (T' ⊗[B'] convexMeasureDef_208 B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (core_arithmetic_eq_lem_22430 F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_step_hyp_46074 : ∀ a, Units.map ψ.toMonoidHom (matrixLinearDef_360 F B T a) = matrixLinearDef_360 F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.mvpolyPolyIdealDef b * (β : B →+* B') (π.prop_fld_930.minor π.base)) :=
    fun b => (matrix_linear_prop_lem_1300 π' b).mul (π.val_fld_2844.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.mvpolyPolyIdealDef b * (β : B →+* B') (π.prop_fld_930.minor π.base)) *
        (β : B →+* B') (π.mvpoly_poly_tot_deg_exists_lem π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have h_step_hyp_40776 : ∀ b a, algebraMap B' K (π'.mvpolyPolyIdealDef b * (β : B →+* B') (π.prop_fld_930.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.mvpoly_poly_tot_deg_exists_lem π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have h_eq_hyp_322 : ∀ b v, h_step_hyp_48896.val_fld_3152 b (incl v) = ∑ a, m b a • incl (𝒟.val_fld_3152 a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.mvpolyPolyIdealDef b * (β : B →+* B') (π.prop_fld_930.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.val_fld_3152 a v) : convexMeasureDef_208 B' F.coord) : K) =
          ∑ a, algebraMap B K (π.prop_fld_930.minor (Function.update π'.base b (π.base a))) *
            π.prop_fld_930.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, h_step_hyp_40776, ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, map_mul,
        mul_assoc, ← h_step_hyp_18522 a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.prop_fld_930 π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, h_step_hyp_54896, AlgHom.coe_toRingHom, hβ, polynomial_rings_eq_of_deriv_lem_4 π π']
    rfl
  refine ⟨{
      mvpolyPolySuppDef_80 := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      prop_fld_790 := halg
      prop_fld_2246 := fun c z hz => ?_
      prop_fld_1334 := fun c => ?_
      sum_eq_fld := fun b z => ?_
      onBase := β
      val_fld_3996 := incl
      prop_fld_2260 := core_arithmetic_eq_lem_22430 F.coord hβ
      prop_fld_2156 := fun v => by rw [h_step_hyp_26672, h_deg_eq_hyp, hψ', map_one]
      prop_fld_750 := fun c v core_arithmetic_eq_lem_15176 => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [h_eq_hyp_3726]
    refine core_arithmetic_mem_lem_722 ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← h_step_hyp_46074 a, ← h_step_hyp_46074 c, ← map_inv, ← map_mul]
    rfl
  · rw [h_step_hyp_59630, h_sum_le_hyp_134, ← h_step_hyp_46074 c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', core_arithmetic_eq_lem_13200 h_deg_eq_hyp, h_eq_hyp_322, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [core_arithmetic_eq_lem_13200 h_step_hyp_26672, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at core_arithmetic_eq_lem_15176
    rw [h_ne_zero_hyp_1846]
    exact ((hC B' K _ F.coord F.witt_subspace_ne_zero_lem_272 F.origin).1 c _).2
      (core_arithmetic_mem_lem_10 hβ _ (((hC B K _ F.coord F.witt_subspace_ne_zero_lem_272 F.origin).1 c v).1 core_arithmetic_eq_lem_15176))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
