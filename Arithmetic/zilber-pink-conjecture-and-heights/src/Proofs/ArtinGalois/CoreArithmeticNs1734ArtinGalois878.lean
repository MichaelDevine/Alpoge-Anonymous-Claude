import Mathlib
import Proofs.ArtinGalois.CoreArithmeticNs1734WittSubspaceNs282

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Polynomial

section h_step_hyp_29912
variable {p : ℕ} [Fact p.Prime]

def artinGaloisDef_878 {K' : Subfield ℂ_[p]} (L : IntermediateField K' ℂ_[p]) : AbsoluteValue L ℝ where
  toFun z := ‖(z : ℂ_[p])‖
  map_mul' a b := norm_mul _ _
  nonneg' _ := norm_nonneg _
  eq_zero' a := by
    constructor
    · intro h; exact Subtype.ext (norm_eq_zero.1 h)
    · rintro rfl; simp
  add_le' a b := norm_add_le _ _

theorem norm_eq_of_closed_lem (K' : Subfield ℂ_[p]) (polynomial_rings_eq_lem_148 : IsClosed (K' : Set ℂ_[p]))
    (hnt : ∃ x : K', x ≠ 0 ∧ ‖x‖ ≠ 1) (w : ℂ_[p]) (hw : IsAlgebraic K' w) :
    ‖w‖ = spectralValue (minpoly K' w) := by
  letI : NontriviallyNormedField K' := NontriviallyNormedField.ofNormNeOne hnt
  haveI : CompleteSpace K' := polynomial_rings_eq_lem_148.completeSpace_coe
  set L := algebraicClosure K' ℂ_[p]
  have h_finrank_le_hyp_36 : w ∈ L := mem_algebraicClosure_iff.2 hw
  have := spectralNorm_unique_field_norm_ext (K := K') (L := L) (f := artinGaloisDef_878 L) (fun x => rfl) ⟨w, h_finrank_le_hyp_36⟩
  rw [show artinGaloisDef_878 L ⟨w, h_finrank_le_hyp_36⟩ = ‖w‖ from rfl] at this
  rw [this, spectralNorm, IntermediateField.minpoly_eq]

end h_step_hyp_29912

section h_step_hyp_32318
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

omit [Fact p.Prime] in
theorem artin_galois_le_lem_3688 (v : PolynomialRingsNs1684.ArtinGaloisNs2550 p) (a b : ℂ) : v.ν (a - b) ≤ max (v.ν a) (v.ν b) := by
  have := v.sum_le_lem_288 a (-b)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at this

theorem closed_prop_of_norm_lem (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) :
    IsClosed ((e.K.map j.toRingHom : Subfield ℂ_[p]) : Set ℂ_[p]) := by
  apply isClosed_of_closure_subset
  intro w hw
  rw [Metric.mem_closure_iff] at hw
  have hK : j.symm w ∈ e.K := by
    refine (e.hK.2 _).2 fun ε hε => ?_
    obtain ⟨k, hk, hwk⟩ := hw (ε) hε
    obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hk
    obtain ⟨b, hb, hab⟩ := (e.hK.2 a).1 ha ε hε
    refine ⟨b, hb, ?_⟩
    have e1 : j.symm w - b = (j.symm w - a) + (a - b) := by ring
    rw [e1]
    refine lt_of_le_of_lt (e.v.sum_le_lem_288 _ _) (max_lt ?_ hab)
    rw [hj, map_sub, RingEquiv.apply_symm_apply, ← dist_eq_norm]
    exact hwk
  exact Subfield.mem_map.2 ⟨_, hK, j.apply_symm_apply w⟩

end h_step_hyp_32318

section h_step_hyp_43872
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

def bijDef_32 (j : ℂ ≃+* ℂ_[p]) : e.K →+* (e.K.map j.toRingHom : Subfield ℂ_[p]) :=
  (j.toRingHom.comp e.K.subtype).codRestrict _ fun a => Subfield.mem_map.2 ⟨a, a.2, rfl⟩

theorem bij_eq_lem_2 (j : ℂ ≃+* ℂ_[p]) : Function.Bijective (bijDef_32 e j) := by
  constructor
  · intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (j.injective this)
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hw
    exact ⟨⟨a, ha⟩, rfl⟩

theorem artin_galois_eq_of_norm_lem_14 (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (z z' : ℂ)
    (hz : IsIntegral e.K z) (hz' : aeval z' (minpoly e.K z) = 0) : e.v.ν z' = e.v.ν z := by
  set K' := e.K.map j.toRingHom
  let h_step_hyp_60618 : e.K ≃+* K' := RingEquiv.ofBijective (bijDef_32 e j) (bij_eq_lem_2 e j)
  set P' := (minpoly e.K z).map (bijDef_32 e j)
  have hirr : Irreducible P' := by
    have h2 : P' = Polynomial.mapEquiv h_step_hyp_60618 (minpoly e.K z) := rfl
    rw [h2]; exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv h_step_hyp_60618)).2 (minpoly.irreducible hz)
  have h_step_hyp_18768 : P'.Monic := (minpoly.monic hz).map _
  have hcomp : (algebraMap K' ℂ_[p]).comp (bijDef_32 e j) = j.toRingHom.comp (algebraMap e.K ℂ) := by
    ext a; rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ u : ℂ, aeval u (minpoly e.K z) = 0 → aeval (j u) P' = 0 := fun u hu => by
    rw [aeval_def, eval₂_map, hcomp]
    have := Polynomial.hom_eval₂ (minpoly e.K z) (algebraMap e.K ℂ) j.toRingHom u
    rw [← aeval_def, hu, map_zero] at this
    exact this.symm
  have h1 : P' = minpoly K' (j z) :=
    minpoly.eq_of_irreducible_of_monic hirr (matrix_linear_eq_of_mvpoly_poly_lem_12 z (minpoly.aeval _ _)) h_step_hyp_18768
  have h2 : P' = minpoly K' (j z') := minpoly.eq_of_irreducible_of_monic hirr (matrix_linear_eq_of_mvpoly_poly_lem_12 z' hz') h_step_hyp_18768
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : ‖bijDef_32 e j (p : e.K)‖ = (p : ℝ)⁻¹ := by
    show ‖j ((p : e.K) : ℂ)‖ = _
    rw [← hj]; push_cast; exact e.v.hp.2
  have hnt : ∃ x : K', x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    refine ⟨bijDef_32 e j (p : e.K), fun h => ?_, ?_⟩
    · rw [h, norm_zero] at hn
      exact (inv_pos.2 (by linarith : (0:ℝ) < p)).ne' hn.symm
    · rw [hn]; exact (inv_lt_one_of_one_lt₀ hp1).ne
  have polynomial_rings_eq_lem_148 := closed_prop_of_norm_lem e j hj
  have halg : ∀ u, aeval u (minpoly e.K z) = 0 → IsAlgebraic K' (j u) :=
    fun u hu => ⟨P', h_step_hyp_18768.ne_zero, matrix_linear_eq_of_mvpoly_poly_lem_12 u hu⟩
  rw [hj, hj, norm_eq_of_closed_lem K' polynomial_rings_eq_lem_148 hnt _ (halg z' hz'), norm_eq_of_closed_lem K' polynomial_rings_eq_lem_148 hnt _ (halg z (minpoly.aeval _ _)),
    ← h1, ← h2]

omit [Fact p.Prime] in
theorem artin_galois_mem_lem_64 (F : IntermediateField e.K ℂ) (x y : ℂ) (hx : IsAlgebraic F x)
    (hy : aeval y (minpoly F x) = 0) :
    ∃ σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ, ∃ h_step_hyp_48178 : x ∈ algebraicClosure F ℂ,
      ∃ h_step_hyp_10622 : y ∈ algebraicClosure F ℂ, σ ⟨x, h_step_hyp_48178⟩ = ⟨y, h_step_hyp_10622⟩ := by
  have hxi : IsIntegral F x := hx.isIntegral
  have hyA : IsAlgebraic F y := ⟨minpoly F x, minpoly.ne_zero hxi, hy⟩
  have h_step_hyp_48178 : x ∈ algebraicClosure F ℂ := mem_algebraicClosure_iff.2 hx
  have h_step_hyp_10622 : y ∈ algebraicClosure F ℂ := mem_algebraicClosure_iff.2 hyA
  have hmp : minpoly F x = minpoly F y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxi) hy (minpoly.monic hxi)
  have h_le_hyp_7834 : minpoly F (⟨x, h_step_hyp_48178⟩ : algebraicClosure F ℂ) = minpoly F (⟨y, h_step_hyp_10622⟩ : algebraicClosure F ℂ) := by
    rw [IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]; exact hmp
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (algebraicClosure F ℂ)).1 h_le_hyp_7834
  have hσ' : σ ⟨y, h_step_hyp_10622⟩ = ⟨x, h_step_hyp_48178⟩ := hσ
  exact ⟨σ.symm, h_step_hyp_48178, h_step_hyp_10622, by rw [← hσ', AlgEquiv.symm_apply_apply]⟩

omit [Fact p.Prime] in
theorem artin_galois_eq_zero_lem_112 (F : IntermediateField e.K ℂ) (σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ)
    (z : algebraicClosure F ℂ) (P : e.K[X]) (hP : aeval (z : ℂ) P = 0) :
    aeval ((σ z : algebraicClosure F ℂ) : ℂ) P = 0 := by
  have hgen : ∀ (φ : algebraicClosure F ℂ →+* ℂ), (∀ k : e.K, φ (algebraMap e.K _ k) = k) →
      ∀ u : algebraicClosure F ℂ, φ (aeval u P) = aeval (φ u) P := by
    intro φ hφ u
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext k; exact hφ k
  have h1 : ((aeval z P : algebraicClosure F ℂ) : ℂ) = aeval (z : ℂ) P :=
    hgen (algebraicClosure F ℂ).val.toRingHom (fun k => rfl) z
  rw [hP] at h1
  have h0 : aeval z P = 0 := Subtype.ext h1
  have h2 : ((σ (aeval z P) : algebraicClosure F ℂ) : ℂ) = aeval ((σ z : algebraicClosure F ℂ) : ℂ) P :=
    hgen ((algebraicClosure F ℂ).val.toRingHom.comp σ.toRingHom) (fun k => by
      show ((σ (algebraMap e.K _ k) : algebraicClosure F ℂ) : ℂ) = k
      rw [IsScalarTower.algebraMap_apply e.K F (algebraicClosure F ℂ), σ.commutes]; rfl) z
  rw [← h2, h0, map_zero]; rfl

end h_step_hyp_43872

section h_step_hyp_61236
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

theorem artin_galois_eq_of_norm_lem (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (F : IntermediateField e.K ℂ)
    (hF : Algebra.IsAlgebraic e.K F) (σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ)
    (z : algebraicClosure F ℂ) : e.v.ν ((σ z : algebraicClosure F ℂ) : ℂ) = e.v.ν (z : ℂ) := by
  haveI := hF
  have h_step_hyp_12176 : IsAlgebraic F (z : ℂ) := mem_algebraicClosure_iff.1 z.2
  have h_mem_hyp_3330 : IsAlgebraic e.K (z : ℂ) := IsAlgebraic.restrictScalars (R := e.K) h_step_hyp_12176
  exact artin_galois_eq_of_norm_lem_14 e j hj _ _ h_mem_hyp_3330.isIntegral (artin_galois_eq_zero_lem_112 e F σ z _ (minpoly.aeval _ _))

theorem norm_exists_lem_36 (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (F : IntermediateField e.K ℂ)
    (w : ℂ_[p]) (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ algebraicClosure F ℂ, ‖w - j z‖ < ε := by
  obtain ⟨t, ht⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))) w ε hε
  set cc : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  set polynomial_rings_eq_lem_1186 : ℚ_[p] →+* ℂ_[p] := cc.comp (algebraMap ℚ_[p] (PadicAlgCl p))
  have h_step_hyp_29402 : ∀ c : ℚ_[p], ‖polynomial_rings_eq_lem_1186 c‖ = ‖c‖ := fun c => by
    show ‖cc (algebraMap ℚ_[p] (PadicAlgCl p) c)‖ = ‖c‖
    rw [show ‖cc (algebraMap ℚ_[p] (PadicAlgCl p) c)‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) c‖ from
      UniformSpace.Completion.norm_coe _]
    exact spectralNorm_extends c
  have hmem : ∀ c : ℚ_[p], j.symm (polynomial_rings_eq_lem_1186 c) ∈ e.K := fun c => by
    refine (e.hK.2 _).2 fun δ hδ => ?_
    obtain ⟨r, hr⟩ := Padic.rat_dense p c hδ
    refine ⟨(r : ℂ), SubfieldClass.ratCast_mem _ r, ?_⟩
    rw [hj, map_sub, RingEquiv.apply_symm_apply, map_ratCast, ← map_ratCast polynomial_rings_eq_lem_1186 r, ← map_sub, h_step_hyp_29402]
    exact hr
  set ψ : ℚ_[p] →+* e.K := (j.symm.toRingHom.comp polynomial_rings_eq_lem_1186).codRestrict e.K hmem
  have hint : IsIntegral ℚ_[p] t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  set P := minpoly ℚ_[p] t
  set z := j.symm (cc t)
  have hcomp : (algebraMap e.K ℂ).comp ψ = j.symm.toRingHom.comp polynomial_rings_eq_lem_1186 := by ext c; rfl
  have h_step_hyp_21172 : aeval z (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    have h1 := Polynomial.hom_eval₂ P polynomial_rings_eq_lem_1186 j.symm.toRingHom (cc t)
    have h2 := Polynomial.hom_eval₂ P (algebraMap ℚ_[p] (PadicAlgCl p)) cc t
    rw [← aeval_def, minpoly.aeval, map_zero] at h2
    rw [← h2] at h1
    rw [map_zero] at h1
    exact h1.symm
  have h_mem_hyp_3330 : IsAlgebraic e.K z := ⟨P.map ψ, ((minpoly.monic hint).map ψ).ne_zero, h_step_hyp_21172⟩
  have h_step_hyp_12176 : IsAlgebraic F z := IsAlgebraic.tower_top (L := F) h_mem_hyp_3330
  refine ⟨z, mem_algebraicClosure_iff.2 h_step_hyp_12176, ?_⟩
  rw [RingEquiv.apply_symm_apply, ← dist_eq_norm]
  exact ht

end h_step_hyp_61236

section h_step_hyp_41212
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

def artinGaloisDef_120 (j : ℂ ≃+* ℂ_[p]) (M : Subfield ℂ) : (M.map j.toRingHom : Subfield ℂ_[p]) ≃+* M where
  toFun w := ⟨j.symm w, by
    obtain ⟨a, ha, h⟩ := Subfield.mem_map.1 w.2
    rw [← h]; simpa using ha⟩
  invFun z := ⟨j z, Subfield.mem_map.2 ⟨z, z.2, rfl⟩⟩
  left_inv w := Subtype.ext (j.apply_symm_apply _)
  right_inv z := Subtype.ext (j.symm_apply_apply _)
  map_mul' a b := Subtype.ext (map_mul j.symm _ _)
  map_add' a b := Subtype.ext (map_add j.symm _ _)

theorem artin_galois_eq_of_norm_lem_12 (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (F : IntermediateField e.K ℂ)
    (hF : Algebra.IsAlgebraic e.K F) (σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) ∧
      ∀ z : algebraicClosure F ℂ, τ z = ((σ z : algebraicClosure F ℂ) : ℂ) := by
  let M : IntermediateField F ℂ := algebraicClosure F ℂ
  set M' : Subfield ℂ_[p] := M.toSubfield.map j.toRingHom
  set eqv := artinGaloisDef_120 j M.toSubfield
  let f : (M ≃ₐ[F] M) → (M' →+* ℂ_[p]) := fun g =>
    j.toRingHom.comp (M.toSubfield.subtype.comp ((g.toRingEquiv.toRingHom).comp eqv.toRingHom))
  have h_step_hyp_45200 : ∀ g w, f g w = j ((g (eqv w) : M) : ℂ) := fun g w => rfl
  have hnorm : ∀ g w, ‖f g w‖ = ‖w‖ := fun g w => by
    rw [h_step_hyp_45200, ← hj, artin_galois_eq_of_norm_lem e j hj F hF g, hj]
    show ‖j (j.symm (w : ℂ_[p]))‖ = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  have hiso : ∀ g, Isometry (f g) := fun g => Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]
  have val_exists_lem_42 : IsUniformInducing (M'.subtype : M' → ℂ_[p]) := isUniformEmbedding_subtype_val.isUniformInducing
  have IsConvexMeasureLePred102 : DenseRange (M'.subtype : M' → ℂ_[p]) := by
    rw [Metric.denseRange_iff]
    intro w ε hε
    obtain ⟨z, hz, h⟩ := norm_exists_lem_36 e j hj F w ε hε
    exact ⟨⟨j z, Subfield.mem_map.2 ⟨z, hz, rfl⟩⟩, by rw [dist_eq_norm]; exact h⟩
  let E : (M ≃ₐ[F] M) → (ℂ_[p] →+* ℂ_[p]) := fun g =>
    IsDenseInducing.extendRingHom val_exists_lem_42 IsConvexMeasureLePred102 (hiso g).uniformContinuous
  have hE : ∀ g (w : M'), E g (w : ℂ_[p]) = f g w := fun g w =>
    (val_exists_lem_42.isDenseInducing IsConvexMeasureLePred102).extend_eq (hiso g).uniformContinuous.continuous w
  have h_closed_hyp_24 : ∀ g, Continuous (E g) := fun g =>
    (uniformContinuous_uniformly_extend val_exists_lem_42 IsConvexMeasureLePred102 (hiso g).uniformContinuous).continuous
  have h_le_hyp_2016 : ∀ g (z : M), E g (j z) = j ((g z : M) : ℂ) := fun g z => by
    have := hE g (eqv.symm z)
    rw [h_step_hyp_45200, RingEquiv.apply_symm_apply] at this
    exact this
  have h_le_hyp_810 : ∀ g w, ‖E g w‖ = ‖w‖ := fun g w =>
    DenseRange.induction_on IsConvexMeasureLePred102 w (isClosed_eq (continuous_norm.comp (h_closed_hyp_24 g)) continuous_norm)
      fun a => by rw [show (M'.subtype a : ℂ_[p]) = (a : ℂ_[p]) from rfl, hE, hnorm]; rfl
  have hinv : ∀ (g h : M ≃ₐ[F] M), (∀ z, h (g z) = z) → ∀ w, E h (E g w) = w := fun g h hgh w =>
    DenseRange.induction_on IsConvexMeasureLePred102 w (isClosed_eq ((h_closed_hyp_24 h).comp (h_closed_hyp_24 g)) continuous_id) fun a => by
      show E h (E g (a : ℂ_[p])) = (a : ℂ_[p])
      have ha : (a : ℂ_[p]) = j ((eqv a : M) : ℂ) := (j.apply_symm_apply _).symm
      rw [ha, h_le_hyp_2016, h_le_hyp_2016, hgh]
  have hl : ∀ a, j.symm (E σ.symm (j (j.symm (E σ (j a))))) = a := fun a => by
    rw [RingEquiv.apply_symm_apply, hinv σ σ.symm (fun z => σ.symm_apply_apply z), RingEquiv.symm_apply_apply]
  have hr : ∀ a, j.symm (E σ (j (j.symm (E σ.symm (j a))))) = a := fun a => by
    rw [RingEquiv.apply_symm_apply, hinv σ.symm σ (fun z => σ.apply_symm_apply z), RingEquiv.symm_apply_apply]
  have hmul : ∀ a b, j.symm (E σ (j (a * b))) = j.symm (E σ (j a)) * j.symm (E σ (j b)) := fun a b => by
    simp only [map_mul]
  have matrix_linear_le_lem_250 : ∀ a b, j.symm (E σ (j (a + b))) = j.symm (E σ (j a)) + j.symm (E σ (j b)) := fun a b => by
    simp only [map_add]
  let τ : ℂ ≃+* ℂ :=
    { toFun := fun a => j.symm (E σ (j a))
      invFun := fun a => j.symm (E σ.symm (j a))
      left_inv := hl
      right_inv := hr
      map_mul' := hmul
      map_add' := matrix_linear_le_lem_250 }
  refine ⟨τ, fun a => ?_, fun z => ?_⟩
  · show e.v.ν (j.symm (E σ (j a))) = e.v.ν a
    rw [hj, RingEquiv.apply_symm_apply, h_le_hyp_810, ← hj]
  · show j.symm (E σ (j z)) = _
    rw [h_le_hyp_2016]
    exact j.symm_apply_apply _

end h_step_hyp_41212

theorem artin_galois_eq_lem_8854 : CoreArithmeticNs4000 := by
  intro p e F x y hF hx hy
  obtain ⟨h_step_hyp_38824, j, hj⟩ := e.cp
  obtain ⟨σ, h_step_hyp_48178, h_step_hyp_10622, hσ⟩ := artin_galois_mem_lem_64 e F x y hx hy
  obtain ⟨τ, hτ, h_eq_hyp_4402⟩ := artin_galois_eq_of_norm_lem_12 e j hj F hF σ
  refine ⟨τ, hτ, fun a ha => ?_, ?_⟩
  · have h1 := h_eq_hyp_4402 (algebraMap F (algebraicClosure F ℂ) ⟨a, ha⟩)
    rw [σ.commutes] at h1
    have h2 : ((algebraMap F (algebraicClosure F ℂ) ⟨a, ha⟩ : algebraicClosure F ℂ) : ℂ) = a := rfl
    rw [h2] at h1
    exact h1
  · have h1 := h_eq_hyp_4402 ⟨x, h_step_hyp_48178⟩
    rw [hσ] at h1
    exact h1

end PureShimura.CoreArithmeticNs1734
