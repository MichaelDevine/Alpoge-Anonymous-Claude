import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly123
import Proofs.Polynomial.PolyMatrixRingHom2
import Proofs.MvPolynomial.MvpolyPolyLocalization2
import Proofs.NumberField.NumberFieldMvpolyPolyEq15
import Proofs.NumberField.NumberFieldPlaceMvpolyLe24

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial IntermediateField Module
open AuxNs5932 (aux_sym_4014 AuxStruct209)
open D (AuxStruct153 AuxNs781 aux_sym_3706 mvpolyPolyAevalDef_23 aux_decl_179)

namespace AuxNs3519
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

theorem alg_hom_eval_of_ring_hom_lem_2 (C : AuxStruct209 Ω) (i : K →+* aux_sym_4014) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t) s) =
      (aux_decl_179 P).eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (aux_decl_179 P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [aux_decl_179, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have aux_sym_7858 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, aux_sym_7858, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.fld_1546, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem le_of_number_field_lem_27 [NumberField K] {F : AuxStruct153 K} {n : ℕ} (hF : F.IsHomogeneous n) : D.auxDef_24 (mvpolyPolyAevalDef_23 F) ≤ D.mvpolyCoeffSumDef F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.AuxNs6790.aux_sym_7882 hF hm
    have h2 := D.AuxNs6790.aux_sym_7882 hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have aux_sym_8282 : ∀ j, (mvpolyPolyAevalDef_23 F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.coeff_sum_eq_lem_9, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (mvpolyPolyAevalDef_23 F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, aux_sym_8282] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.AuxNs6858.aux_le_lem_1098 _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [aux_sym_8282, Finset.sum_eq_single_of_mem m hm fun m' hm' aux_sym_8036 => if_neg fun h => aux_sym_8036 (hinj hm' hm h.symm), if_pos rfl]

theorem aux_sym_172 (i : K →+* aux_sym_4014) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : AuxStruct209 Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (aux_sym_8921 : G.natDegree = C.aux_sym_327) (h2 : 2 ≤ C.aux_sym_327) (aux_sym_1270 : aux_sym_4014⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : aux_sym_4014[X], B ≠ 0 → (Algebra.norm aux_sym_4014⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.aux_sym_327 < B.natDegree) :
    aux_sym_2804 G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ aux_sym_2804 G (derivative G) →
      h ∣ aux_sym_2804 G ((l : K[X][X]) * derivative G - aux_decl_179 G) → h.natDegree + C.aux_sym_327 < (aux_sym_2804 G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional aux_sym_4014⟮C.t⟯ Ω := C.finite
  let h_step_20216 : K[X] →+* aux_sym_4014⟮C.t⟯ := eval₂RingHom ((algebraMap aux_sym_4014 aux_sym_4014⟮C.t⟯).comp i) (AdjoinSimple.gen aux_sym_4014 C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t with h_step_40154
  have hψ : (algebraMap aux_sym_4014⟮C.t⟯ Ω).comp h_step_20216 = ψ := Polynomial.ringHom_ext (fun r => by simp [h_step_20216, ψ]) (by simp [h_step_20216, ψ])
  have aux_sym_398 : ∀ P : K[X][X], aeval s (P.map h_step_20216) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : aux_sym_4014⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact aux_sym_1270)
  have hsi : IsIntegral aux_sym_4014⟮C.t⟯ s := .of_finite _ s
  have aux_sym_2099 : G.map h_step_20216 = minpoly aux_sym_4014⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map h_step_20216)
      (minpoly.dvd _ s (by rw [aux_sym_398]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, aux_sym_8921, ← this]
    rfl
  have hnorm : ∀ p : aux_sym_4014⟮C.t⟯[X], Algebra.norm aux_sym_4014⟮C.t⟯ (AdjoinRoot.mk (minpoly aux_sym_4014⟮C.t⟯ s) p) =
      Algebra.norm aux_sym_4014⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly aux_sym_4014⟮C.t⟯ s) ≃ₐ[aux_sym_4014⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], h_step_20216 (aux_sym_2804 G H) = Algebra.norm aux_sym_4014⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [aux_sym_2804, D.norm_of_poly_ring_hom_lem_2 h_step_20216 hm, aux_sym_2099, hnorm, aux_sym_398]
  have hd := alg_hom_eval_of_ring_hom_lem_2 C i s G
  rw [← h_step_40154, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - aux_decl_179 G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← aux_sym_398, ← derivative_map, aux_sym_2099]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : h_step_20216 (aux_sym_2804 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((h_step_20216 P : aux_sym_4014⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - aux_decl_179 G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have aux_sym_1068 := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have aux_sym_8602 : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have aux_sym_6142 : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero aux_sym_6142) (by rw [← hρ, ← hρ, aux_sym_1068]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul aux_sym_8602 aux_sym_6142]
    omega
  · let _ : Algebra K aux_sym_4014 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] aux_sym_4014 := IsAlgClosed.lift
    let h_step_55086 : (AlgebraicClosure K)[X] →+* aux_sym_4014⟮C.t⟯ :=
      eval₂RingHom ((algebraMap aux_sym_4014 aux_sym_4014⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen aux_sym_4014 C.t)
    have hcomp : h_step_55086.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = h_step_20216 := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [h_step_55086, h_step_20216])
      simp only [h_step_55086, h_step_20216, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map h_step_55086 _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, aux_sym_2099]
    exact minpoly.irreducible hsi

end AuxNs3519

theorem aux_lem_24512 : AuxNs3519 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF aux_sym_1270 hs hR
  have hs' : (aux_sym_3706 G).eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp i) C.t) s = 0 := by
    rw [aux_sym_3706, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := AuxNs3519.aux_sym_172 i C s l (D.poly_lem_45 hF) (D.poly_eq_lem_105 hF) h2 aux_sym_1270 hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.aux_sym_327 - j)) := fun j => by
    rcases le_or_gt j C.aux_sym_327 with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.poly_lem_45 hF, D.poly_eq_lem_105 hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.coeff_eq_lem_86]
    exact D.poly_le_lem_115 (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.AuxNs6858.aux_le_lem_1098 _)
    rw [D.coeff_eq_lem_86]
    exact AuxNs3519.le_of_number_field_lem_27 (hhom j)
  · rw [D.aux_sym_7609, aux_sym_3706, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end aux_sym_5167.AuxNs4750
