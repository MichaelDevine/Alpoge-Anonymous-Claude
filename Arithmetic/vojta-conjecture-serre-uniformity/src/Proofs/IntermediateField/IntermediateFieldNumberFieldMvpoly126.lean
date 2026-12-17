import Proofs.MvPolynomial.MvpolyPolyRingHom67
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly90

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs1290
open NumberField Polynomial IntermediateField Module AuxNs5932 D

def aux_sym_5095 {R : Type} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem eq_of_poly_lem_77 {R : Type} [CommRing R] (p : R[X][X]) : aux_sym_7834 (aux_sym_5095 p) = p := by
  have h : (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]).comp aux_sym_5095 = RingHom.id _ := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [aux_sym_5095]
  exact DFunLike.congr_fun h p

variable {K : Type} [Field K] [NumberField K]

theorem mvpoly_ring_hom_eq_lem_8 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (f : 𝓞 K →+* aux_sym_4014) (g : (𝓞 K)[X][X]) (Q : Fin 2 → Ω) :
    MvPolynomial.aeval Q (aux_sym_5095 (g.map (mapRingHom f))) = g.eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp f) (Q 0)) (Q 1) := by
  have h : (MvPolynomial.aeval Q).toRingHom.comp (aux_sym_5095.comp (mapRingHom (mapRingHom f))) =
      eval₂RingHom (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp f) (Q 0)) (Q 1) := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [aux_sym_5095]
  exact DFunLike.congr_fun h g

def auxDef_363 (κ : ℕ) (A : aux_sym_4014) (hA : A ≠ 0) : MvPolynomial (Fin 2) aux_sym_4014 ≃ₐ[aux_sym_4014] MvPolynomial (Fin 2) aux_sym_4014 :=
  have h_step_41257 : (MvPolynomial.C A * MvPolynomial.C A⁻¹ : MvPolynomial (Fin 2) aux_sym_4014) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hA, map_one]
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + (κ : MvPolynomial (Fin 2) aux_sym_4014) * MvPolynomial.C A⁻¹ * MvPolynomial.X 1,
      MvPolynomial.C A⁻¹ * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - (κ : MvPolynomial (Fin 2) aux_sym_4014) * MvPolynomial.X 1,
      MvPolynomial.C A * MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        ring
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) aux_sym_4014) * h_step_41257)
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        linear_combination ((κ : MvPolynomial (Fin 2) aux_sym_4014) * MvPolynomial.X 1) * h_step_41257
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) aux_sym_4014) * h_step_41257)

theorem eval_of_mvpoly_ring_hom_lem_4 (f : 𝓞 K →+* aux_sym_4014) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (N κ : ℕ) (hN : 1 ≤ N)
    (hG : G₀.totalDegree ≤ N) (hA : f ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) ≠ 0)
    (hirr : Irreducible (MvPolynomial.map f G₀)) :
    Irreducible (aux_sym_5095 ((aux_sym_4519 G₀ N ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) := by
  set A := f ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) with h_step_53407
  have heq : aux_sym_5095 ((aux_sym_4519 G₀ N ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f)) =
      MvPolynomial.C (A ^ (N - 1)) * auxDef_363 κ A hA (MvPolynomial.map f G₀) := by
    refine MvPolynomial.funext fun P ↦ ?_
    have h1 : MvPolynomial.eval P (aux_sym_5095 ((aux_sym_4519 G₀ N ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) =
        (aux_sym_4519 G₀ N ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) κ).eval₂ (eval₂RingHom f (P 0)) (P 1) :=
      mvpoly_ring_hom_eq_lem_8 (Ω := aux_sym_4014) f (aux_sym_4519 G₀ N ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) κ) P
    rw [h1, map_mul, MvPolynomial.eval_C]
    have h2 := mvpoly_ring_hom_eq_lem_17 f G₀ N (κ : 𝓞 K) hN hG (P 0) (A⁻¹ * P 1)
    rw [← h_step_53407, mul_inv_cancel_left₀ hA] at h2
    have h3 : MvPolynomial.eval P (auxDef_363 κ A hA (MvPolynomial.map f G₀)) =
        MvPolynomial.eval₂ f ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] G₀ := by
      have h4 : (MvPolynomial.eval P).comp (auxDef_363 κ A hA : MvPolynomial (Fin 2) aux_sym_4014 →ₐ[aux_sym_4014] _).toRingHom =
          MvPolynomial.eval ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
        · simp [auxDef_363]
        · fin_cases j
          · simp [auxDef_363]
            ring
          · simp [auxDef_363]
      have h5 := DFunLike.congr_fun h4 (MvPolynomial.map f G₀)
      simp only [RingHom.coe_comp, Function.comp_apply] at h5
      rw [MvPolynomial.eval_map] at h5
      exact h5
    rw [h3]
    have hNN : A ^ N = A * A ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNN, mul_assoc] at h2
    exact mul_left_cancel₀ hA h2
  rw [heq]
  refine (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)).map MvPolynomial.C)).mpr ?_
  exact (MulEquiv.irreducible_iff (auxDef_363 κ A hA)).mpr hirr

theorem aux_lem_22710 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (f : 𝓞 K →+* aux_sym_4014) (g : (𝓞 K)[X][X])
    (h_step_16576 : g.Monic) (x y : Ω) (A : aux_sym_4014) (hA : A ≠ 0) (κ : ℕ) (hx : Transcendental aux_sym_4014 x)
    (aux_sym_1515 : g.eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp f) (x - κ * y)) (algebraMap aux_sym_4014 Ω A * y) = 0) :
    Transcendental aux_sym_4014 (x - κ * y) := by
  intro halg
  have hint : IsIntegral aux_sym_4014 (x - κ * y) := halg.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic aux_sym_4014⟮x - κ * y⟯
  have hmem : x - κ * y ∈ (⊥ : IntermediateField aux_sym_4014 Ω) := hbot ▸ IntermediateField.mem_adjoin_simple_self aux_sym_4014 _
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hcomp : ((algebraMap aux_sym_4014 Ω).comp (evalRingHom b)).comp (mapRingHom f) =
      eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp f) (x - κ * y) := by
    refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [← hb]
  have hq : ((g.map (mapRingHom f)).map (evalRingHom b)).Monic := (h_step_16576.map _).map _
  have hqz : aeval (algebraMap aux_sym_4014 Ω A * y) ((g.map (mapRingHom f)).map (evalRingHom b)) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact aux_sym_1515
  have h1 : IsAlgebraic aux_sym_4014 (algebraMap aux_sym_4014 Ω A * y) := ⟨_, hq.ne_zero, hqz⟩
  have hy : IsIntegral aux_sym_4014 y := by
    have h := (isIntegral_algebraMap (R := aux_sym_4014) (A := Ω) (x := A⁻¹)).mul h1.isIntegral
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  apply hx
  have hxe : x = algebraMap aux_sym_4014 Ω b + algebraMap aux_sym_4014 Ω (κ : aux_sym_4014) * y := by rw [hb, map_natCast]; ring
  rw [hxe]
  exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hy)).isAlgebraic

theorem alg_hom_eq_lem_189 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω) (A : aux_sym_4014) (hA : A ≠ 0) (κ : ℕ)
    (hgen : aux_sym_4014⟮x, y⟯ = ⊤) : aux_sym_4014⟮x - κ * y, algebraMap aux_sym_4014 Ω A * y⟯ = ⊤ := by
  set L := aux_sym_4014⟮x - κ * y, algebraMap aux_sym_4014 Ω A * y⟯
  have ht : x - κ * y ∈ L := subset_adjoin _ _ (by simp)
  have hay : algebraMap aux_sym_4014 Ω A * y ∈ L := subset_adjoin _ _ (by simp)
  have hyL : y ∈ L := by
    have h := mul_mem (IntermediateField.algebraMap_mem L A⁻¹) hay
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  have hxL : x ∈ L := by
    have h := add_mem ht (mul_mem (IntermediateField.natCast_mem L κ) hyL)
    rwa [sub_add_cancel] at h
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

end aux_sym_5167.AuxNs4750.AuxNs1290
