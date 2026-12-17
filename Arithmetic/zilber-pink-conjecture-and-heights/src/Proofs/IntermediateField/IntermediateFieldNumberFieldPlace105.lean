import Proofs.Matrix.MatrixDetFinrank23
import Proofs.IntermediateField.IntermediateFieldPolyMatrix27
import Proofs.NumberField.NumberFieldMatrixSubmodule8

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix aux_sym_6671.L LieModule LieAlgebra
open aux_sym_6671 Polynomial
theorem aux_lem_31939 (D : AuxStruct54) (hS : W.auxDef_194 D) : aux_sym_4729.AuxNs301.auxDef_13696 D (2 * D.n ^ 2 + 1) := by
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, aux_sym_4296, h_step_48150⟩, ⟨hhom, ⟨N, h_step_55487, h_step_30864⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (aux_sym_9261 D.L ℚ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  have aux_sym_7198 : (aux_sym_9261 D.L ℂ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  obtain ⟨aux_sym_6804, aux_sym_6395, A, -, hA, -⟩ := h_step_30864
  have hs : aux_sym_9784.AuxStruct23 D.L δ 𝔱 := ⟨hk, hhom.1, aux_sym_6395, h_step_48150, aux_sym_4296, hsep, hreg, hn⟩
  have hxp : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := aux_sym_9784.aux_sym_35 h_step_48150 hadm.2.2
  have hu : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := aux_sym_9784.aux_ne_zero_lem_742 δ hl
    exact aux_sym_9784.aux_lem_548 hs x hxp hfix aux_sym_10642 aux_sym_6589
  have hy : aux_sym_9784.aux_sym_10496 D.L δ 𝔱 := ⟨hs, aux_sym_7198, hu⟩
  obtain ⟨r, hr0, h_step_48368, h_step_1802⟩ := aux_sym_9784.aux_sym_81 hA aux_sym_6804 hsep hn hu
  have aux_sym_8921 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => aux_sym_9784.intermediate_field_complex_mem_lem_5 μ h
  have hst : ∀ i, (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map star =
      aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)) := by
    intro i
    rw [show (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map star =
      (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, aux_sym_9784.eq_of_ring_hom_complex_lem_3 hs _ (aux_sym_9784.mem_of_card_lem i),
      aux_sym_9784.eq_of_card_lem_2 hy]
    rfl
  refine ⟨aux_sym_9784.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos aux_sym_6804 hr0, aux_sym_9784.aux_decl_411 hy D.mem⟩, fun i => ?_, ?_⟩, aux_sym_8921, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) := by exact_mod_cast h_step_48368
    have hd : (aux_sym_9784.aux_sym_251 δ).card ≤ D.n := by rw [aux_sym_9784.poly_card_eq_lem_6 δ hsep]; exact     aux_sym_8921
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨aux_sym_9784.complex_mem_lem_12 _, fun p j => ?_, fun p j => aux_sym_9784.mem_of_subfield_complex_lem_13 _ hK (aux_sym_9784.mem_of_card_lem i) p j, fun j => aux_sym_9784.mem_of_subfield_complex_lem_6 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_step_25440 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_step_25440.mul (h_step_1802 _ (aux_sym_9784.mem_of_card_lem i) p j)
    · have hσ : σ (aux_sym_9784.lam δ i) ∈ aux_sym_9784.AuxNs238 δ := by
        refine Finset.mem_erase.2 ⟨fun h => aux_sym_9784.ne_of_card_lem_7 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact aux_sym_9784.mem_of_ring_hom_lem_34 σ.toRingHom (aux_sym_9784.mem_of_card_lem i)
      obtain ⟨j, hj⟩ := aux_sym_9784.eq_of_complex_lem_783 hσ
      refine ⟨j, ?_⟩
      show (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map σ = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ j)
      rw [aux_sym_9784.eq_of_ring_hom_complex_lem_3 hs σ (aux_sym_9784.mem_of_card_lem i), ← hj]
  · intro c a ha hz
    exact aux_sym_9784.aux_sym_8744 (aux_sym_9784.R hy) D.mem (fun i => aux_sym_9784.eq_of_card_lem_28 hy i) hst _ (fun i p j => aux_sym_9784.mem_of_subfield_complex_lem_13 _ hK (aux_sym_9784.mem_of_card_lem i) p j) c a ha hz
  · intro χ hχ
    rw [aux_sym_9784.complex_eq_lem_582, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (aux_sym_9784.aux_lem_24421 hA hχ)
end aux_sym_6671.aux_sym_6929
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix NumberField
open E (AuxStruct297)
open W (auxDef_194 aux_sym_8415)
open aux_sym_10278 (aux_sym_9701)
theorem det_le_lem_18 (hA : aux_sym_9078.F.auxDef_11238) (hB : numberFieldMatrixDetDef_18) : ∀ D, auxDef_194 D → ∀ f, ∃ c ≤ ((aux_sym_9261 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), aux_sym_4729.AuxNs301.auxDef_9547 D f c := by
  classical
  refine fun D h_step_31792 f => ⟨((aux_sym_9261 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), le_rfl, fun F _ ε tr hf aux_sym_9429 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : aux_sym_5046 D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, aux_sym_9429 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, aux_sym_10091, dt, ci⟩, one, e1, e2, aux_sym_2211, om, kl, aux_sym_9054⟩ := hB F D ε h_step_31792
    (fun y => aux_sym_5879 (algebraMap F ℂ) (by rw [aux_decl_370, aux_decl_370, aux_decl_282, hε])) (aux_sym_5879 (algebraMap F ℂ) (by rw [aux_decl_370, id])) (fun z => ε0 (by rw [z, aux_lem_419]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (aux_lem_18597 (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← aux_decl_370] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, aux_sym_5879 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have aux_sym_5336 : (aux_sym_9261 D₁.L ℂ).det ≠ 0 := aux_sym_6671.L.det_ne_zero_lem_7 D₁.mem
  obtain ⟨J, h_step_56065, h_step_38518⟩ : ∃ J, matrixComplexDef_135 F J ∧ aux_sym_9261 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * aux_sym_9261 D.L ℂ :=
    ⟨((aux_sym_9261 D₁.L F)⁻¹ * (Pᵀ * aux_sym_9261 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← aux_eq_lem_5615 (algebraMap F ℂ), ← aux_decl_370, mul_nonsing_inv_cancel_left _ _ (aux_sym_6671.L.det_ne_zero_lem_7 D₁.mem).isUnit, aux_decl_370, aux_eq_lem_5615]; rfl⟩
  have h_step_20903 : matrixComplexDef_135 F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := aux_lem_7641 aux_sym_5336 <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← aux_eq_lem_5615 (x τ), ← aux_decl_370, ← Matrix.mul_assoc, h_step_38518, ← aux_eq_lem_5615 (algebraMap F ℂ), ← transpose_map, ← aux_decl_370, ← aux_decl_370]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : aux_sym_5908) : ∃! τ, τ ∈ Finset.univ.image x ∧ aux_sym_9214 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have aux_sym_10016 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (aux_sym_9261 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← aux_eq_lem_5615 (algebraMap F ℂ), ← aux_decl_370, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (aux_sym_9054 i k).map (algebraMap F ℂ).toIntAlgHom
  have aux_sym_2487 (z) (m : z ∈ F) : ∃ ω ∈ aux_sym_5619 D₁.L ℚ, P.map (algebraMap F ℂ) * aux_sym_9701 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show aux_sym_9701 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← aux_decl_370, h.2]; rfl⟩
  replace aux_sym_2211 := of_ring_hom_lem_126 (algebraMap F ℂ) aux_sym_2211
  replace e1 := (aux_decl_370 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * aux_sym_7081 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, aux_decl_370]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have aux_sym_641 : J * ε' = J := (eq_of_matrix_det_lem_64 aux_sym_5336 h_step_38518 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (aux_eq_lem_10577 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using eq_of_matrix_det_lem_64 aux_sym_5336 h_step_38518 (aux_sym_2211 y) ((aux_sym_6671.L.aux_eq_lem_351 y).trans (mul_neg _ _).symm) ((aux_sym_6671.L.aux_eq_lem_351 _).trans (mul_neg _ _).symm)
  have or (σ : aux_sym_5908) (n : ¬ aux_sym_9214 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := aux_sym_2487 z m
    have p : aux_sym_9701 ω * J = z • J := by
      simpa using eq_of_matrix_det_lem_64 aux_sym_5336 h_step_38518 (A := aux_sym_9701 ω) (A' := aux_sym_9701 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (aux_eq_lem_10577 (aux_lem_18597 (Rat.castHom ℂ) c)) (by simp)
    have p' : aux_sym_9701 ω * J.map σ = σ z • J.map σ := by
      rw [← eq_of_matrix_lem_109 σ, ← aux_decl_370, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have aux_sym_4775 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * aux_sym_7081 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [aux_decl_370, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', aux_lem_13730 e⟩), Matrix.zero_mul], ← eq_of_matrix_complex_lem_172 (aux_lem_18471 h_step_56065 h_step_20903) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, aux_sym_641] at this
  have aux_sym_7980 : J * J' ∈ aux_sym_5619 D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, aux_sym_2211, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have aux_sym_725 : J * J' * J = J := by rw [Matrix.mul_assoc, aux_sym_4775, aux_sym_641]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [aux_sym_2211, mulVec_mulVec, aux_sym_4775, aux_eq_lem_1350 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, aux_sym_4775, aux_eq_lem_1350 hε, ← Matrix.mul_assoc, aux_sym_641]
  have z0 (D : AuxStruct54) : 0 < (aux_sym_9261 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => aux_sym_6671.L.det_ne_zero_lem_7 (R := ℚ) D.mem
    ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (aux_sym_9261 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (aux_sym_9261 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (aux_sym_9261 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨aux_sym_10091.1, aux_sym_10091.2.1, aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1, aux_sym_10091.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), aux_sym_10091.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨aux_sym_4775, aux_sym_641, e1, by rw [Matrix.mul_assoc, e2, aux_sym_641], aux_sym_7980, fun ω c => ?_, fun y => ?_⟩, h_step_56065, h_step_20903,
      of_matrix_complex_lem_110 ?_ (det_of_matrix_complex_lem_4 (L := D₁.L) (d := discr F) fun i j => ?_), of_matrix_complex_lem_110 ?_ (det_of_matrix_complex_lem_4 aux_sym_10016), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (aux_sym_9261 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← aux_sym_725, ← Matrix.mul_assoc, aux_lem_28480 D₁ c aux_sym_7980, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, aux_sym_641]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← aux_eq_lem_1350 aux_sym_7980, mulVec_mulVec, aux_sym_725]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_step_38518, ← aux_sym_6671.L.aux_eq_lem_13520, ← transpose_mul]; exact aux_sym_10016 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end aux_sym_6671.aux_sym_6929.aux_sym_4990
