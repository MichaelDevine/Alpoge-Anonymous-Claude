import Proofs.NumberField.NumberFieldPlaceMatrix61
import Proofs.NumberField.NumberFieldMatrixDetEq22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Module aux_sym_6671.L aux_sym_6671.Top.U NumberField aux_sym_6671.E.AuxNs2752

theorem aux_lem_25542 : numberFieldMatrixDetDef_18 := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := aux_sym_3892.2 c
  obtain ⟨m, P, hm, h⟩ := aux_sym_5846 c id
  obtain ⟨L', l⟩ := h.aux_decl_27
  obtain ⟨ω, hω⟩ := h.aux_sym_165
  obtain ⟨ι, hι⟩ := h.aux_sym_850 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ aux_sym_8060 D₀.L) => h.aux_sym_283 l hι p
  have gen : ∀ f x, P *ᵥ Top.U.aux_sym_10744 F (ω f *ᵥ aux_sym_3395 ι *ᵥ x) = ε *ᵥ (f • Top.U.aux_sym_10744 F x) := fun f x => by
    rw [← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have aux_sym_7769 : ∀ x w, P *ᵥ Top.U.aux_sym_10744 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ aux_sym_3395 ι *ᵥ Pi.single i 1 := fun x w q => h.aux_eq_lem_2303 (by
    rw [show Top.U.aux_sym_10744 F (∑ i, ω (w i) *ᵥ aux_sym_3395 ι *ᵥ Pi.single i 1) = ∑ i, Top.U.aux_sym_10744 F (ω (w i) *ᵥ aux_sym_3395 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.aux_sym_10744, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, aux_eq_lem_8214])
  have dq := fun x => aux_sym_7769 x (P *ᵥ Top.U.aux_sym_10744 F x) (by rw [mulVec_mulVec, h.aux_sym_35])
  have aux_sym_7403 : ∀ x, P * aux_sym_3042 F (ad L' ℚ (aux_sym_3395 ι *ᵥ x)) = aux_sym_3042 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← aux_eq_lem_13835, l, ← aux_sym_2247, mulVec_mulVec, hι, h.aux_eq_lem_6572, aux_eq_lem_13835]
  have aux_sym_2211 : ∀ x, aux_sym_3395 ι * ad D₀.L ℚ x = ad L' ℚ (aux_sym_3395 ι *ᵥ x) * aux_sym_3395 ι := fun x => h.of_matrix_lem_155 (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7403, Matrix.mul_assoc _ P, hι, ← aux_eq_lem_13835, aux_sym_3892.1 c])
  have ker := (s.2 (LinearMap.ker (aux_sym_3395 ι).mulVecLin) fun x y (e : aux_sym_3395 ι *ᵥ y = 0) => show aux_sym_3395 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, aux_sym_2211, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show aux_sym_3395 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_eq_zero_lem_18, Matrix.mul_zero])
  have h_step_50691 : ∀ (f : F) (A : aux_sym_5046 m ℚ), P * aux_sym_3042 F A = f • P → A ∈ aux_decl_138 L' ℚ := fun f A e => aux_sym_3892.2 fun z => h.of_matrix_lem_155 (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← aux_eq_lem_13835, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have aux_sym_1860 := fun f => h_step_50691 f _ (hω f)
  have cn : ∀ ψ ∈ aux_decl_138 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * aux_sym_3042 F (ψ * aux_sym_3395 ι) ∈ aux_decl_138 D₀.L F := aux_mem_lem_221 fun x => by
      rw [Matrix.mul_assoc, ← eq_of_matrix_lem_643, Matrix.mul_assoc, aux_sym_2211, ← Matrix.mul_assoc ψ, aux_sym_3892.1 a, Matrix.mul_assoc, eq_of_matrix_lem_643,
        ← Matrix.mul_assoc, aux_sym_7403, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (aux_sym_3892.1 b)
    rw [← Matrix.mul_assoc, h.aux_sym_35, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← eq_of_matrix_lem_643] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, aux_eq_lem_2951 (pt _ D₀.mem) (aux_sym_1860 t) (aux_sym_1860 _), aux_eq_lem_2951 (pt _ D₀.mem) a (aux_sym_1860 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.of_matrix_lem_155 q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.aux_sym_850 (f • P₀)
  replace hO (f : 𝓞 F) : P * aux_sym_3042 F (aux_sym_3395 (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (aux_sym_10762 F) _ _)
  have aux_sym_2279 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨aux_lem_27038 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, aux_sym_2211, fun y a => aux_mem_lem_231 pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨aux_sym_2279 (h.of_matrix_lem_155 ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.aux_sym_35,
    (congrArg _ (eq_of_matrix_lem_232 ι).symm).trans hι, l, fun f => ⟨ω f, aux_sym_3892.1 (aux_sym_1860 f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ aux_sym_4713 ((⊥ : aux_sym_5898 m).comap (aux_sym_3395 ι).mulVecLin) := comap_iff_of_matrix_lem.2 ((show aux_sym_4062 (aux_sym_3395 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (aux_lem_31391 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, aux_sym_3892.1 (aux_sym_1860 _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (aux_sym_3892.1 (aux_mem_lem_1184 (R := F) (aux_sym_3892.2 u)))
    refine ⟨ω t, aux_sym_3892.1 (aux_sym_1860 t), h.of_matrix_lem_155 (A := aux_sym_3395 ι * a) (B := ω t * aux_sym_3395 ι) ?_⟩
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * aux_sym_3042 F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (aux_sym_10762 F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, aux_decl_370, aux_decl_370, eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, aux_sym_3042, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [aux_sym_341, aux_eq_lem_9661, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, sum_eq_of_matrix_lem_35, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * aux_sym_3042 F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (aux_sym_2279 (by rw [aux_decl_370, aux_decl_370, aux_decl_282]; exact aux_sym_3892.1 (h_step_50691 _ _ (hO _)) _))
  · have := h.aux_sym_130 l (Pi.single i 1) (Pi.single k 1)
    rw [aux_eq_lem_8214, aux_eq_lem_8214, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← aux_eq_lem_5615 (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := of_trace_lem_2 (t := (aux_sym_9261 D₀.L F *ᵥ P *ᵥ Top.U.aux_sym_10744 F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.aux_sym_1139 (Pi.single i b)
      rw [show aux_sym_10762 F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (aux_sym_9261 L' ℤ).col k, by rw [← h.aux_decl_343 l hu, mulVec_single_one]; simp [dotProduct, aux_sym_7755, aux_sym_9261]⟩
    rw [aux_eq_lem_8214, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem aux_sym_8339 (hA : aux_sym_9078.F.auxDef_11238) : numberFieldFinrankComplexDef_4 := aux_lem_1644 hA aux_lem_25542
end aux_sym_6671.aux_sym_6929.aux_sym_4990
