import Proofs.NumberField.NumberFieldMatrixDet63
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.E.AuxNs2752
open Matrix Module aux_sym_6671.L aux_sym_6671.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {ε : aux_sym_5046 n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem eq_of_ring_hom_lem_161 (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (aux_sym_3042 F A).map f = aux_sym_3042 ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem of_ring_hom_lem_126 (f : F →+* ℝ) (l : aux_sym_10518 L' L P) : aux_sym_10518 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * aux_sym_5248 L' ℝ (Pi.single i 1) = aux_sym_5248 L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_2050] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem aux_lem_1224 [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem AuxStruct24.aux_sym_283 [IsTotallyReal F] (h : AuxStruct24 L ε P) (l : aux_sym_10518 L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * aux_sym_3042 F ι = ε)
    {y : aux_sym_3583 n ℝ} (p : y ∈ aux_sym_8060 L) : aux_sym_3042 ℝ ι *ᵥ y ∈ aux_sym_8060 L' := by
  obtain ⟨ρ, hρ⟩ := aux_lem_1224 (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (aux_sym_3042 ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ AuxNs2752.aux_decl_138 L ℝ := aux_mem_lem_221 fun x => by
      rw [← eq_of_ring_hom_lem_161 f, ← Matrix.map_mul, ← Matrix.map_mul, ← aux_eq_lem_13835, aux_sym_3892.1 h.cf]
    rw [of_ring_hom_lem_126 f l, mulVec_mulVec, ← eq_of_ring_hom_lem_161 f, ← Matrix.map_mul, e, aux_eq_lem_2242 c, aux_sym_3892.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.aux_sym_35]
  have aux_sym_9569 : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (aux_sym_3042 ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : aux_sym_9261 L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * aux_sym_9261 L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.aux_sym_130 l (Pi.single i 1) (Pi.single j 1)
    rw [aux_eq_lem_8214, aux_eq_lem_8214, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show aux_sym_9261 L' ℝ i j = ((aux_sym_9261 L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, aux_sym_9261]
  have d : (aux_sym_9261 L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (aux_sym_9261 L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (aux_sym_9261 L' ℤ)).trans z))))
  have aux_sym_9285 : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (aux_sym_9285 _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, aux_sym_9569, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(aux_sym_9261 L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (aux_sym_3042 ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, aux_sym_9569, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (aux_sym_9285 u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem AuxStruct24.aux_sym_165 (h : AuxStruct24 L ε P) : ∃ ω : F →+* aux_sym_5046 m ℚ, ∀ f, P * aux_sym_3042 F (ω f) = f • P := by
  choose ω e using fun f : F => h.aux_lem_9409 (f • P)
  simp only [Matrix.mul_smul, h.aux_sym_35] at e
  exact ⟨⟨⟨⟨ω, h.of_matrix_lem_155 (by rw [e, one_smul, aux_eq_lem_9661, Matrix.mul_one])⟩, fun a b => h.of_matrix_lem_155 (by
      rw [e, eq_of_matrix_lem_643, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.of_matrix_lem_155 (by rw [e, zero_smul, matrix_eq_zero_lem_18, Matrix.mul_zero]),
    fun a b => h.of_matrix_lem_155 (by
      rw [e, show aux_sym_3042 F (ω a + ω b) = aux_sym_3042 F (ω a) + aux_sym_3042 F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem aux_lem_27038 {D : AuxStruct54} (aux_sym_3129 : D.y₀ ≠ 0) (c : ∀ a ∈ aux_decl_138 D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.auxDef_194 D := ⟨aux_sym_3129, fun U s => by
  obtain ⟨N, v, p⟩ := aux_exists_lem_403 (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => aux_lem_33201.2 fun φ => by
    rw [aux_eq_lem_3564]; exact s _ x a⟩
  obtain ⟨aux_sym_3759, q⟩ := aux_sym_2902.aux_iff_lem_1277.1 p
  have m : aux_sym_2902.aux_sym_3395 v ∈ aux_decl_138 D.L ℚ := aux_sym_3892.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (aux_sym_2902.aux_le_lem_10687 p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (aux_sym_2902.aux_sym_3395 v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * aux_sym_2902.aux_sym_3395 v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - aux_sym_2902.aux_sym_3395 v) *ᵥ a -
        ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - aux_sym_2902.aux_sym_3395 v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (aux_sym_2902.aux_iff_lem_1116.2 fun x b => ?_) (q _).2
    rw [aux_sym_2902.aux_decl_12, aux_eq_lem_8861]
    exact neg_eq_zero.2 (aux_sym_2902.aux_iff_lem_1116.1 (q a).2 _ (s z x b))
  by_cases z : aux_sym_2902.aux_sym_3395 v = 0
  · refine .inl (le_bot_iff.1 fun x a => aux_sym_2902.aux_le_lem_10687 p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 aux_sym_3759.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem aux_decl_21 [IsTotallyReal F] {D₀ : AuxStruct54} (s : W.auxDef_194 D₀) (j : aux_sym_5046 D₀.n ℚ → F) (aux_sym_7167 : j 1 = 1)
    (aux_sym_10163 : ∀ a ∈ W.auxDef_2239 D₀, ∀ b ∈ W.auxDef_2239 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* aux_sym_5046 D.n ℚ), W.auxDef_194 D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.aux_sym_8415 D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (aux_sym_9261 D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.auxDef_2239 D ∧
      (∀ a ∈ W.auxDef_2239 D₀, ι * a = ω (j a) * ι) ∧
      Set.range aux_sym_7755 = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : aux_sym_3583 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ aux_sym_7755 x} : Set (aux_sym_3583 D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := aux_decl_110 s j aux_sym_7167 fun a u b v => aux_sym_10163 a (aux_sym_3892.1 u) b (aux_sym_3892.1 v)
  obtain ⟨m, P, hm, h⟩ := aux_sym_5846 c id
  obtain ⟨L', l⟩ := h.aux_decl_27
  obtain ⟨ω, hω⟩ := h.aux_sym_165
  obtain ⟨ι, hι⟩ := h.aux_sym_850 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ aux_sym_8060 D₀.L) => h.aux_sym_283 l hι p
  have gen : ∀ f x, P *ᵥ aux_sym_10744 F (ω f *ᵥ aux_sym_3395 ι *ᵥ x) = ε *ᵥ (f • aux_sym_10744 F x) := fun f x => by
    rw [← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have aux_sym_7769 : ∀ x w, P *ᵥ aux_sym_10744 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ aux_sym_3395 ι *ᵥ Pi.single i 1 := fun x w q => h.aux_eq_lem_2303 (by
    rw [show aux_sym_10744 F (∑ i, ω (w i) *ᵥ aux_sym_3395 ι *ᵥ Pi.single i 1) = ∑ i, aux_sym_10744 F (ω (w i) *ᵥ aux_sym_3395 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [aux_sym_10744, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, aux_eq_lem_8214])
  have dq := fun x => aux_sym_7769 x (P *ᵥ aux_sym_10744 F x) (by rw [mulVec_mulVec, h.aux_sym_35])
  have aux_sym_7403 : ∀ x, P * aux_sym_3042 F (ad L' ℚ (aux_sym_3395 ι *ᵥ x)) = aux_sym_3042 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← aux_eq_lem_13835, l, ← aux_sym_2247, mulVec_mulVec, hι, h.aux_eq_lem_6572, aux_eq_lem_13835]
  have aux_sym_2211 : ∀ x, aux_sym_3395 ι * ad D₀.L ℚ x = ad L' ℚ (aux_sym_3395 ι *ᵥ x) * aux_sym_3395 ι := fun x => h.of_matrix_lem_155 (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_7403, Matrix.mul_assoc _ P, hι, ← aux_eq_lem_13835, aux_sym_3892.1 c])
  have ker := (s.2 (LinearMap.ker (aux_sym_3395 ι).mulVecLin) fun x y (e : aux_sym_3395 ι *ᵥ y = 0) => show aux_sym_3395 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, aux_sym_2211, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show aux_sym_3395 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_eq_zero_lem_18, Matrix.mul_zero])
  have aux_sym_1860 : ∀ f, ω f ∈ aux_decl_138 L' ℚ := fun f => aux_sym_3892.2 fun z => h.of_matrix_lem_155 (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← aux_eq_lem_13835, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have aux_sym_5619 : ∀ ψ ∈ aux_decl_138 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * aux_sym_3042 F (ψ * aux_sym_3395 ι) ∈ aux_decl_138 D₀.L F := aux_mem_lem_221 fun x => by
      rw [Matrix.mul_assoc, ← eq_of_matrix_lem_643, Matrix.mul_assoc, aux_sym_2211, ← Matrix.mul_assoc ψ, aux_sym_3892.1 a, Matrix.mul_assoc, eq_of_matrix_lem_643,
        ← Matrix.mul_assoc, aux_sym_7403, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [aux_eq_lem_2951 D₀.mem b c, ← Matrix.mul_assoc, h.aux_sym_35, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← eq_of_matrix_lem_643] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, aux_eq_lem_2951 (pt _ D₀.mem) (aux_sym_1860 t) (aux_sym_1860 _), aux_eq_lem_2951 (pt _ D₀.mem) a (aux_sym_1860 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.of_matrix_lem_155 q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, aux_sym_3395 ι, (aux_sym_9261 L' ℤ).det.natAbs, ω, aux_lem_27038 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, aux_sym_2211, fun y a => aux_mem_lem_231 pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => aux_sym_5619 ψ (aux_sym_3892.2 a)⟩, fun a u => h.of_matrix_lem_155 ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ aux_sym_4713 ((⊥ : aux_sym_5898 m).comap (aux_sym_3395 ι).mulVecLin) := comap_iff_of_matrix_lem.2 ((show aux_sym_4062 (aux_sym_3395 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (aux_lem_31391 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := aux_sym_5619 a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, aux_sym_3892.1 (aux_sym_1860 _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact aux_sym_3892.1 (aux_sym_1860 f)
  · rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (aux_sym_3892.2 u),
      aux_eq_lem_2951 D₀.mem c (aux_mem_lem_1184 (aux_sym_3892.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [aux_sym_7769 (aux_sym_7755 x) (aux_sym_10762 F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [aux_eq_lem_2050, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (aux_sym_10762 F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [aux_eq_lem_6205]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.aux_sym_1139 fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.aux_eq_lem_2303 (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (aux_sym_7755 x)).symm))⟩
    simp [aux_sym_10744, aux_sym_7755]

theorem aux_sym_1265 : auxDef_6276 := fun D₀ s f => ⟨((aux_sym_9261 D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf aux_sym_7167 aux_sym_10163 => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := aux_decl_21 s j aux_sym_7167 aux_sym_10163
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end aux_sym_6671.E.AuxNs2752
