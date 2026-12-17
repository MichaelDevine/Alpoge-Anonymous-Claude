import Proofs.Matrix.MatrixDetRingHomEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def aux_decl_102 (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem aux_lem_13434 (A : Matrix ι ι R) : aux_decl_102 e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem eq_of_matrix_lem_547 (A : Matrix ι ι R) (i j : μ) : aux_decl_102 e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [aux_lem_13434, one_apply]
theorem eq_of_matrix_lem_166 (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (aux_decl_102 e R A).map f = aux_decl_102 e R' (A.map f) := by
  ext i j; simp only [map_apply, eq_of_matrix_lem_547]; split_ifs <;> simp [h]
theorem eq_of_matrix_lem_689 (A : Matrix ι ι R) : (aux_decl_102 e R A)ᵀ = aux_decl_102 e R Aᵀ := by
  ext i j; simp only [transpose_apply, eq_of_matrix_lem_547, eq_comm]
theorem trace_card_eq_of_matrix_lem (A : Matrix ι ι R) : (aux_decl_102 e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem aux_injective_lem_225 (k : ι → κ) : Function.Injective (aux_decl_102 e R) := fun A B h => by
  ext i j
  simpa [eq_of_matrix_lem_547] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem aux_eq_lem_2232 {A : Matrix ι ι R} (h : IsUnit A.det) : (aux_decl_102 e R A)⁻¹ = aux_decl_102 e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def aux_decl_224 {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem eq_of_matrix_lem_915 (A : Matrix ι ι R) (y : μ → R) (k : κ) : aux_decl_224 e (aux_decl_102 e R A *ᵥ y) k = A *ᵥ aux_decl_224 e y k := by
  ext i
  simp only [aux_decl_224, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [eq_of_matrix_lem_547]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem sum_eq_lem_517 (x y : μ → R) : x ⬝ᵥ y = ∑ k, aux_decl_224 e x k ⬝ᵥ aux_decl_224 e y k := by
  simp only [aux_decl_224, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem of_matrix_lem_8 {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (aux_decl_102 e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem complex_eq_of_matrix_lem_47 (A : Matrix ι ι ℤ) : aux_sym_9701 (aux_decl_102 e ℤ A) = aux_decl_102 e ℂ (aux_sym_9701 A) := eq_of_matrix_lem_166 e _ (map_zero _) A
theorem complex_eq_of_matrix_lem_67 (A : Matrix ι ι ℝ) : aux_sym_267 (aux_decl_102 e ℝ A) = aux_decl_102 e ℂ (aux_sym_267 A) := eq_of_matrix_lem_166 e _ (map_zero _) A
theorem sum_eq_of_matrix_complex_lem_20 (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : aux_sym_165 (aux_decl_102 e ℤ Ω) x y = ∑ k, aux_sym_165 Ω (aux_decl_224 e x k) (aux_decl_224 e y k) := by
  simp only [aux_sym_165, complex_eq_of_matrix_lem_47, sum_eq_lem_517 e, eq_of_matrix_lem_915]
omit [DecidableEq κ] in
theorem aux_lem_12981 (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem of_matrix_lem_208 {N : ℕ} {A B : Matrix ι ι ℤ} (h : aux_sym_2711 N A B) : aux_sym_2711 N (aux_decl_102 e ℤ A) (aux_decl_102 e ℤ B) := fun i j => by
  rw [← map_sub, eq_of_matrix_lem_547]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ h_step_52831 : (ι → ℂ) → ℂ}
  {aux_sym_2771 h_step_3305 : (μ → ℂ) → ℂ}
theorem aux_lem_25952 (D : aux_sym_2482 Ω χ J Θ) (D' : aux_sym_2482 (aux_decl_102 e ℤ Ω) χ' (aux_decl_102 e ℝ J) aux_sym_2771) (h : ∀ m, χ' m = ∏ k, χ (aux_decl_224 e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (aux_decl_224 e y k) = c * aux_sym_2771 y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (aux_decl_224 e y k)) = c • aux_sym_2771 by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [aux_decl_224]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v aux_sym_6589 y => ?_⟩ fun m => iff_of_complex_lem_82.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.aux_sym_5811.1.1.comp (by unfold aux_decl_224; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.aux_sym_5811.1.2 (aux_decl_224 e p k) (aux_decl_224 e q k)
  · rw [sum_eq_of_matrix_complex_lem_20, ← Finset.sum_neg_distrib, Finset.sum_div, aux_lem_12981, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.aux_sym_5811.2 (aux_decl_224 e v k) ?_ (aux_decl_224 e y k)
    rw [← eq_of_matrix_lem_915, ← complex_eq_of_matrix_lem_67, aux_sym_6589]; rfl
  · rw [sum_eq_of_matrix_complex_lem_20, Finset.sum_div, aux_lem_12981, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.eq_of_complex_lem_723 (aux_decl_224 e m k) (aux_decl_224 e y k)
theorem of_matrix_ring_hom_lem_4 {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : AuxNs4148 Ω σ Θ h_step_52831 u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (aux_decl_224 e y k) = c * aux_sym_2771 y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, h_step_52831 (aux_decl_224 e y k) = c * h_step_3305 y) :
    AuxNs4148 (aux_decl_102 e ℤ Ω) σ aux_sym_2771 h_step_3305 fun N => aux_decl_102 e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, aux_sym_6589⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => of_matrix_lem_208 e (h.aux_sym_6375 N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [eq_of_matrix_lem_689, ← map_mul, ← map_mul, ← map_smul]; exact of_matrix_lem_208 e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [complex_eq_of_matrix_lem_47, eq_of_matrix_lem_915]
    exact aux_sym_6589 N N' x y _ ⟨aux_decl_224 e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def aux_sym_2758 : aux_sym_6975 G ≃ aux_sym_6975 g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem eq_of_matrix_lem_936 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    aux_decl_102 (aux_sym_2758 ε) R (fromBlocks a b c d) = fromBlocks (aux_decl_102 ε R a) (aux_decl_102 ε R b) (aux_decl_102 ε R c) (aux_decl_102 ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem aux_eq_lem_10050 (R : Type) [CommRing R] : aux_decl_102 (aux_sym_2758 ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, eq_of_matrix_lem_936, map_zero, map_neg, map_one, J]
theorem complex_eq_lem_561 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_decl_102 ε ℂ τ ∈ aux_sym_5808 G ∧ aux_sym_822 (aux_decl_102 ε ℂ τ) = aux_decl_102 (aux_sym_2758 ε) ℝ (aux_sym_822 τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, eq_of_matrix_lem_689, h.1.eq], by rw [eq_of_matrix_lem_166 ε _ zero_im]; exact of_matrix_lem_8 ε h.2⟩, ?_⟩
  rw [aux_sym_822, aux_sym_822, eq_of_matrix_lem_936, eq_of_matrix_lem_166 ε _ zero_im, eq_of_matrix_lem_166 ε _ zero_re, aux_eq_lem_2232 ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem complex_prod_ne_zero_lem_2 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, auxDef_12410 τ (aux_decl_224 (aux_sym_2758 ε) y k) = c * auxDef_12410 (aux_decl_102 ε ℂ τ) y := by
  refine aux_lem_25952 (aux_sym_2758 ε) (χ' := aux_sym_4076) (aux_sym_3970 l1 h) ?_ fun m => ?_
  · rw [aux_eq_lem_10050, ← (complex_eq_lem_561 ε h).2]; exact aux_sym_3970 l1 (complex_eq_lem_561 ε h).1
  · rw [aux_sym_4076, sum_eq_lem_517 ε, Finset.sum_div, aux_lem_12981]; rfl
theorem complex_of_ring_hom_lem_2 (l1 : AuxNs382) {σ : ℂ ≃+* ℂ} {τ τ' : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (h : AuxNs1714 σ τ τ' u) :
    AuxNs1714 σ (aux_decl_102 ε ℂ τ) (aux_decl_102 ε ℂ τ') fun N => aux_decl_102 (aux_sym_2758 ε) ℤ (u N) := by
  refine iff_of_ring_hom_complex_lem_5.2 ⟨(complex_eq_lem_561 ε h.src).1, (complex_eq_lem_561 ε h.tgt).1, ?_⟩
  rw [← aux_eq_lem_10050 ε]
  exact of_matrix_ring_hom_lem_4 (aux_sym_2758 ε) (iff_of_ring_hom_complex_lem_5.1 h).2.2 (complex_prod_ne_zero_lem_2 ε l1 h.src) (complex_prod_ne_zero_lem_2 ε l1 h.tgt)

theorem aux_eq_lem_8434 (A : AuxNs196 g ℚ) : toR (aux_decl_102 (aux_sym_2758 ε) ℚ A) = aux_decl_102 (aux_sym_2758 ε) ℝ (toR A) := eq_of_matrix_lem_166 _ _ Rat.cast_zero A
theorem aux_eq_lem_4052 (A : AuxNs196 g ℤ) : aux_sym_345 (aux_decl_102 (aux_sym_2758 ε) ℤ A) = aux_decl_102 (aux_sym_2758 ε) ℚ (aux_sym_345 A) := eq_of_matrix_lem_166 _ _ Int.cast_zero A
abbrev aux_sym_5214 : AuxNs196 g ℚ →ₗ⁅ℚ⁆ AuxNs196 G ℚ := (aux_decl_102 (aux_sym_2758 ε) ℚ).toLieHom
theorem aux_lem_7492 (𝔩 : Lie g) : aux_sym_4713 (𝔩.map (aux_sym_5214 ε)) = (aux_sym_4713 𝔩).map (aux_decl_102 (aux_sym_2758 ε) ℝ).toLinearMap := by
  rw [aux_sym_4713, aux_sym_4713, submoduleDef_92, submoduleDef_92, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (aux_eq_lem_8434 ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (aux_eq_lem_8434 ε A).trans b⟩⟩
theorem comap_mem_lem (aux_sym_3490 : aux_sym_1764) (k : aux_sym_6975 g → κ) (𝔥 : Lie G) {Y : AuxNs196 g ℝ} (h : aux_decl_102 (aux_sym_2758 ε) ℝ Y ∈ aux_sym_4713 𝔥) :
    Y ∈ aux_sym_4713 (𝔥.comap (aux_sym_5214 ε)) := by
  have t : aux_sym_4713 (⊤ : Lie g) = ⊤ := by simpa using (aux_sym_3490 g).1 ∅
  have i := (aux_sym_3490 G).1 {𝔥, (⊤ : Lie g).map (aux_sym_5214 ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (aux_sym_5214 ε) = (𝔥.comap (aux_sym_5214 ε)).map (aux_sym_5214 ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, aux_lem_7492, aux_lem_7492, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← aux_injective_lem_225 (aux_sym_2758 ε) k b]
theorem complex_le_lem_2 (aux_sym_3490 : aux_sym_1764) (k : aux_sym_6975 g → κ) {τ : aux_sym_3628 g} {𝔩 : Lie g} (h : AuxNs458 𝔩 τ) :
    AuxNs458 (𝔩.map (aux_sym_5214 ε)) (aux_decl_102 ε ℂ τ) ∧ (𝔩 ≤ aux_decl_364 τ → 𝔩.map (aux_sym_5214 ε) ≤ aux_decl_364 (aux_decl_102 ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := complex_eq_lem_561 ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun h_step_24355 b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => comap_mem_lem ε aux_sym_3490 k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((aux_sym_3490 g).2.2.2.2 τ h.1.1).2 _ (comap_mem_lem ε aux_sym_3490 k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (aux_decl_102 (aux_sym_2758 ε) ℚ A)ᵀ * _ + _ * aux_decl_102 (aux_sym_2758 ε) ℚ A = 0
    rw [eq_of_matrix_lem_689, ← aux_eq_lem_10050 ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (aux_decl_102 (aux_sym_2758 ε) ℚ A) - toR (aux_decl_102 (aux_sym_2758 ε) ℚ A) * _ ∈ _
    rw [aux_lem_7492, aux_eq_lem_8434, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [aux_lem_7492]; exact ⟨Y, y.1, rfl⟩
  · change aux_sym_822 _ * aux_decl_102 (aux_sym_2758 ε) ℝ Y + aux_decl_102 (aux_sym_2758 ε) ℝ Y * aux_sym_822 _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((aux_sym_3490 G).2.2.2.2 _ p1).1.2.2

end aux_sym_6671.aux_sym_4958
