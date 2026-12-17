import Proofs.NumberField.NumberFieldPadicMatrixEq3
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_8460
open Matrix NumberField Finset
open Module (finrank)
open L (aux_sym_10576 aux_sym_2332 aux_eq_lem_13520 complex_eq_lem_106 aux_eq_lem_14178)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

theorem aux_lem_1129 {E F : AuxStruct297} {σ τ : ℂ ≃+* ℂ} (a : aux_sym_9214 E σ τ) (b : aux_sym_9214 F σ τ) : aux_sym_9214 (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem aux_decl_416 (F : AuxStruct297) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (aux_sym_9078.F.aux_lem_3728 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem aux_sym_4293 (E F : AuxStruct297) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (aux_sym_1305 : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (aux_sym_9724 : 0 ≤ ρ)
    (h_step_42640 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, aux_sym_9214 F σ τ) → f (σ ξ) ≤ 1 ∧
      (aux_sym_9214 E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using aux_decl_416 (E ⊔ F)
  choose u hu using aux_decl_416 E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨aux_sym_8494, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, aux_sym_9214 F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ aux_sym_9214 E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have aux_sym_9789 : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : aux_sym_8494.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => aux_sym_9214 F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans aux_sym_9789).trans (by gcongr))
    rw [← he, ← he]
    exact aux_lem_1129 (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * aux_sym_8494.card + 1) ≤ (fix \ aux_sym_8494).card := by
    have := le_card_sdiff aux_sym_8494 fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * aux_sym_8494.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have h_step_16186 : ρ ≤ 1 := (pow_le_one_iff_of_nonneg aux_sym_9724 (by positivity)).1 (h_step_42640.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ aux_sym_8494 then A ^ 8 else 1) * (if φ ∈ fix \ aux_sym_8494 then ρ else 1) := prod_le_prod₀ (fun _ _ => aux_sym_1305 _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ aux_sym_8494
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ aux_sym_8494.card * ρ ^ (fix \ aux_sym_8494).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ aux_sym_8494.card * A⁻¹ ^ (8 * aux_sym_8494.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one aux_sym_9724 h_step_16186 h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) h_step_42640 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m} {ι κ μ : Type} {F : AuxStruct297}
theorem aux_eq_lem_7774 (x : aux_sym_3583 n ℝ) : aux_sym_2332 L (aux_sym_135 x) = (aux_sym_2332 L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [aux_sym_2332, aux_sym_2332, two_smul, two_smul, complex_eq_lem_106]
  simp only [map_add, map_one, map_pow]; rfl
theorem aux_sym_9805 {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : aux_sym_5046 n ℂ} (p : aux_sym_3377 L L₁ J J' ε) (h_step_8056 : Jᴴ = Jᵀ)
    (h_step_20726 : J'ᴴ = J'ᵀ) {x : aux_sym_3583 n ℂ} {x₁ : aux_sym_3583 m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * aux_sym_9261 L ℂ = aux_sym_9261 L ℂ * π) (t : aux_sym_2332 L x * π = π ∨ aux_sym_2332 L x * π = -π) (a : aux_sym_5046 m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * aux_sym_9261 L₁ ℂ = aux_sym_9261 L₁ ℂ * a ∧ (aux_sym_2332 L₁ x₁ * a = a ∨ aux_sym_2332 L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.aux_eq_lem_959, e, aux_eq_lem_1350 p.e, ← Matrix.mul_assoc, p.b]
  have w : aux_sym_2332 L₁ x₁ * (J * π * J') = J * (aux_sym_2332 L x * π) * J' := by
    simp only [aux_sym_2332, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.aux_sym_9261
  simp only [transpose_mul, transpose_transpose, aux_eq_lem_13520] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, h_step_8056, h_step_20726, Matrix.mul_assoc, Matrix.mul_assoc, p.aux_sym_9261, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem aux_lem_18471 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : matrixComplexDef_135 F A) (b : matrixComplexDef_135 F B) : matrixComplexDef_135 F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem of_matrix_lem_214 (A : Matrix ι κ ℚ) : matrixComplexDef_135 F (aux_sym_9701 A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem sum_of_complex_lem_34 [Fintype ι] {π : ι → aux_sym_5046 n ℂ} (a : ∀ i, matrixComplexDef_135 F (π i)) : matrixComplexDef_135 F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem eq_of_matrix_ring_hom_lem_5 (t : aux_sym_1065 F) {A : Matrix ι κ ℂ} (a : matrixComplexDef_135 F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem aux_lem_1289 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℝ} (a : x ∈ aux_sym_4713 U) : aux_sym_135 x ∈ aux_sym_13 U :=
  L.aux_lem_3956.2 fun φ => L.aux_lem_33201.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
def aux_sym_6817 (j : Fin s.R'.m) (g : aux_sym_5566 κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * aux_sym_9701 g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * aux_sym_9701 g⁻¹.1 * κ.b.J).trace
theorem eq_of_ring_hom_complex_lem_104 (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ aux_sym_135 κ.x' = s.ε.map σ *ᵥ aux_sym_135 i.x' := by
  have : κ.b.J' * aux_sym_7081 ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.aux_sym_4775.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.aux_sym_4775.1, κ.b.aux_sym_4775.2.2.1] using this
  rw [← congrArg (·.map σ) this, of_matrix_lem_197, ← mulVec_mulVec, AuxNs6178.x', W.aux_sym_816, L.eq_of_matrix_lem_759]
  congr 2
  exact Matrix.ext fun a b => by simp [aux_sym_7081]
theorem aux_decl_198 (aux_sym_8474 : auxDef_7544) (g : aux_sym_5566 κ.D₁.n) (hg : aux_sym_10576 κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (aux_sym_6817 κ j g)‖ ≤ aux_decl_381 κ.D₁ κ.x' g ∧
    (σ (aux_sym_6817 κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * aux_sym_9701 g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have aux_sym_638 := s.aux_sym_638.2.1
  have jp := (of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (aux_sym_638.pr j).2.2.2.2.2 σ
  have hx := aux_lem_1289 aux_sym_638.pt.1.2.2
  have aux_sym_2730 : ∀ k, (s.R'.π k)ᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * s.R'.π k := fun k => by
    rw [← aux_eq_lem_404, ← (aux_sym_638.pr k).2.2.2.2.1]; rfl
  have T := fun π => aux_sym_9805 (π := π) jp (eq_of_matrix_ring_hom_lem_5 s.fl.1 κ.b.rat.1 σ) (eq_of_matrix_ring_hom_lem_5 s.fl.1 κ.b.rat.2.1 σ) (eq_of_ring_hom_complex_lem_104 κ σ)
  have := aux_sym_8474 κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.aux_sym_10091.2.2.1.2.2.2.1 _ aux_sym_638.pt.1.1) hg (aux_eq_lem_7774 _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (aux_eq_lem_6404 s.R' k jp.e)) (aux_sym_2730 k) ?_ a) (T _ (.inr (aux_eq_lem_4159 fun y => ?_)) ?_ (.inl (aux_eq_lem_4159 fun y => ?_)) a)
  · rw [aux_sym_6817, trace_mul_comm, trace_of_matrix_lem]
    simpa only [of_matrix_lem_197, eq_of_matrix_lem_109, sum_eq_lem_886 σ aux_sym_638, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, aux_sym_2332 D.L (aux_sym_135 i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (aux_sym_135 i.x') * s.R'.α k (aux_sym_135 i.x')), by
      rw [aux_sym_2332, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, aux_eq_lem_2685 s.R' k hx, mul_smul_comm, aux_eq_lem_2685 s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (aux_sym_2332 D.L (aux_sym_135 i.x'))) w
    rw [← mul_assoc, L.aux_eq_lem_5418 (L.complex_eq_lem_155 (connectedComponentIn_subset _ _ aux_sym_638.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact sum_eq_lem_207 s.R' (aux_mem_lem_1712 s.R' jp.e (sum_mem_lem_39 s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [aux_sym_2730]
  · rw [← mulVec_mulVec, aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.aux_sym_7358 _ hx).1 _ (sum_mem_lem_39 s.R' y), mulVec_zero, smul_zero, add_zero]
theorem aux_sym_2023 (τ : aux_sym_5232 s) (l : aux_sym_7730) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [aux_sym_5232.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [aux_sym_2804 l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem aux_sym_10485 (aux_sym_8633 : aux_sym_4436) (τ : aux_sym_5232 s) {A : aux_sym_5046 D.n ℂ} (hA : matrixComplexDef_135 i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have aux_sym_638 := s.aux_sym_638.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.aux_sym_5862.w
  have aux_sym_4629 : ∀ σ, aux_sym_9214 i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← eq_of_matrix_complex_lem_277 σ hA a, ← sum_eq_lem_886 σ aux_sym_638, ← of_matrix_lem_197, ← of_matrix_lem_197, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, aux_sym_9214 i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((aux_sym_8633 _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.det_ne_zero_lem_7 D.mem) (L.det_ne_zero_lem_7 D'.mem) s.aux_sym_5284.2.2.1 s.aux_sym_5284.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (aux_sym_638.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine aux_sym_4629 σ hσ j k e ?_
  obtain ⟨m, hm⟩ := aux_lem_17504 s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine aux_sym_4629 starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.aux_sym_6568 k) ((aux_sym_638.pr _).2.2.2.2.1.trans (by rw [aux_eq_lem_14943]))
      (h _ (aux_mem_lem_1498 (j := m) (by omega) (aux_iff_lem_1556.2 ?_)))
    rw [aux_eq_lem_14178, neg_mulVec, ((s.R'.aux_sym_7358 _ w₁).2 _).1, ((s.R'.aux_sym_7358 _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (aux_eq_lem_2685 s.R' k w₁)
    simp only [of_matrix_lem_197, aux_eq_lem_10227, e, aux_eq_lem_2685 s.R' j (aux_lem_7480 σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.aux_sym_3763 j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.aux_sym_3763 j).1
  · refine h _ (aux_mem_lem_1498 (j := -m) (by omega) (aux_iff_lem_1556.2 ?_))
    rw [aux_eq_lem_14178, neg_mulVec, ((s.R'.aux_sym_7358 _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem aux_sym_6198 (aux_sym_1194 : auxDef_3310) (aux_sym_4345 : traceRingHomComplexDef) (aux_sym_8474 : auxDef_7544) (aux_sym_2638 : numberFieldFinrankRingHomDef_21) (aux_sym_8633 : aux_sym_4436) : aux_sym_8085 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := aux_sym_4345 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta h_step_11456 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta h_step_11456
  have aux_sym_638 := s.aux_sym_638.2.1
  have jp := of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (aux_sym_10485 aux_sym_8633 τ (aux_lem_18471 (aux_lem_18471 κ.b.rat.2.1 (of_matrix_lem_214 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, sum_eq_lem_207 s.R' hy, zero_mulVec] using this
  have ar := fun σ => aux_decl_198 κ aux_sym_8474 (a * a'⁻¹) (mul_mem ta.1 (inv_mem h_step_11456.1)).1.1.1 σ j
  by_contra ne
  have x0 : aux_sym_6817 κ j (a * a'⁻¹) ≠ 0 := fun z => ne (aux_eq_lem_4159 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * aux_sym_9701 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, aux_eq_lem_6404 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, sum_eq_lem_207 s.R' (aux_mem_lem_1712 s.R' jp.e (sum_mem_lem_39 s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.aux_sym_10091.2.1
  have p0 := ta.2.1
  have := s.aux_sym_638.1.pt.2.2.1
  have := aux_sym_638.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_step_20989 : ∀ j, matrixComplexDef_135 (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((aux_sym_638.pr j).2.2.1 p r))
  have h_step_20234 : matrixComplexDef_135 (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have h_step_42823 : matrixComplexDef_135 (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = aux_sym_6817 κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (aux_lem_18471 (h_step_20989 j) h_step_42823) (of_matrix_lem_214 _)) h_step_20234) (sum_of_complex_lem_34 h_step_20989)) h_step_42823) (of_matrix_lem_214 _)) h_step_20234 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have h_step_5853 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (aux_sym_6817 κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have aux_sym_6754 : 1 ≤ q₁ + q₂ + H := by omega
  have := aux_sym_2638 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right aux_sym_6754 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.aux_sym_638.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := aux_decl_416 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, h_step_5853, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : aux_sym_7730, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (aux_sym_1194 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, aux_sym_2023]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, aux_sym_6612, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (aux_decl_269 l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.aux_sym_638.2.2
    refine aux_sym_4293 _ _ s.aux_sym_638.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (aux_sym_6817 κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [h_step_5853, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, aux_sym_2424⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (aux_sym_2424 fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := aux_decl_416 _ φ
    have aux_sym_6886 : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := aux_sym_6886 _ q0
    have aux_sym_2424 := aux_sym_6886 _ p0
    have h_step_50153 := fun j => of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal (aux_sym_638.pr j).2.1 κ.num.1 q0
    have aux_sym_6023 := of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have h_step_44089 := of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have aux_sym_3389 := sum_lem_36 ((one_le_inv₀ u₁).2 (n1 _)) h_step_50153
    have G : ∀ a a', κ.aux_sym_1065 q₂ a → κ.aux_sym_1065 q₂ a' → aux_sym_8736 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (aux_sym_9701 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← aux_eq_lem_2129 (τ.v l), map_mul, map_inv, aux_lem_13091]
        exact of_matrix_lem_305 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := aux_lem_8010 ((((((((h_step_50153 j).mul h_step_44089 (by positivity) (by positivity)).mul (G a a' ta h_step_11456) (by positivity) (by positivity)).mul aux_sym_6023
      (by positivity) (by positivity)).mul aux_sym_3389 (by positivity) (by positivity)).mul h_step_44089 (by positivity) (by positivity)).mul
      (G a' a h_step_11456 ta) (by positivity) (by positivity)).mul aux_sym_6023 (by positivity) (by positivity)) (by positivity)
    rw [← e, h_step_5853, mul_right_comm, map_mul, map_mul, aux_sym_6817, trace_of_matrix_lem, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [of_matrix_lem_197, eq_of_matrix_lem_109, aux_sym_6299, matrix_eq_lem_144, aux_sym_5776, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end aux_sym_6671.aux_sym_6929.aux_sym_8460
