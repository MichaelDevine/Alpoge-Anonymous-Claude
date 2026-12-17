module
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Cardinal

private lemma le_of_number_field_lem_22 (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have hinj : Function.Injective (Module.finBasis ℚ L).equivFun :=
    (Module.finBasis ℚ L).equivFun.injective
  have : Countable L := hinj.countable
  exact Cardinal.mk_le_aleph0

private lemma ring_hom_eq_lem_36 {L K₁ K₂ : Type} [Field L] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (hL : #L ≤ ℵ₀) (hK : ℵ₀ < #K₁) (h_step_12960 : #K₁ = #K₂)
    (f : L →+* K₁) (g : L →+* K₂) : ∃ φ : K₁ ≃+* K₂, ∀ x, φ (f x) = g x := by
  let : Algebra L K₁ := f.toAlgebra
  let : Algebra L K₂ := g.toAlgebra
  have : FaithfulSMul L K₁ := (faithfulSMul_iff_algebraMap_injective L K₁).mpr f.injective
  have : FaithfulSMul L K₂ := (faithfulSMul_iff_algebraMap_injective L K₂).mpr g.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis L K₁
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis L K₂
  have c₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₁ hL hK
  have c₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₂ hL
    (h_step_12960 ▸ hK)
  obtain ⟨e⟩ : Nonempty (t₁ ≃ t₂) := Cardinal.eq.mp (c₁.symm.trans (h_step_12960.trans c₂))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₂
  let E : Algebra.adjoin L (Set.range ((↑) : t₁ → K₁)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : t₂ → K₂)) :=
    (ht₁.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv L e)).trans ht₂.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ E.toRingEquiv, fun x => ?_⟩
  have h₁ : f x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₁ → K₁))) K₁
      (algebraMap L _ x) := rfl
  have h₂ : g x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₂ → K₂))) K₂
      (algebraMap L _ x) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, h₂]
  simp

private lemma ring_hom_complex_eq_of_number_field_lem_2 (L : Type) [Field L] [NumberField L]
    (i s : L →+* ℂ) : ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (i x) = s x :=
  ring_hom_eq_lem_36 (le_of_number_field_lem_22 L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl i s


private lemma mvpoly_ring_hom_of_ideal_lem {ι : Type} (φ : ℂ ≃+* ℂ) (J : Ideal (MvPolynomial ι ℂ))
    {k : ℕ} (h : ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J, ¬ AlgebraicIndependent ℂ v) :
    ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J.map (MvPolynomial.map (φ : ℂ →+* ℂ)),
      ¬ AlgebraicIndependent ℂ v := by
  intro v aux_sym_6589
  have hcoe : ((MvPolynomial.mapEquiv ι φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ) :
      MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.map (φ : ℂ →+* ℂ) :=
    RingHom.ext fun _ => rfl
  let Ψ := Ideal.quotientEquiv J (J.map (MvPolynomial.map (φ : ℂ →+* ℂ)))
    (MvPolynomial.mapEquiv ι φ) (by rw [hcoe])
  have hΨ : ∀ p, Ψ (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (φ : ℂ →+* ℂ) p) := fun p => by
    simp only [Ψ, Ideal.quotientEquiv_mk]
    rfl
  have key : ∀ p : MvPolynomial (Fin k) ℂ,
      Ψ (aeval (fun n => Ψ.symm (v n)) p) = aeval v (MvPolynomial.map (φ : ℂ →+* ℂ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, map_C, aeval_C]
      show Ψ (Ideal.Quotient.mk J (C a)) = Ideal.Quotient.mk _ (C (φ a))
      rw [hΨ, map_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, RingEquiv.apply_symm_apply]
  refine h (fun n => Ψ.symm (v n)) ?_
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 := key p
  rw [hp, map_zero] at h1
  have h2 := (algebraicIndependent_iff.mp aux_sym_6589) _ h1.symm
  exact MvPolynomial.map_injective _ φ.injective (by rw [h2, map_zero])

variable {g M : ℕ}

private lemma complex_eval_of_mvpoly_lem_2 {L ι : Type} [Field L] (s : L →+* ℂ)
    (f : ι → (Fin g → ℂ) → ℂ) (p : MvPolynomial ι L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) f p z = eval₂ s (fun c => f c z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p n hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma iff_of_mvpoly_matrix_lem {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (p : MvPolynomial (aux_sym_10374 g M) L) :
    p ∈ mvpolyMatrixIdealDef_7 L s τ' M σ ε ↔ ∀ z, mvpolyMatrixRingHomDef_3 s τ' σ ε p z = 0 := by
  rw [mvpolyMatrixIdealDef_7, RingHom.mem_ker, funext_iff]
  simp only [complex_eval_of_mvpoly_lem_2, mvpolyMatrixRingHomDef_3, Pi.zero_apply]

private lemma complex_of_mvpoly_matrix_lem (hA : matrixComplexDef_198) {L : Type} [Field L]
    (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : AuxNs1421 τ')
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (p : MvPolynomial (aux_sym_10374 g M) L) :
    AnalyticOnNhd ℂ (mvpolyMatrixRingHomDef_3 s τ' σ ε p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert (analyticOnNhd_const (v := s a) : AnalyticOnNhd ℂ (fun _ : Fin g → ℂ => s a) _)
      using 1
    funext z
    simp [mvpolyMatrixRingHomDef_3]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [mvpolyMatrixRingHomDef_3]
  | mul_X p n hp =>
    convert hp.mul ((analyticOnNhd_const (v := ε n)).mul (hA g M τ' hτ' (σ n))) using 1
    funext z
    simp [mvpolyMatrixRingHomDef_3]

private lemma mvpoly_ne_zero_of_alg_hom_lem_2 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (A B : MvPolynomial (aux_sym_10374 g M) L) :
    ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ A / ρ B = ρ PQ.1 / ρ PQ.2 := by
  by_cases hB : ρ B = 0
  · exact ⟨(0, 1), by simp, by simp [hB]⟩
  · exact ⟨(A, B), hB, rfl⟩

private lemma aux_lem_93 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (k : F)
    (hk : k ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := by
  unfold intermediateFieldMvpolyAlgHomDef_5 at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact mvpoly_ne_zero_of_alg_hom_lem_2 ρ _ _
  | algebraMap x =>
    refine ⟨(C x, 1), by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ρ.commutes]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * Q' + P' * Q, Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hQ hQ']
    ring
  | inv x hx ih =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ih
    rw [inv_div]
    exact mvpoly_ne_zero_of_alg_hom_lem_2 ρ _ _
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]

private def mvpolyLinearMapCoeffDef {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K)
    (f : MvPolynomial ι E) : MvPolynomial ι K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π π.map_zero (AddMonoidAlgebra.coeff f))

private lemma coeff_eq_of_mvpoly_linear_map_lem_7 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (mvpolyLinearMapCoeffDef π f).coeff m = π (f.coeff m) :=
  Finsupp.mapRange_apply (hf := π.map_zero) ..

private def mvpolyLinearMapDef_4 {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K) :
    MvPolynomial ι E →+ MvPolynomial ι K where
  toFun := mvpolyLinearMapCoeffDef π
  map_zero' := by ext m; simp [coeff_eq_of_mvpoly_linear_map_lem_7]
  map_add' f f' := by ext m; simp [coeff_eq_of_mvpoly_linear_map_lem_7]

private lemma coeff_eq_of_mvpoly_linear_map_lem_4 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (mvpolyLinearMapDef_4 π f).coeff m = π (f.coeff m) :=
  coeff_eq_of_mvpoly_linear_map_lem_7 π f m

private lemma eq_of_mvpoly_linear_map_lem_3 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (n : ι) :
    mvpolyLinearMapDef_4 π (f * X n) = mvpolyLinearMapDef_4 π f * X n := by
  classical
  ext m
  rw [coeff_eq_of_mvpoly_linear_map_lem_4, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [coeff_eq_of_mvpoly_linear_map_lem_4]

private lemma mvpoly_alg_hom_eq_of_linear_map_lem_3 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (p : MvPolynomial ι K) :
    mvpolyLinearMapDef_4 π (f * MvPolynomial.map (algebraMap K E) p) = mvpolyLinearMapDef_4 π f * p := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, mul_comm f, mul_comm _ (C a)]
    ext m
    rw [coeff_eq_of_mvpoly_linear_map_lem_4, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      coeff_eq_of_mvpoly_linear_map_lem_4, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [(MvPolynomial.map (algebraMap K E)).map_add, mul_add, (mvpolyLinearMapDef_4 π).map_add, hp, hq,
      mul_add]
  | mul_X p n hp =>
    rw [show f * MvPolynomial.map (algebraMap K E) (p * X n) =
      (f * X n) * MvPolynomial.map (algebraMap K E) p by simp; ring, hp, eq_of_mvpoly_linear_map_lem_3]
    ring

private lemma mvpoly_alg_hom_eq_of_linear_map_lem {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (a : E) (p : MvPolynomial ι K) :
    mvpolyLinearMapDef_4 π (C a * MvPolynomial.map (algebraMap K E) p) = C (π a) * p := by
  classical
  rw [mvpoly_alg_hom_eq_of_linear_map_lem_3]
  congr 1
  ext m
  rw [coeff_eq_of_mvpoly_linear_map_lem_4, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma mem_of_mvpoly_linear_map_lem_3 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (P : Ideal (MvPolynomial ι K)) {G : MvPolynomial ι E}
    (hG : G ∈ P.map (MvPolynomial.map (algebraMap K E))) : mvpolyLinearMapDef_4 π G ∈ P := by
  have key : ∀ f, mvpolyLinearMapDef_4 π (f * G) ∈ P := by
    have hG' : G ∈ Ideal.span (MvPolynomial.map (algebraMap K E) '' (P : Set _)) := hG
    clear hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro f
      rw [mvpoly_alg_hom_eq_of_linear_map_lem_3]
      exact P.mul_mem_left _ hp
    | zero => intro f; simp
    | add x y _ _ hx hy =>
      intro f
      rw [mul_add, map_add]
      exact P.add_mem (hx f) (hy f)
    | smul a x _ hx =>
      intro f
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

private lemma mvpoly_ideal_of_number_field_lem (h_step_20964 : matrixRingHomComplexDef_2)
    (h_step_32860 : mvpolyMatrixRingHomDef_27) (h_step_53560 : numberFieldMvpolyIdealDef_12) (h_step_12015 : mvpolyIdealComplexDef_52)
    {g M : ℕ} (hg : 1 ≤ g) (hM2 : 2 ≤ M) (h_step_42427 : 2 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) {L : Type} [Field L] [NumberField L] (i : L →+* ℂ)
    (h_step_5478 : mvpolyMatrixIdealDef_3 L i τ M) (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : AuxNs1421 τ') (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (h_step_13802 : mvpolyMatrixIdealDef_7 L s τ' M σ ε = mvpolyMatrixIdealDef_10 L i τ M) :
    Ideal.map (MvPolynomial.map s) (mvpolyMatrixIdealDef_10 L i τ M) =
      mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ' M σ ε := by
  have h_step_29835 : mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M =
      mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) 1 := by
    simp [mvpolyMatrixIdealDef_10, mvpolyMatrixIdealDef_7]
  have h_step_40965 : Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M) =
      mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M := h_step_5478
  have hε0 : ∀ c, ε c ≠ 0 := fun c h => by simpa [h] using hε c
  have hPi : (Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M)).IsPrime := by
    rw [h_step_40965, h_step_29835]
    exact h_step_20964 g M τ _ _ hτ
  have hPs := h_step_53560 L _ (mvpolyMatrixIdealDef_10 L i τ M) i s hPi
  have hle : Ideal.map (MvPolynomial.map s) (mvpolyMatrixIdealDef_10 L i τ M) ≤
      mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ' M σ ε := by
    rw [Ideal.map_le_iff_le_comap, ← h_step_13802]
    intro p hp
    rw [Ideal.mem_comap, iff_of_mvpoly_matrix_lem]
    rw [iff_of_mvpoly_matrix_lem] at hp
    intro z
    simpa [mvpolyMatrixRingHomDef_3, eval₂_map] using hp z
  obtain ⟨φ, hφ⟩ := ring_hom_complex_eq_of_number_field_lem_2 L i s
  have hcomp : (MvPolynomial.map (φ : ℂ →+* ℂ)).comp (MvPolynomial.map i) =
      (MvPolynomial.map s : MvPolynomial (aux_sym_10374 g M) L →+*
        MvPolynomial (aux_sym_10374 g M) ℂ) := by
    have h_step_5317 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, h_step_5317]
  have h_step_54237 : Ideal.map (MvPolynomial.map s) (mvpolyMatrixIdealDef_10 L i τ M) =
      (Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M)).map
        (MvPolynomial.map (φ : ℂ →+* ℂ)) := by
    rw [Ideal.map_map, hcomp]
  have h_step_10895 : ∀ v : Fin (g + 1 + 1) → MvPolynomial (aux_sym_10374 g M) ℂ ⧸
      Ideal.map (MvPolynomial.map s) (mvpolyMatrixIdealDef_10 L i τ M), ¬ AlgebraicIndependent ℂ v := by
    rw [h_step_54237]
    apply mvpoly_ring_hom_of_ideal_lem
    rw [h_step_40965, h_step_29835]
    exact (h_step_32860 g M τ _ _ hg hM2 h_step_42427 hτ fun _ => one_ne_zero).2
  exact h_step_12015 _ _ _ (g + 1) hPs (h_step_20964 g M τ' σ ε hτ') hle
    (h_step_32860 g M τ' σ ε hg hM2 h_step_42427 hτ' hε0).1 h_step_10895

theorem aux_lem_30645 : auxDef_11222 := by
  intro hAn h_step_1423 h_step_20964 h_step_32860 h_step_53560 h_step_12015 g M hM hg hM2 h_step_42427 τ hτ L _ _ i y _ h_step_5478 F _ _ ρ hcone
    s τ' σ ε hτ' hε aux_sym_5181 n r c hc hae
  classical
  have h_step_31805 : RingHom.ker ρ = mvpolyMatrixIdealDef_10 L i τ M := hcone
  have h_step_13802 : mvpolyMatrixIdealDef_7 L s τ' M σ ε = mvpolyMatrixIdealDef_10 L i τ M := aux_sym_5181.symm.trans h_step_31805
  have h_step_31053 := mvpoly_ideal_of_number_field_lem h_step_20964 h_step_32860 h_step_53560 h_step_12015 hg hM2 h_step_42427 hτ i h_step_5478 s hτ' σ ε hε h_step_13802
  have hrep : ∀ j, ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 :=
    fun j => aux_lem_93 hM ρ _ (r j).2
  obtain ⟨PQ, hPQ, h_step_50907, h_step_38824⟩ : ∃ PQ : Fin n → MvPolynomial (aux_sym_10374 g M) L ×
      MvPolynomial (aux_sym_10374 g M) L, (∀ j, ρ (PQ j).2 ≠ 0) ∧
      (∀ j, ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (PQ j).1 / ρ (PQ j).2) ∧
      ∀ j z, mvpolyMatrixRingHomDef_22 s τ' σ ε ρ ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
        mvpolyMatrixRingHomDef_3 s τ' σ ε (PQ j).1 z / mvpolyMatrixRingHomDef_3 s τ' σ ε (PQ j).2 z :=
    ⟨fun j => (hrep j).choose, fun j => (hrep j).choose_spec.1, fun j => (hrep j).choose_spec.2,
      fun j z => by rw [mvpolyMatrixRingHomDef_22, dif_pos (hrep j)]⟩
  have h_step_17758 : ∀ p q z, mvpolyMatrixRingHomDef_3 s τ' σ ε (p * q) z =
      mvpolyMatrixRingHomDef_3 s τ' σ ε p z * mvpolyMatrixRingHomDef_3 s τ' σ ε q z := fun p q z => by
    simp [mvpolyMatrixRingHomDef_3]
  have h_step_6413 : ∀ (S : Finset (Fin n)) (f : Fin n → MvPolynomial (aux_sym_10374 g M) L) z,
      mvpolyMatrixRingHomDef_3 s τ' σ ε (∏ j ∈ S, f j) z = ∏ j ∈ S, mvpolyMatrixRingHomDef_3 s τ' σ ε (f j) z :=
    fun S f z => map_prod (eval₂Hom s fun c => ε c * aux_sym_3667 M τ' z (σ c)) f S
  obtain ⟨Q, h_step_49587⟩ : ∃ Q, Q = ∏ j, (PQ j).2 := ⟨_, rfl⟩
  obtain ⟨A, h_step_53407⟩ : ∃ A : Fin n → MvPolynomial (aux_sym_10374 g M) L,
      A = fun j => (PQ j).1 * ∏ k ∈ Finset.univ.erase j, (PQ k).2 := ⟨_, rfl⟩
  have h_step_23285 : ρ Q ≠ 0 := by
    rw [h_step_49587, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hPQ j
  have h_step_49029 : Q ∉ mvpolyMatrixIdealDef_7 L s τ' M σ ε := by
    rw [← aux_sym_5181, RingHom.mem_ker]
    exact h_step_23285
  have hQz : ∃ z, mvpolyMatrixRingHomDef_3 s τ' σ ε Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_step_49029 ((iff_of_mvpoly_matrix_lem s τ' σ ε Q).mpr hcon)
  have h_step_37849 : ∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ' σ ε Q z ≠ 0 := by
    have h0 := h_step_1423 g _ (complex_of_mvpoly_matrix_lem hAn s hτ' σ ε Q) hQz
    rw [ae_iff]
    simpa using h0
  obtain ⟨G, h_step_15761⟩ : ∃ G : MvPolynomial (aux_sym_10374 g M) ℂ,
      G = ∑ j, C (c j) * MvPolynomial.map s (A j) := ⟨_, rfl⟩
  have hG : ∀ z, mvpolyMatrixRingHomDef_3 (RingHom.id ℂ) τ' σ ε G z =
      ∑ j, c j * mvpolyMatrixRingHomDef_3 s τ' σ ε (A j) z := by
    intro z
    simp [h_step_15761, mvpolyMatrixRingHomDef_3, eval₂_map]
  have h_step_4130 : ∀ᵐ z, mvpolyMatrixRingHomDef_3 (RingHom.id ℂ) τ' σ ε G z = 0 := by
    filter_upwards [h_step_37849, hae] with z aux_sym_10234 hz2
    have h_step_49126 : ∀ j, mvpolyMatrixRingHomDef_3 s τ' σ ε (PQ j).2 z ≠ 0 := by
      intro j hj
      apply aux_sym_10234
      rw [h_step_49587, h_step_6413]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have h_step_12338 : ∀ j, c j * mvpolyMatrixRingHomDef_3 s τ' σ ε (A j) z =
        mvpolyMatrixRingHomDef_3 s τ' σ ε Q z *
          (c j * mvpolyMatrixRingHomDef_22 s τ' σ ε ρ ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z) := by
      intro j
      simp only [h_step_38824, h_step_53407, h_step_49587, h_step_17758, h_step_6413]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => mvpolyMatrixRingHomDef_3 s τ' σ ε (PQ k).2 z)
        (Finset.mem_univ j)]
      field_simp [h_step_49126 j]
    rw [hG, Finset.sum_congr rfl fun j _ => h_step_12338 j, ← Finset.mul_sum, hz2, mul_zero]
  have h_step_45717 : ∀ z, mvpolyMatrixRingHomDef_3 (RingHom.id ℂ) τ' σ ε G z = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := h_step_1423 g _ (complex_of_mvpoly_matrix_lem hAn (RingHom.id ℂ) hτ' σ ε G) hcon
    have hN : ∀ᵐ z, mvpolyMatrixRingHomDef_3 (RingHom.id ℂ) τ' σ ε G z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    obtain ⟨z, aux_sym_10234, hz2⟩ := (h_step_4130.and hN).exists
    exact hz2 aux_sym_10234
  have h_step_13020 : G ∈ Ideal.map (MvPolynomial.map s) (mvpolyMatrixIdealDef_10 L i τ M) := by
    rw [h_step_31053]
    exact (iff_of_mvpoly_matrix_lem _ τ' σ ε G).mpr h_step_45717
  obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  let : Algebra L ℂ := s.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : ℂ →ₗ[L] L, π (c j₀) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace L ℂ
    have hb : b.repr (c j₀) ≠ 0 := (LinearEquiv.map_ne_zero_iff b.repr).mpr aux_sym_1391
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hb
    exact ⟨b.coord k, by simpa using hk⟩
  have h_step_23906 := mem_of_mvpoly_linear_map_lem_3 π (mvpolyMatrixIdealDef_10 L i τ M) (G := G) h_step_13020
  have h_step_55124 : mvpolyLinearMapDef_4 π G = ∑ j, C (π (c j)) * A j := by
    rw [h_step_15761, map_sum]
    exact Finset.sum_congr rfl fun j _ => mvpoly_alg_hom_eq_of_linear_map_lem π (c j) (A j)
  rw [h_step_55124, ← h_step_31805, RingHom.mem_ker, map_sum] at h_step_23906
  have h_step_7165 : ∀ j, ρ (A j) = ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) * ρ Q := by
    intro j
    simp only [h_step_53407, h_step_49587, map_mul, map_prod]
    rw [h_step_50907 j, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (PQ k).2) (Finset.mem_univ j)]
    field_simp [hPQ j]
  have hF : ∑ j, algebraMap L F (π (c j)) * ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = 0 := by
    have h1 : ρ Q * ∑ j, algebraMap L F (π (c j)) * ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = 0 := by
      rw [Finset.mul_sum, ← h_step_23906]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, h_step_7165, ← MvPolynomial.algebraMap_eq, ρ.commutes]
      ring
    exact (mul_eq_zero.mp h1).resolve_left h_step_23285
  refine ⟨fun j => algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (π (c j)),
    fun j => isAlgebraic_algebraMap _, ?_, ?_⟩
  · intro h
    exact hπ ((map_eq_zero_iff _ (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).injective).mp
      (congrFun h j₀))
  · apply Subtype.ext
    simpa using hF

end aux_sym_5167.aux_sym_6953
