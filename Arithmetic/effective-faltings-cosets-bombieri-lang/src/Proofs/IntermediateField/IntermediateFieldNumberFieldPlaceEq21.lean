module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3691
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

section val
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_lem_530 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y + y') = z.val y + z.val y' := by
  simp only [aux_sym_5167.V.AuxStruct13.val, dif_pos hy, dif_pos hy', dif_pos (z.A.add_mem hy hy')]
  rw [← map_add]
  rfl

theorem aux_lem_585 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  simp only [aux_sym_5167.V.AuxStruct13.val, dif_pos hy, dif_pos hy', dif_pos (z.A.mul_mem hy hy')]
  rw [← map_mul]
  rfl

theorem aux_lem_319 : z.val 1 = 1 := by
  simp only [aux_sym_5167.V.AuxStruct13.val, dif_pos z.A.one_mem]
  exact map_one z.φ

theorem aux_sym_63 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← aux_lem_585 z hy hy', mul_inv_cancel₀ h0, aux_lem_319]
  exact eq_inv_of_mul_eq_one_right h1

theorem aux_sym_10227 [Algebra k K] [Algebra k F]
    (hk : ∀ c : k, algebraMap k K c ∈ z.A ∧ z.val (algebraMap k K c) = algebraMap k F c)
    {n : Type} (y : n → K) (hy : ∀ l, y l ∈ z.A) (p : MvPolynomial n k) :
    aeval y p ∈ z.A ∧ z.val (aeval y p) = aeval (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [aeval_C] using hk c
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, aux_lem_530 z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hy l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, aux_lem_585 z hp.1 (hy l), hp.2]

theorem aeval_mem_of_mvpoly_lem_58 {n : Type} [Algebra k K] (ξ : n → K) (hA : ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A)
    {q a : MvPolynomial n k} (hq : (aeval ξ q)⁻¹ ∈ z.A) (aux_sym_5150 : a ∣ q) (h0 : aeval ξ q ≠ 0) :
    (aeval ξ a)⁻¹ ∈ z.A := by
  obtain ⟨c, rfl⟩ := aux_sym_5150
  have hc : aeval ξ c ≠ 0 := fun h => h0 (by rw [map_mul, h, mul_zero])
  have : (aeval ξ a)⁻¹ = aeval ξ c * (aeval ξ (a * c))⁻¹ := by
    rw [map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  rw [this]
  exact z.A.mul_mem (hA c) hq

end val

theorem aeval_eq_zero_of_mvpoly_lem_15 (ω : AuxNs3590 ρ) (hρ : AuxNs70 ρ) {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hg : ω.intermediateFieldMvpolyAevalDef o ξ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (hz : ∀ i, aeval z (ρ i) = 0) (h_step_49849 : z o ≠ 0) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : aeval ξ p = 0) : aeval (fun l => z l / z o) p = 0 := by
  classical
  have hx : (fun l => z l / z o) = (z o)⁻¹ • z := by
    funext l
    simp [div_eq_inv_mul]
  have hxo : (fun l => z l / z o) o = 1 := div_self h_step_49849
  have h_step_55536 : ∀ i, aeval (fun l => z l / z o) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [hx, aeval_eq_of_mvpoly_lem_114 he, hz i, mul_zero]
  obtain ⟨P, hP⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_55536 ⟨o, hg.1.1, by rw [hxo]; exact one_ne_zero⟩
  obtain ⟨p', hp', aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 p o p.totalDegree le_rfl
  have h1 : aeval ξ p' = 0 := by rw [aux_sym_398 K ξ hg.1.2.1, hp]
  have h2 := hg.2.2 F P p' p.totalDegree hp' h1
  have h3 := (AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 (σ := fun _ : Unit => p') (fun _ => ⟨_, hp'⟩) hP).1 (fun _ => h2) ()
  rw [← aux_sym_398 F _ hxo]
  exact h3

theorem aux_lem_29426 {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) (h_step_52872 : ξ o = 1) (g : K) :
    ∃ (Q P : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Q.IsHomogeneous m ∧ aeval ξ Q ≠ 0 ∧
      g * aeval ξ Q = aeval ξ P := by
  have hg : g ∈ IntermediateField.adjoin k (Set.range ξ) := by
    rw [hξ]
    exact IntermediateField.mem_top
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k ξ g).1 hg
  by_cases hQ : aeval ξ Q = 0
  · exact ⟨1, 0, 0, isHomogeneous_one _ _, by simp, by simp [hPQ, hQ]⟩
  · obtain ⟨Q', hQ', aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 Q o Q.totalDegree le_rfl
    refine ⟨Q', P, Q.totalDegree, hQ', by rwa [aux_sym_398 K ξ h_step_52872], ?_⟩
    rw [aux_sym_398 K ξ h_step_52872, hPQ, div_mul_cancel₀ _ hQ]

theorem eq_of_number_field_lem_22 (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) {c : F}
    (hc : c ≠ 0) : ω.aux_sym_2182 (c • z) = ω.aux_sym_2182 z := by
  classical
  rw [AuxNs5524.place_ideal_lt_of_number_field_lem, AuxNs5524.place_ideal_lt_of_number_field_lem]
  refine finsum_congr fun w => ?_
  have hw : 0 < w c := (FinitePlace.pos_iff).2 hc
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_lt_mul_iff_of_pos_left hw]

theorem aux_eq_lem_9200 [CharZero k] (ω : AuxNs3590 ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.AuxNs1344 o ξ) : (Φ.n : Cardinal) = Algebra.trdeg k K := by
  obtain ⟨t, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (E := k) (C := K) (K := K) Φ.adjoin
  obtain ⟨b, -⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := K) hy
  have h1 : Φ.n = t := by
    have := (Module.finrank_eq_card_basis Φ.D).symm.trans (Module.finrank_eq_card_basis b)
    simpa using this
  rw [h1, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]

theorem intermediate_field_le_of_mvpoly_aeval_lem [CharZero k] (ω : AuxNs3590 ρ) (hρ : AuxNs70 ρ) {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.auxDef_5983 o ξ) (Φ : ω.AuxNs1344 o ξ) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h_step_49337 : ω.intermediateFieldMvpolyAevalDef_6 K σ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (h_step_29888 : ξ b ≠ 0) (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L)
    (hx : AuxNs2546 k (fun l => ξ l / ξ b) x) (hσ : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  have aux_sym_7472 : ω.auxDef_5983 b x := by
    refine ⟨hb, ?_, fun i => ?_⟩
    · have := hx (X b - 1) (by simp [h_step_29888])
      simpa [sub_eq_zero] using this
    · obtain ⟨e, he⟩ := hρ i
      apply hx
      have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, aeval_eq_of_mvpoly_lem_114 he, hξ.2.2 i, mul_zero]
  rw [aux_eq_lem_9200 ω Φ]
  exact h_step_49337 L b x aux_sym_7472 hσ

end AuxNs3019.AuxNs3294.AuxNs3691
