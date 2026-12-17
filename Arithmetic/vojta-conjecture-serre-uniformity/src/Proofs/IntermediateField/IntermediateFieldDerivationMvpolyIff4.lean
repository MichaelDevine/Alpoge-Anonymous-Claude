module
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs4317
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs3913

section h_step_36407

theorem intermediate_field_iff_lem_4 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem intermediate_field_iff_lem_6 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, intermediate_field_iff_lem_4]

theorem of_intermediate_field_lem_49 {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end h_step_36407

section AuxNs4317
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (aux_sym_3549 : γ → k)

abbrev auxDef_4370 (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def mvpolyAlgHomDef_30 : Fin s → auxDef_4370 k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem derivation_alg_hom_eq_of_intermediate_field_lem (h_step_13557 : AuxNs5957.intermediateFieldDerivationDef_9) (h_step_14043 : AuxNs5957.intermediateFieldDerivationDef_13)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := of_intermediate_field_lem_49 (G : Set k) hG
  obtain ⟨t, h_step_25335, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset h_step_25335).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← intermediate_field_iff_lem_6] at hx
  obtain ⟨part, aux_sym_11019⟩ := h_step_13557 K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using aux_sym_11019.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := h_step_14043 k ⊥ K t (↑) ((intermediate_field_iff_lem_6 _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem eq_of_derivation_poly_lem_12 {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : AuxNs1544 γ' s' (σ' ⊕ Fin r')) (h_step_18801 : AuxNs4123) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : mvpolyPolyEvalDef_14 c t ϑ 𝒯.W = 0) (hW' : mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : mvpolyPolyEvalDef_14 c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : mvpolyPolyEvalDef_14 c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.auxDef_7086 c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.aux_sym_271 c t ϑ l) / 𝒯.aux_sym_271 c t ϑ l := by
  unfold AuxNs1544.auxDef_7086 AuxNs1544.aux_sym_271
  rw [← h_step_18801 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← h_step_18801 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem of_intermediate_field_alg_hom_lem_9 {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem aeval_of_intermediate_field_derivation_lem (hLog : AuxNs5957.intermediateFieldSubalgebraDef_3) (h_step_18801 : AuxNs4123) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (aux_sym_296 t ϑ) (subst aux_sym_3549 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') / aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)))
      (aeval (aux_sym_296 t ϑ) (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 (fun g => D (aux_sym_3549 g)) I l) /
        aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)) := by
  classical
  have hP : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [mvpolyPolyOptionDef_5, map_mul, map_prod] at hP'
  have hW' : mvpolyPolyEvalDef_14 (algebraMap k K ∘ aux_sym_3549) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [aux_sym_9346]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : mvpolyPolyEvalDef_14 (algebraMap k K ∘ aux_sym_3549) t ϑ 𝒮.B ≠ 0 := by
    rw [aux_sym_9346]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', mvpolyPolyEvalDef_14 (algebraMap k K ∘ aux_sym_3549) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [aux_sym_9346]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have h_step_30850 : mvpolyPolyEvalDef_14 (algebraMap k K ∘ aux_sym_3549) t ϑ 𝒮.W = 0 := by rw [aux_sym_9346]; exact hW
  have aux_sym_2099 : ∀ J, 𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ J * aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ s =
      aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 J) := fun J => alg_hom_aeval_lem_5 𝒮 aux_sym_3549 t ϑ hP J
  have h_step_24723 : 𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← aux_sym_2099 I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (aux_sym_3549 g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) 0 := by
    funext x; cases x <;> simp
  have aux_sym_5417 : ∀ l', 𝒮.auxDef_7086 (algebraMap k K ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) 0) l' *
      aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) = aeval (aux_sym_296 t ϑ) (mvpolyDef_26 𝒮 aux_sym_3549 (Sum.elim (fun g => D (aux_sym_3549 g)) 0) l') := by
    intro l'; rw [← hz]; exact aux_sym_4411 𝒮 aux_sym_3549 t ϑ _ hP l'
  have hV : aeval (aux_sym_296 t ϑ) (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 (fun g => D (aux_sym_3549 g)) I l) /
      aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) =
      (𝒮.auxDef_7086 (algebraMap k K ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) 0) l *
          𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ I -
        ∑ i, 𝒮.auxDef_7086 (algebraMap k K ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) 0) (I i) *
          𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ (Function.update I i l)) / 𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ I := by
    have hnum : aeval (aux_sym_296 t ϑ) (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 (fun g => D (aux_sym_3549 g)) I l) =
        aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ (s + 1) *
        (𝒮.auxDef_7086 (algebraMap k K ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) 0) l *
          𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ I -
        ∑ i, 𝒮.auxDef_7086 (algebraMap k K ∘ aux_sym_3549) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) 0) (I i) *
          𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ (Function.update I i l)) := by
      simp only [mvpolyOptionSumDef_4, map_sub, map_mul, map_sum, ← aux_sym_5417, ← aux_sym_2099]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) =
        aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549) ^ (s + 1) * 𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ I := by
      rw [map_mul, ← aux_sym_2099]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') / aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)))
      (aeval (aux_sym_296 t ϑ) (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 (fun g => D (aux_sym_3549 g)) I l) /
        aeval (aux_sym_296 t ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)) :=
    fun h => hnot (of_intermediate_field_alg_hom_lem_9 κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have h_step_8593 : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') / aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, h_step_16159, h_step_49239, h_step_31048⟩ := hLog K κ' hfg _ h_step_8593 _ hnot'
  have hpres : AuxNs5957.intermediateFieldDerivationDef κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, h_step_34371⟩ := h_step_31048 δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ aux_sym_3549) =
      algebraMap k K ∘ fun g => D (aux_sym_3549 g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.auxDef_7086 (algebraMap k K ∘ aux_sym_3549) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (aux_sym_3549 g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, eq_of_derivation_poly_lem_12 𝒮 h_step_18801 _ _ t ϑ h_step_30850 hW' hB l' (hA l')]
    exact h_step_34371 _
  apply h_step_49239
  rw [hV, sum_lem_236 𝒮 (algebraMap k K ∘ aux_sym_3549) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self h_step_24723, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ (Function.update I i l) / 𝒮.aux_sym_14 (algebraMap k K ∘ aux_sym_3549) t ϑ I =
        aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 (Function.update I i l)) / aeval (aux_sym_296 t ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) := by
      rw [← aux_sym_2099, ← aux_sym_2099, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact h_step_16159 _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev intermediateFieldDef_22 (ϑ : auxDef_4370 k s) : IntermediateField k (auxDef_4370 k s) :=
  IntermediateField.adjoin k (Set.range mvpolyAlgHomDef_30 ∪ {ϑ})

def intermediateFieldDef_34 (ϑ : auxDef_4370 k s) : Fin s → intermediateFieldDef_22 ϑ :=
  fun i => ⟨mvpolyAlgHomDef_30 i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def intermediateFieldDef_31 (ϑ : auxDef_4370 k s) : intermediateFieldDef_22 ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem aux_eq_lem_846 (ϑ : auxDef_4370 k s) :
    (intermediateFieldDef_22 ϑ).val ∘ aux_sym_296 (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ) = aux_sym_296 mvpolyAlgHomDef_30 ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem aeval_eq_of_mvpoly_option_lem_8 (ϑ : auxDef_4370 k s) (p : MvPolynomial (Option (Fin s)) k) :
    (intermediateFieldDef_22 ϑ).val (aeval (aux_sym_296 (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ)) p) = aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← aux_eq_lem_846 ϑ]
  rfl

abbrev intermediateFieldDef_2 (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem alg_hom_iff_lem_53 {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ intermediateFieldDef_2 (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem intermediate_field_lem_32 (ϑ : auxDef_4370 k s) :
    (⊤ : IntermediateField (intermediateFieldDef_2 (k := k) (intermediateFieldDef_22 ϑ)) (intermediateFieldDef_22 ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (intermediateFieldDef_34 ϑ)) ∪ {intermediateFieldDef_31 ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : intermediateFieldDef_22 ϑ) ∈
    IntermediateField.adjoin (intermediateFieldDef_2 (k := k) (intermediateFieldDef_22 ϑ))
      (↑((Finset.univ.image (intermediateFieldDef_34 ϑ)) ∪ {intermediateFieldDef_31 ϑ}) : Set (intermediateFieldDef_22 ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [intermediateFieldDef_34])
    · exact IntermediateField.subset_adjoin _ _ (by simp [intermediateFieldDef_31])
  · intro a
    have hmem : (algebraMap k (intermediateFieldDef_22 ϑ) a) ∈ intermediateFieldDef_2 (k := k) (intermediateFieldDef_22 ϑ) :=
      (alg_hom_iff_lem_53 _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : intermediateFieldDef_2 (k := k) (intermediateFieldDef_22 ϑ))
  · intro y z hy hz aux_sym_10818 aux_sym_874
    exact IntermediateField.add_mem _ aux_sym_10818 aux_sym_874
  · intro y hy aux_sym_10818
    exact IntermediateField.inv_mem _ aux_sym_10818
  · intro y z hy hz aux_sym_10818 aux_sym_874
    exact IntermediateField.mul_mem _ aux_sym_10818 aux_sym_874

omit [CharZero k] in
theorem of_alg_hom_lem_168 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem aeval_of_intermediate_field_derivation_lem_2 (hLog : AuxNs5957.intermediateFieldSubalgebraDef_3) (h_step_13557 : AuxNs5957.intermediateFieldDerivationDef_9)
    (h_step_14043 : AuxNs5957.intermediateFieldDerivationDef_13) (h_step_18801 : AuxNs4123) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : auxDef_4370 k s) (hW : aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (subst aux_sym_3549 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') / aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)))
      (aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 (fun g => D (aux_sym_3549 g)) I l) /
        aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)) := by
  obtain ⟨δ, hδ⟩ := derivation_alg_hom_eq_of_intermediate_field_lem h_step_13557 h_step_14043 hfg D (intermediateFieldDef_22 ϑ)
  have hW' : aeval (aux_sym_296 (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ)) (subst aux_sym_3549 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (aeval_eq_of_mvpoly_option_lem_8 ϑ _).trans hW
  have hd' : aeval (aux_sym_296 (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ)) (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) ≠ 0 := by
    intro h
    apply hd
    rw [← aeval_eq_of_mvpoly_option_lem_8, h]
    rfl
  have key := aeval_of_intermediate_field_derivation_lem 𝒮 aux_sym_3549 hLog h_step_18801 (intermediateFieldDef_2 (k := k) (intermediateFieldDef_22 ϑ)) alg_hom_iff_lem_53
    (intermediate_field_lem_32 ϑ) D δ hδ (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ) hW' I hd' l
  have aux_sym_5060 := of_alg_hom_lem_168 (intermediateFieldDef_22 ϑ).val _ key
  have h_step_10179 : (intermediateFieldDef_22 ϑ).val '' (Set.range fun I' =>
      aeval (aux_sym_296 (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ)) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') /
        aeval (aux_sym_296 (intermediateFieldDef_34 ϑ) (intermediateFieldDef_31 ϑ)) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I)) =
      Set.range fun I' => aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I') / aeval (aux_sym_296 mvpolyAlgHomDef_30 ϑ) (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, aeval_eq_of_mvpoly_option_lem_8, aeval_eq_of_mvpoly_option_lem_8]
  rw [h_step_10179, map_div₀, aeval_eq_of_mvpoly_option_lem_8, aeval_eq_of_mvpoly_option_lem_8] at aux_sym_5060
  exact aux_sym_5060
end AuxNs4317
end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs4317
