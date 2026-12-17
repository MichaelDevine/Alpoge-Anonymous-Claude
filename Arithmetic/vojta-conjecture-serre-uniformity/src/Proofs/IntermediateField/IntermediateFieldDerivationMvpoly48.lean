module

public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 MvPolynomial Module

namespace AuxNs2905

variable {K : Type} [Field K] [CharZero K]

theorem aux_sym_6781 {ι : Type} {g : ℕ} {y : ι → K} (hy : AlgebraicIndependent ℚ y) {a : K}
    (ha : aux_sym_9536 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_step_8519, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have aux_sym_5060 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_step_8519 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using aux_sym_5060))

theorem aux_lem_519 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : auxDef_4018 g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (aux_sym_6781 hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E := (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.intermediate_field_fld_3 ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

theorem sum_eq_lem_245 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

theorem derivation_lem_7 (hD : auxDef_12438) (hE : AuxNs5957.intermediateFieldDerivationDef_13) {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧ ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, h_step_21322⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, sum_eq_lem_245]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [h_step_21322]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [sum_eq_lem_245, h_step_21322] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have aux_sym_2720 : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli aux_sym_2720, fun i j => by rw [Basis.mk_apply]; exact h_step_21322 i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

theorem det_ne_zero_lem {n : ℕ} {t : Fin n → K} (aux_sym_1508 b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) : (Matrix.of fun l j => aux_sym_1508 j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => aux_sym_1508.repr (b l) j) * Matrix.transpose (Matrix.of fun l j => aux_sym_1508 j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_eq_lem_245, aux_sym_1508.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem matrix_det_of_derivation_lem_7 {n : ℕ} {t : Fin n → K} (aux_sym_1508 b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => aux_sym_1508 j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => aux_sym_1508 j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (aux_sym_1508 j)) (u i), sum_eq_lem_245, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end AuxNs2905

theorem aux_lem_17741 : auxDef_12237 := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := AuxNs2905.derivation_lem_7 hD hE (AuxNs2905.aux_lem_519 P T hP)
  have hδ := AuxNs2905.det_ne_zero_lem P.aux_sym_1508 b hbt
  set δ := (Matrix.of fun l j => P.aux_sym_1508 j ((P.x ∘ T) l)).det
  let P' : Pair := { P with aux_sym_1508 := b }
  have h_step_4656 : ∀ u, P.aux_sym_10671 u = P'.aux_sym_10671 u * δ := fun u => AuxNs2905.matrix_det_of_derivation_lem_7 P.aux_sym_1508 b hb u
  let 𝒞' : AuxNs6103.aux_sym_280 P' m k fun i => f i / δ ^ m :=
    { aux_sym_5798 := 𝒞.aux_sym_5798, aux_sym_10853 := 𝒞.aux_sym_10853, aux_sym_7565 := 𝒞.aux_sym_7565, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [h_step_4656, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.aux_sym_7565 t) ^ k) = _
        rw [show AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.aux_sym_7565 t) ^ k) =
          AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / P.x (𝒞.aux_sym_7565 t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
