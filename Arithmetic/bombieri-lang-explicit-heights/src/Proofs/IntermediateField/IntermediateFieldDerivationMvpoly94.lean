module
public import Proofs.NumberField.NumberFieldMvpolyLog6
public import Proofs.General.AuxLemmas63

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.aux_sym_7242
open aux_sym_4157 MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem aux_sym_6781 {ι : Type} {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : aux_sym_9536 g y a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_step_8519, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have aux_sym_5060 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_step_8519 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using aux_sym_5060))

private theorem aux_lem_519 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hP : auxDef_4018 g P T) :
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
  have hz : z ∈ E :=
    (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.intermediate_field_fld_3 ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

private theorem sum_eq_lem_245 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

private theorem derivation_lem_7 (hD : auxDef_12438) (hE : AuxNs5957.intermediateFieldDerivationDef_13) {n : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧
        ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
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

private theorem det_ne_zero_lem {n : ℕ} {t : Fin n → K} (aux_sym_1508 b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) :
    (Matrix.of fun l j => aux_sym_1508 j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => aux_sym_1508.repr (b l) j) *
      Matrix.transpose (Matrix.of fun l j => aux_sym_1508 j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_eq_lem_245, aux_sym_1508.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

private theorem matrix_det_of_derivation_lem_7 {n : ℕ} {t : Fin n → K} (aux_sym_1508 b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => aux_sym_1508 j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => aux_sym_1508 j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (aux_sym_1508 j)) (u i), sum_eq_lem_245, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end Helpers

abbrev aux_sym_1085 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) : Pair :=
  { P with aux_sym_1508 := b }

theorem derivation_ne_zero_lem_3 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : auxDef_4018 g P T) :
    ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K),
      δ ≠ 0 ∧ aux_sym_8946.auxDef_5423 (aux_sym_1085 P b) T ∧
        ∀ u : Fin P.n → P.K, P.aux_sym_10671 u = (aux_sym_1085 P b).aux_sym_10671 u * δ := by
  obtain ⟨b, hbt, hb⟩ :=
    derivation_lem_7 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631 (aux_lem_519 P T hP)
  refine ⟨b, (Matrix.of fun l j => P.aux_sym_1508 j ((P.x ∘ T) l)).det, det_ne_zero_lem P.aux_sym_1508 b hbt,
    fun i j => ?_, fun u => matrix_det_of_derivation_lem_7 P.aux_sym_1508 b hb u⟩
  change b j (P.x (T i)) = _
  rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
  exact if_congr eq_comm rfl rfl

theorem of_derivation_lem_147 {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (h_step_4656 : ∀ u : Fin P.n → P.K, P.aux_sym_10671 u = (aux_sym_1085 P b).aux_sym_10671 u * δ)
    (h : auxDef_12992 g P T m k f) : auxDef_12992 g (aux_sym_1085 P b) T m k fun i => f i / δ ^ m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i => ?_⟩
  change AuxNs6360 g P.x (f i / δ ^ m / (aux_sym_1085 P b).aux_sym_10671 (P.x ∘ T) ^ m)
  have e : f i / δ ^ m / (aux_sym_1085 P b).aux_sym_10671 (P.x ∘ T) ^ m =
      f i / P.aux_sym_10671 (P.x ∘ T) ^ m := by
    rw [h_step_4656 (P.x ∘ T)]
    ring
  rw [e]
  exact h3 i

theorem of_derivation_lem_165 {g m k N : ℕ} {P : Pair} {f : Fin N → P.K}
    {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (h_step_4656 : ∀ u : Fin P.n → P.K, P.aux_sym_10671 u = (aux_sym_1085 P b).aux_sym_10671 u * δ)
    (h : AuxNs3507 g P m k f) : AuxNs3507 g (aux_sym_1085 P b) m k fun i => f i / δ ^ m := by
  obtain ⟨t, ht, u, hu, hF⟩ := h
  refine ⟨t, ht, u, hu, fun O c hq hc => ?_⟩
  obtain ⟨I, hI, hmem, hunit⟩ := hF O c hq hc
  have aux_sym_5952 := h_step_4656 (u ∘ I)
  refine ⟨I, fun h0 => hI (by rw [aux_sym_5952]; exact mul_eq_zero_of_left h0 δ), fun i => ?_, hunit⟩
  change f i / δ ^ m / (P.x c ^ k * (aux_sym_1085 P b).aux_sym_10671 (u ∘ I) ^ m) ∈ O
  have e : f i / δ ^ m / (P.x c ^ k * (aux_sym_1085 P b).aux_sym_10671 (u ∘ I) ^ m) =
      f i / (P.x c ^ k * P.aux_sym_10671 (u ∘ I) ^ m) := by
    rw [aux_sym_5952]
    ring
  rw [e]
  exact hmem i

end aux_sym_5167.AuxNs890.aux_sym_7242
