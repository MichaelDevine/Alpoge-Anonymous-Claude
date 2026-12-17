import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleMem2
import Proofs.NumberField.NumberFieldDerivationPolyLe2

noncomputable section

namespace aux_sym_5167.AuxNs4873

open IntermediateField Module AuxNs228

theorem aux_lem_24792 {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have h_step_36023 : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 h_step_36023)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : AuxNs2966 M)

abbrev aux_sym_1599 : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem eq_zero_of_derivation_lem_51 (δ : Derivation ℚ X.K X.K) : ∀ a ∈ aux_sym_1599 X, δ a = 0 :=
  fun _ ha => eq_zero_of_derivation_lem_113 δ (mem_algebraicClosure_iff.1 ha)

def derivationDef_98 (δ : Derivation ℚ X.K X.K) : Derivation (aux_sym_1599 X) X.K X.K :=
  derivationDef_124 _ δ (eq_zero_of_derivation_lem_51 X δ)

@[simp]
theorem eq_of_derivation_lem_630 (δ : Derivation ℚ X.K X.K) (a : X.K) : derivationDef_98 X δ a = δ a := rfl

theorem intermediate_field_mem_lem_3 (a : X.K) (ha : IsAlgebraic (aux_sym_1599 X) a) :
    a ∈ (⊥ : IntermediateField (aux_sym_1599 X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem aux_lem_4837 {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (aux_sym_1599 X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (aux_sym_1599 X)).1 hz

theorem intermediate_field_lem_51 : (⊤ : IntermediateField (aux_sym_1599 X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (aux_sym_1599 X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (aux_sym_1599 X) (Set.range X.x)) hy

theorem mem_of_alg_hom_lem_2 {O : ValuationSubring X.K}
    (hk : ∀ c : aux_sym_1599 X, algebraMap (aux_sym_1599 X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : aux_sym_1599 X)

theorem alg_hom_mem_lem_19 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : aux_sym_1599 X) : algebraMap (aux_sym_1599 X) X.K c ∈ O :=
  aux_mem_lem_1779 O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem aux_lem_25455 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : derivationMatrixDetDef_24 (fun i => derivationDef_98 X (X.D i)) m g) : AuxNs3108.AuxNs315 X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (aux_lem_13536 X hn hO) (alg_hom_mem_lem_19 X hO.1)
  have hj : AuxNs3108.aux_sym_343 X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => derivationDef_98 X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : AuxNs3108.aux_sym_343 X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem aux_lem_21487 (hn : 0 < X.n) (hG : AuxNs5782.AuxNs1889 X.K) : auxDef_4352 (aux_sym_1599 X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have aux_sym_6778 := hind.transcendental ⟨0, hn⟩
  have aux_sym_706 : f 0 ≠ 0 := fun h0 => aux_sym_6778 (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => aux_lem_24792 fun O hO => by
        have h := hf i O hO
        have h_step_10179 : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, AuxNs5782.aux_sym_343 X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [h_step_10179] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply aux_sym_6778
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with h_step_4499
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := derivationMatrixDef_2 X.D z
  have aux_sym_5952 : J.det ≠ 0 := det_ne_zero_of_derivation_lem X.D hz
  have hreg : ∀ i, derivationMatrixDetDef_24 (fun l => derivationDef_98 X (aux_decl_343 X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, AuxNs5782.aux_sym_343 X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => derivationDef_98 X (aux_decl_343 X.D z i) (u j)).det := by
      intro u
      have h1 := det_eq_of_derivation_lem X.D z (fun a => (u a : X.K))
      have h2 : AuxNs5782.aux_sym_343 X.D (fun a => (u a : X.K)) = (derivationMatrixDef_2 X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (derivationMatrixDef_2 (aux_decl_343 X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ aux_sym_5952, one_mul]
    obtain ⟨a, ha, u, hu⟩ := eq_of_submodule_lem_18 O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => derivationDef_98 X (aux_decl_343 X.D z i) (u j)).det) hm _ hψ
      (hf i O (mem_of_alg_hom_lem_2 X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ aux_sym_5952)]
  refine ⟨intermediate_field_lem_51 X, X.n, z, fun l => derivationDef_98 X (aux_decl_343 X.D z l), m, f 0 / J.det ^ m,
    aux_lem_4837 X hz, eq_of_derivation_lem_200 X.D hz, hm,
    div_ne_zero aux_sym_706 (pow_ne_zero _ aux_sym_5952), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [h_step_4499]
    field_simp
  rw [this]
  exact hreg _

def aux_sym_10484 : Fin X.n → Derivation (aux_sym_1599 X) X.K X.K := fun i => derivationDef_98 X (X.D i)

theorem matrix_eq_lem_78 : (Matrix.of fun i j => aux_sym_10484 X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [aux_sym_10484, X.dual, Matrix.one_apply]

theorem aux_lem_10703 {m : ℕ} (h : adjoin (aux_sym_1599 X) {a | ∃ g g', derivationMatrixDetDef_24 (aux_sym_10484 X) m g ∧
    derivationMatrixDetDef_24 (aux_sym_10484 X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, derivationMatrixDetDef_24 (aux_sym_10484 X) m (g i)) ∧
      (∀ i, derivationMatrixDetDef_24 (aux_sym_10484 X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', derivationMatrixDetDef_24 (aux_sym_10484 X) m g ∧ derivationMatrixDetDef_24 (aux_sym_10484 X) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (aux_sym_1599 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (aux_sym_1599 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := aux_sym_1599 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (aux_lem_4837 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (aux_sym_1599 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => aux_sym_1270 (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind

theorem aux_lem_10843 : auxDef_7329 := by
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (aux_sym_1599 X) X.K (X.x ∘ X.T) (aux_sym_10484 X) (intermediate_field_mem_lem_3 X) (aux_lem_21487 X hn hG)
    (aux_lem_4837 X X.basis) (matrix_eq_lem_78 X)
  obtain ⟨g, g', hg, hg', hind⟩ := aux_lem_10703 X hgen
  have aux_sym_8036 : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, AuxNs3108.AuxNs315 X (m₀ X.n) (g i) := fun i =>
    aux_lem_25455 X hn (hm₀ _) (aux_sym_8036 i).1 (hg i)
  have hr' : ∀ i, AuxNs3108.AuxNs315 X (m₀ X.n) (g' i) := fun i =>
    aux_lem_25455 X hn (hm₀ _) (aux_sym_8036 i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, AuxNs3108.AuxNs315 X (m₀ X.n) (a j)) →
      AuxNs3108.AuxNs315 X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using AuxNs3108.AuxNs315.aux_decl_100 (ha ⟨0, hn⟩) ha Finset.univ
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (aux_sym_8036 j).2]
      · simp
    rw [this]
    exact hind

end aux_sym_5167.AuxNs4873
