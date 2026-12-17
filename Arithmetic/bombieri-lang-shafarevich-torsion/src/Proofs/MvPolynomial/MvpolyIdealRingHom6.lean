module
public import Proofs.Convex.ConvexMvpolyAlgHom
public import Proofs.Convex.ConvexDerivationMvpolyEqZero
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem aux_lem_27872 {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : aux_sym_9536 a (fun i => y (e i)) x) : aux_sym_9536 b y x := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_49496⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => h_step_8519 (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (h_step_53716.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact h_step_53716.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact h_step_49496

private theorem aux_lem_32082 {τ : Type} (y : τ → auxDef_9557 g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    aux_sym_9536 b y (aux_sym_10183 g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have aux_sym_6142 : k ≠ 0 := by positivity
  have aux_sym_5102 : auxDef_11426 M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k aux_sym_6142).pow_eq_one
    rw [auxDef_11426]
    push_cast [hk] at h ⊢
    exact h
  have aux_sym_8036 : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 aux_sym_6142
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [aux_sym_8036, aux_sym_8036.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair aux_sym_8036]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, aux_sym_8036, aux_sym_8036.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, aux_sym_10183, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, aux_sym_5102, map_one, sub_self]

theorem aux_ne_zero_lem_522 (h : matrixIdealComplexDef g M) :
    (∃ f : Frame g M, auxDef_10476 M f ≠ 0) ∧ ∃ E : Fin g → aux_sym_10374 g M, matrixDetDef_33 M E ≠ 0 := by
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  obtain ⟨x₀, h_step_39754, h_step_37370⟩ := eq_of_matrix_complex_lem_290 (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : aux_sym_7552 g M →+* ℂ :=
    (aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀).toRingHom.comp (aux_sym_7552 g M).val.toRingHom
  have h_step_25164 : ev (prodDef_72 M σ) ≠ 0 := by
    change aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 x₀ (prodDef_72 M σ).1 ≠ 0
    rw [prodDef_72, SubmonoidClass.coe_finsetProd, map_prod]
    rw [matrixComplexProdDef_3] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (aux_sym_3115 M (σ s)).1 x₀ = _
    rw [aux_eq_lem_710, h_step_37370, h_step_39754, one_mul]
  have key : ∀ {ι : Type} (v : ι → aux_sym_7552 g M),
      prodDef_72 M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : aux_sym_765 g) ≠ 0 := by
    intro ι v hx
    by_contra aux_sym_6589
    push Not at aux_sym_6589
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, aux_sym_6589 i])
    exact h_step_25164 ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem aux_lem_13893 : auxDef_4399 := by
  intro G G' hL g M s h_step_52168 hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := h_step_52168
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := aux_ne_zero_lem_522 hTR
  obtain ⟨c, hy⟩ := aux_exists_lem_443 hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.aux_sym_32 hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.aux_sym_351 hgs hgs
  have h_step_24630 : Fintype.card (aux_sym_10374 g M) ≤ G^[2] s := by
    have : Fintype.card (aux_sym_10374 g M) = M ^ g * M ^ g := by simp [aux_sym_10374]
    rw [this]
    exact hG.aux_sym_351 hMg hMg
  have h_step_38964 : Fintype.card (auxDef_8359 g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (optionDef_95 g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.aux_sym_266 (h_step_38964.trans hgg) h1
  have h_step_34781 : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.aux_sym_32 h_step_24630 hBI
  have h_step_44704 : Fintype.card (Fin g → aux_sym_10374 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.aux_sym_32 h_step_24630 (hG.up hgs (by norm_num))
  have h_step_15402 : Fintype.card (aux_sym_10374 g M) ≤ G^[3] s := hG.up h_step_24630 (by norm_num)
  have hτ : Fintype.card (optionDef_95 g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.aux_sym_266 hBI (hG.aux_sym_266 (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) ⊕
      aux_sym_10374 g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.aux_sym_266 h_step_34781 h_step_44704
    have h5 := hG.aux_sym_266 (hG.up h_step_15402 (by norm_num)) h4
    have aux_sym_10106 := hG.aux_sym_266 h5 (hG.up h1 (by norm_num))
    exact hG.aux_sym_266 aux_sym_10106 (hG.up h_step_15402 (by norm_num))
  have aux_sym_5102 : 8 * M ^ 2 ≤ G^[3] s :=
    hG.aux_sym_351 ((by norm_num : 8 ≤ 1000).trans (hG.aux_le_lem_4309 s)) (hG.up (hG.aux_sym_32 hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨optionDef_95 g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact aux_lem_32082 _ hM (hL.le aux_sym_5102 (by norm_num))
  · exact aux_lem_27872 Sum.inl_injective hsG (aux_lem_23108 hR f o)
  · exact aux_lem_27872 Function.injective_id hsG (aux_lem_7101 hR f c a)

end aux_sym_5167.aux_sym_6953.AuxNs5683
