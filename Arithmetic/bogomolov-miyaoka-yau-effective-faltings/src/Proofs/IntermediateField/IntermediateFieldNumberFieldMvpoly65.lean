import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 NumberField
open scoped ENNReal

namespace aux_sym_5167.AuxNs4562

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem AuxNs4105.aux_sym_254 {X : AuxNs400 L K} {Y : AuxNs400 L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.aux_sym_7565 c ↔ e a ∈ X.aux_sym_7565 b)
    {O : ValuationSubring K} (hO : AuxNs4105 X O) : AuxNs4105 Y (O.comap (e : K' →+* K)) := by
  obtain ⟨aux_sym_8036, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.aux_sym_7565 c →+* X.aux_sym_7565 b :=
    ((e : K' →+* K).comp (Y.aux_sym_7565 c).val.toRingHom).codRestrict (X.aux_sym_7565 b) fun a => (hc a).1 a.2
  refine ⟨fun ht => aux_sym_8036 (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def aux_sym_166 (X : AuxNs400 L K) : AuxNs400 L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  intermediate_field_fld_3 := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.intermediate_field_fld_3, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem aux_iff_lem_2054 (X : AuxNs400 L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (aux_sym_166 e X).aux_sym_7565 b ↔ e a ∈ X.aux_sym_7565 b := by
  have h : (aux_sym_166 e X).aux_sym_7565 b = (X.aux_sym_7565 b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem AuxNs4105.aux_sym_166 {X : AuxNs400 L K} {O : ValuationSubring K} (hO : AuxNs4105 X O) :
    AuxNs4105 (aux_sym_166 e X) (O.comap (e : K' →+* K)) :=
  hO.aux_sym_254 (Y := AuxNs4562.aux_sym_166 e X) e fun b => ⟨b, aux_iff_lem_2054 e X b⟩

end Transport

section auxDef_1902
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem of_ring_hom_comap_lem_3 (differentials : AuxNs134) (chain : AuxNs423) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : auxDef_11757 L n m
      (W.comap (e.symm : K →+* E) : Set K) (aux_decl_196 L m (fun i => (τ i : K)) (g : K))) :
    auxDef_11757 L n m (W : Set E) (aux_decl_196 L m τ g) := by
  obtain ⟨h_step_35907, -, aux_sym_398⟩ := differentials L K n
  obtain ⟨D, hD⟩ := h_step_35907 (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, aux_sym_398⟩ := aux_sym_398 m D
  have aux_sym_3753 : aux_sym_14 D (fun i => (τ i : K)) = 1 := by
    rw [aux_sym_14, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, aux_sym_14 D (y s r) = j s r := fun s r => by simpa only [hs, aux_sym_3753, mul_one] using hj' s r D
  have aux_sym_1515 := congrArg ev hsum
  simp only [aux_decl_196, map_smul, map_sum, aux_sym_398, aux_sym_3753, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at aux_sym_1515
  have h_step_36023 : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using aux_sym_1515)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [aux_decl_196, smul_smul, hj, MultilinearMap.map_smul_univ, h_step_36023, Finset.sum_smul]

theorem of_ennreal_nnreal_lem_4 (differentials : AuxNs134) (chain : AuxNs423) {X : AuxNs400 L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : ennrealNnrealDef X μ (aux_decl_196 L m (fun i => (τ i : K)) (g : K))) :
    ennrealNnrealDef (aux_sym_166 e X) (intermediateFieldEnnrealNnrealDef X μ E) (aux_decl_196 L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.aux_sym_254 e.symm fun b => ⟨b, fun a => by
    rw [aux_iff_lem_2054 e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [comap_iff_of_ring_hom_lem_4, comap_iff_of_ring_hom_lem_24] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.aux_sym_233)
  · rw [aux_decl_196, smul_smul] at hreg ⊢
    refine of_ring_hom_comap_lem_3 e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem aux_lem_19329 (X : AuxNs400 L K) : intermediateFieldAlgHomComapDef_5 X (aux_sym_166 e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.aux_sym_166 e

omit [CharZero L] in
theorem AuxNs3113.of_mvpoly_lem_106 {X : AuxNs400 L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : AuxNs3113 X (aux_sym_166 e X) G P) : mvpolyAlgHomAevalDef_19 G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end auxDef_1902

theorem aux_lem_24092 (differentials : AuxNs134) (chain : AuxNs423) (aux_sym_7174 : intermediateFieldDef_81)
    (aux_sym_4284 : auxDef_13646) (finite : intermediateFieldMvpolyFinsetDef) (rings : numberFieldPlaceFinrankDef_77) : intermediateFieldNumberFieldPlaceDef_6 := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have h_step_5714 : auxDef_14018 Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, aux_sym_7174 L K X Δ n n m E _ _ _ b q z ι hΔ (aux_lem_19329 e he X) hτ'
        (of_ennreal_nnreal_lem_4 e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, h_step_52789, hfin⟩ := finite L K X Δ n m E (aux_sym_166 e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((aux_sym_4284 L K X Δ n n m _ _ hΔ).1 h_step_5714)
  refine ⟨G, g, hG, fun h0 => h_step_52789 ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).of_mvpoly_lem_106 e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (intermediate_field_of_number_field_lem F)).of_mvpoly_lem_106 e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end aux_sym_5167.AuxNs4562
