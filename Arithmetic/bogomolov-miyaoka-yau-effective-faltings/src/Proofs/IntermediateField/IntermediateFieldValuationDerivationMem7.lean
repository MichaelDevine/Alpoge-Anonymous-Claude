import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs5368

open Polynomial

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem aux_sym_8037 (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) {s : E}
    (hs : s ∈ D) (f : L[X]) : aeval s f ∈ D := by
  induction f using Polynomial.induction_on with
  | C a => simpa using hL a
  | add p q hp hq => simpa using D.add_mem _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact D.mul_mem _ _ h hs

theorem of_poly_alg_hom_lem_13 [CharZero L] (s : E) (hs : Transcendental L s)
    (hE : ∀ x : E, ∃ r q : L[X], x = aeval s r / aeval s q)
    (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) (h_step_33768 : s ∈ D)
    (hT : D.valuation (s ^ 6 - 1) < 1) : AuxNs5700 D (s ^ 6 - 1) := by
  have aux_sym_398 : ∀ f : L[X], f ≠ 0 → aeval s f ≠ 0 := fun f hf h0 => hs ⟨f, hf, h0⟩
  have hle : ∀ f : L[X], D.valuation (aeval s f) ≤ 1 :=
    fun f => (D.valuation_le_one_iff _).2 (aux_sym_8037 D hL h_step_33768 f)
  set T : L[X] := X ^ 6 - C 1 with h_step_53689
  have hTs : aeval s T = s ^ 6 - 1 := by simp [h_step_53689]
  have aux_sym_4786 : T ≠ 0 := fun h => aux_sym_398 _ (X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1)
    (by rw [← h_step_53689, h, map_zero])
  rw [← hTs] at hT ⊢
  obtain ⟨P, hirr, h_step_44540, hP⟩ : ∃ P : L[X], Irreducible P ∧ P ∣ T ∧ D.valuation (aeval s P) < 1 := by
    refine WfDvdMonoid.induction_on_irreducible (motive := fun a : L[X] => a ≠ 0 →
      D.valuation (aeval s a) < 1 → ∃ P : L[X], Irreducible P ∧ P ∣ a ∧
        D.valuation (aeval s P) < 1) T (fun h => absurd rfl h) ?_ ?_ aux_sym_4786 hT
    · intro u hu _ hlt
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : D.valuation (aeval s u) * D.valuation (aeval s w) = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one, map_one]
      exfalso
      have := mul_le_of_le_one_right (zero_le (a := D.valuation (aeval s u))) (hle w)
      rw [h1] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro a i ha hi ih _ hlt
      by_cases hiv : D.valuation (aeval s i) < 1
      · exact ⟨i, hi, dvd_mul_right i a, hiv⟩
      · have h1 : D.valuation (aeval s i) = 1 := le_antisymm (hle i) (not_lt.1 hiv)
        rw [map_mul, map_mul, h1, one_mul] at hlt
        obtain ⟨P, hP1, hP2, h_step_9506⟩ := ih ha hlt
        exact ⟨P, hP1, dvd_mul_of_dvd_right hP2 i, h_step_9506⟩
  have aux_sym_2075 : ∀ f : L[X], D.valuation (aeval s f) < 1 → P ∣ f := by
    intro f hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 : D.valuation (aeval s (a * P + b * f)) < 1 := by
      rw [map_add]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hP
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle b)) hf
    rw [hab, map_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨Q, hQ⟩ := h_step_44540
  have hsq : Squarefree T :=
    (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
  have h_step_40344 : D.valuation (aeval s Q) = 1 := by
    refine le_antisymm (hle Q) (not_lt.1 fun hlt => hirr.not_isUnit (hsq P ?_))
    obtain ⟨R, hR⟩ := aux_sym_2075 Q hlt
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  set γ := D.valuation (aeval s P) with hγ
  have h_step_38036 : D.valuation (aeval s T) = γ := by rw [hQ, map_mul, map_mul, h_step_40344, mul_one]
  have h_step_29846 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (aux_sym_398 P hirr.ne_zero))
  have hfac : ∀ f : L[X], f ≠ 0 → ∃ k : ℕ, D.valuation (aeval s f) = γ ^ k := by
    intro f hf
    obtain ⟨k, f', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨k, ?_⟩
    have h1 : D.valuation (aeval s f') = 1 :=
      le_antisymm (hle f') (not_lt.1 fun hlt => hnd (aux_sym_2075 f' hlt))
    rw [map_mul, map_mul, h1, mul_one, map_pow, map_pow]
  refine ⟨aux_sym_398 T aux_sym_4786, fun x => ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hT⟩⟩
  rw [h_step_38036]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  obtain ⟨r, q, hrq⟩ := hE x
  have hq : q ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, div_zero])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, zero_div])
  have hmul : x * aeval s q = aeval s r := by rw [hrq, div_mul_cancel₀ _ (aux_sym_398 q hq)]
  obtain ⟨aux_sym_6806, h_step_20869⟩ := hfac r hr
  obtain ⟨aux_sym_5119, h_step_36560⟩ := hfac q hq
  have aux_sym_1515 : D.valuation x * γ ^ aux_sym_5119 = γ ^ aux_sym_6806 := by rw [← h_step_36560, ← h_step_20869, ← map_mul, hmul]
  have h_step_33313 : γ < 1 := hP
  have hpos : 0 < γ ^ aux_sym_5119 := pow_pos h_step_29846 aux_sym_5119
  have hk : aux_sym_5119 + 1 ≤ aux_sym_6806 := by
    by_contra hlt
    have h1 : γ ^ aux_sym_5119 ≤ γ ^ aux_sym_6806 :=
      (pow_le_pow_iff_right_of_lt_one₀ h_step_29846 h_step_33313).2 (by omega)
    have h2 : γ ^ aux_sym_6806 < 1 * γ ^ aux_sym_5119 := by
      rw [← aux_sym_1515]
      exact (mul_lt_mul_iff_left₀ hpos).2 hx
    rw [one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have h3 : γ ^ aux_sym_6806 ≤ γ ^ (aux_sym_5119 + 1) := (pow_le_pow_iff_right_of_lt_one₀ h_step_29846 h_step_33313).2 hk
  rw [← aux_sym_1515, pow_succ, mul_comm (γ ^ aux_sym_5119) γ] at h3
  exact (mul_le_mul_iff_left₀ hpos).1 h3


theorem aux_decl_46 {D : ValuationSubring E} {c z : E} (hc : c ∈ D) (hz : z ∈ D) :
    auxDef_11757 L 1 2 (D : Set E)
      (c • (PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD_2 L 1 ![z] : PluriFormInternal L E 1 2)) :=
  ⟨1, fun _ => c, fun _ _ => ![z], fun _ => hc, fun _ _ j => by fin_cases j; exact hz, by simp⟩

theorem aux_lem_572 {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ ^ 2 * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp

theorem aux_eq_lem_186 {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    t * (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp


variable (L) in
def aux_sym_198 (s : E) : PluriFormInternal L E 1 2 := PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD_2 L 1 ![s]

def coeff (s : E) : Fin 2 → E := ![(s ^ 6 - 1)⁻¹, s * (s ^ 6 - 1)⁻¹]

theorem coeff_lem_59 {D : ValuationSubring E} {s : E} (hs : s ∈ D) (aux_sym_4786 : s ^ 6 - 1 ≠ 0)
    (i : Fin 2) : auxDef_11757 L 1 2 (D : Set E) ((s ^ 6 - 1) ^ 1 • (coeff s i • aux_sym_198 L s)) := by
  have hmem : (s ^ 6 - 1) ^ 1 * coeff s i ∈ D := by
    fin_cases i
    · simp [coeff, mul_inv_cancel₀ aux_sym_4786]
    · have : (s ^ 6 - 1) * (s * (s ^ 6 - 1)⁻¹) = s := by field_simp
      simpa [coeff, this] using hs
  rw [smul_smul]
  exact aux_decl_46 hmem hs

theorem coeff_lem_41 {D : ValuationSubring E} {s π : E} (hs : s ∈ D) (h_step_47183 : (s ^ 6 - 1)⁻¹ ∈ D)
    (i : Fin 2) : auxDef_11757 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • aux_sym_198 L s)) := by
  have hmem : π ^ 0 * coeff s i ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · simpa [coeff] using h_step_47183
    · simpa [coeff] using mul_mem hs h_step_47183
  rw [smul_smul]
  exact aux_decl_46 hmem hs

theorem aux_eq_lem_10657 (s : E) : aux_sym_198 L s = s ^ 4 • aux_sym_198 L s⁻¹ := by
  have hd : KaehlerDifferential.D L E s = (-s ^ 2) • KaehlerDifferential.D L E s⁻¹ := by
    have := Derivation.leibniz_inv (KaehlerDifferential.D L E) s⁻¹
    simpa only [inv_inv] using this
  have h_step_18723 : wedgeD_2 L 1 ![s] = (-s ^ 2) • wedgeD_2 L 1 ![s⁻¹] := by
    have hf : (fun i : Fin 1 => KaehlerDifferential.D L E (![s] i)) =
        fun i => (fun _ => -s ^ 2) i • KaehlerDifferential.D L E (![s⁻¹] i) := by
      funext i
      fin_cases i
      exact hd
    unfold wedgeD_2
    rw [hf, AlternatingMap.map_smul_univ]
    simp
  unfold aux_sym_198
  rw [h_step_18723, MultilinearMap.map_smul_univ (PiTensorProduct.tprod E) (fun _ => -s ^ 2)
    (fun _ : Fin 2 => wedgeD_2 L 1 ![s⁻¹])]
  congr 1
  simp
  ring

theorem coeff_lem_51 {D : ValuationSubring E} {s π : E} (hs0 : s ≠ 0) (aux_sym_4786 : s ^ 6 - 1 ≠ 0)
    (hs : s⁻¹ ∈ D) (hs1 : D.valuation s⁻¹ < 1) (i : Fin 2) :
    auxDef_11757 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • aux_sym_198 L s)) := by
  have h1s : (1 - s⁻¹ ^ 6)⁻¹ ∈ D := by
    refine (D.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le hs1 (by norm_num)), inv_one]
  have hmem : π ^ 0 * coeff s i * s ^ 4 ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · have h := aux_lem_572 hs0 aux_sym_4786
      simp only [coeff, Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
      rw [h]
      exact mul_mem (pow_mem hs 2) h1s
    · have h := aux_eq_lem_186 hs0 aux_sym_4786
      simp only [coeff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
      rw [h]
      exact mul_mem hs h1s
  rw [aux_eq_lem_10657, smul_smul, smul_smul]
  exact aux_decl_46 hmem hs

theorem aux_le_lem_115 {K : Type} [Field K] [Algebra L K] (h_step_47409 : AuxNs137) {t : K}
    (hyp : ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) →
      O.valuation (t ^ 6 - 1) < 1 →
        ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2)
    {F : IntermediateField L K} (X : AuxNs400 L K) (D : ValuationSubring F) {t' : F}
    (h_step_38170 : algebraMap F K t' = t) (hU : AuxNs5700 D (t' ^ 6 - 1)) :
    2 ≤ intermediateFieldEnnrealNnrealDef X 1 F D := by
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h_step_13515 => ?_
  obtain ⟨hO, hcomap, π', u, hπ', hu, he⟩ := h_step_13515
  have h_step_46242 := (h_step_47409 L K X O hO).1
  have hT := hU.aux_lem_166
  have h_step_73 : D.valuation (t' ^ 6 - 1) = D.valuation u := hU.eq hu
  rw [← hcomap] at h_step_73 hT
  have hTK : algebraMap F K (t' ^ 6 - 1) = t ^ 6 - 1 := by
    rw [map_sub, map_pow, map_one, h_step_38170]
  have h1 := (comap_iff_of_ring_hom_lem_24 (algebraMap F K) O _ _).1 h_step_73.le
  have h2 := (comap_iff_of_ring_hom_lem_24 (algebraMap F K) O _ _).1 h_step_73.ge
  rw [hTK] at h1 h2
  have h_step_21574 : O.valuation (t ^ 6 - 1) < 1 := by
    have := (comap_iff_of_ring_hom_lem_4 (algebraMap F K) O _).1 hT
    rwa [hTK] at this
  obtain ⟨ξ, hξ, h_step_28997⟩ := hyp O h_step_46242 h_step_21574
  have h_step_14767 : O.valuation ξ ≤ O.valuation π' := (hπ'.2 ξ).1 hξ
  have hpos : 0 < O.valuation π' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ'.1)
  have aux_sym_1515 : O.valuation (u : K) = O.valuation (t ^ 6 - 1) := le_antisymm h2 h1
  have hle : O.valuation π' ^ e ≤ O.valuation π' ^ 2 := by
    rw [← he, aux_sym_1515]
    exact h_step_28997.trans (pow_le_pow_left₀ zero_le h_step_14767 2)
  have h_step_1831 : 2 ≤ e := (pow_le_pow_iff_right_of_lt_one₀ hpos hπ'.aux_lem_166).1 hle
  simp only [Pi.one_apply, mul_one]
  exact_mod_cast h_step_1831

end AuxNs5368

theorem AuxNs5368 : auxDef_6285 := by
  intro h_step_44120 h_step_47409 L K _ _ _ _ t ht hyp
  set E := IntermediateField.adjoin L {t} with h_step_41183
  obtain ⟨t', h_step_36891⟩ : ∃ t' : E, (t' : K) = t :=
    ⟨⟨t, IntermediateField.mem_adjoin_simple_self L t⟩, rfl⟩
  have h_step_38170 : algebraMap E K t' = t := h_step_36891
  have ht' : Transcendental L t' := by
    rw [← h_step_38170] at ht
    exact (transcendental_algebraMap_iff (algebraMap E K).injective).1 ht
  have aux_sym_9449 : t' ≠ 0 := ht'.ne_zero
  have aux_sym_4786 : t' ^ 6 - 1 ≠ 0 := fun h => ht' ⟨Polynomial.X ^ 6 - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]; exact h⟩
  have hE : ∀ x : E, ∃ r q : Polynomial L,
      x = Polynomial.aeval t' r / Polynomial.aeval t' q := by
    intro x
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff L (x : K)).1 x.2
    refine ⟨r, q, (algebraMap E K).injective ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, h_step_38170]
    exact h
  have hind : AlgebraicIndependent L ![t'] := algebraicIndependent_unique_type_iff.2 ht'
  have h_step_47145 : ∀ (S : Subalgebra L E), t' ∈ S → ∀ f : Polynomial L, Polynomial.aeval t' f ∈ S :=
    fun S hS f => Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)
      (Polynomial.aeval_mem_adjoin_singleton L t')
  have htop : IntermediateField.adjoin L (Set.range ![(1 : E), t']) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨r, q, rfl⟩ := hE y
    have hmem : t' ∈ IntermediateField.adjoin L (Set.range ![(1 : E), t']) :=
      IntermediateField.subset_adjoin L _ ⟨1, rfl⟩
    exact div_mem (h_step_47145 _ hmem r) (h_step_47145 _ hmem q)
  have aux_sym_6778 : IsTranscendenceBasis L ![t'] := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).2 ⟨fun y => ?_⟩
    obtain ⟨r, q, rfl⟩ := hE y
    have h : ∀ f : Polynomial L,
        IsAlgebraic (Algebra.adjoin L (Set.range ![t'])) (Polynomial.aeval t' f) := fun f =>
      isAlgebraic_algebraMap (⟨_, h_step_47145 _ (show t' ∈ Algebra.adjoin L (Set.range ![t']) from
        Algebra.subset_adjoin ⟨0, rfl⟩) f⟩ :
        Algebra.adjoin L (Set.range ![t']))
    rw [div_eq_mul_inv]
    exact (h r).mul (h q).inv
  obtain ⟨h1, -, h3⟩ := h_step_44120 L E 1
  obtain ⟨aux_sym_4569, h_step_38058⟩ := h1 ![t'] hind
  obtain ⟨ev, aux_sym_398⟩ := h3 2 aux_sym_4569
  have h_step_54012 : ev (AuxNs5368.aux_sym_198 L t') = 1 := by
    have h := aux_sym_398 fun _ => ![t']
    refine h.trans ?_
    have hD0 : aux_sym_4569 0 t' = 1 := by simpa using h_step_38058 0 0
    simp [aux_sym_14, hD0]
  refine ⟨⟨⟨1, ![1, t'], rfl, by intro b; fin_cases b <;> simp [aux_sym_9449], htop⟩⟩, 1, one_pos,
    ⟨![t'], aux_sym_6778⟩, fun X Y _ _ _ =>
      ⟨2, fun i => AuxNs5368.coeff t' i • AuxNs5368.aux_sym_198 L t',
      ⟨?_, ![t'], hind, ?_⟩, ?_⟩⟩
  · intro h
    have := congrArg ev h
    rw [map_smul, h_step_54012, map_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero aux_sym_4786 (by simpa [AuxNs5368.coeff] using this)
  · intro i
    have hc1 : AuxNs5368.coeff t' (Fin.succ 0) = ![t'] 0 * AuxNs5368.coeff t' 0 := by
      simp [AuxNs5368.coeff]
    rw [Fin.fin_one_eq_zero i]
    beta_reduce
    rw [smul_smul, hc1]
  intro i D hD
  beta_reduce
  obtain ⟨h_step_6363, π, hπ⟩ := h_step_47409 L E Y D hD
  have hμ1 : 1 ≤ intermediateFieldEnnrealNnrealDef X 1 E D := le_of_intermediate_field_ennreal_lem_2 (fun _ => le_rfl) E D
  have h_step_47520 : ((0 : ℕ) : ENNReal) + ((2 : ℕ) : ENNReal) / intermediateFieldEnnrealNnrealDef X 1 E D ≤
      ((2 : ℕ) : ENNReal) := by
    have : (2 : ENNReal) / intermediateFieldEnnrealNnrealDef X 1 E D ≤ 2 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hμ1)
    simpa using this
  by_cases h_step_13995 : t' ∈ D
  · have h_step_26337 : t' ^ 6 - 1 ∈ D := sub_mem (pow_mem h_step_13995 6) (one_mem D)
    by_cases hT : D.valuation (t' ^ 6 - 1) < 1
    · have hU := AuxNs5368.of_poly_alg_hom_lem_13 t' ht' hE D h_step_6363 h_step_13995 hT
      have h_step_55639 := AuxNs5368.aux_le_lem_115 h_step_47409 hyp X D h_step_38170 hU
      refine ⟨t' ^ 6 - 1, 1, hU, ?_, AuxNs5368.coeff_lem_59 h_step_13995 aux_sym_4786 i⟩
      have : (2 : ENNReal) / intermediateFieldEnnrealNnrealDef X 1 E D ≤ 1 :=
        ENNReal.div_le_of_le_mul (a := 2) (b := 1) (c := intermediateFieldEnnrealNnrealDef X 1 E D)
          (by rw [one_mul]; exact h_step_55639)
      have h2 : (1 : ENNReal) + 2 / intermediateFieldEnnrealNnrealDef X 1 E D ≤ 2 :=
        calc (1 : ENNReal) + 2 / intermediateFieldEnnrealNnrealDef X 1 E D ≤ 1 + 1 := add_le_add le_rfl this
          _ = 2 := one_add_one_eq_two
      simpa using h2
    · have h_step_47183 : (t' ^ 6 - 1)⁻¹ ∈ D := by
        refine (D.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, le_antisymm ((D.valuation_le_one_iff _).2 h_step_26337) (not_lt.1 hT), inv_one]
      exact ⟨π, 0, hπ.1, h_step_47520, AuxNs5368.coeff_lem_41 h_step_13995 h_step_47183 i⟩
  · have hs : t'⁻¹ ∈ D := (D.mem_or_inv_mem t').resolve_left h_step_13995
    have hs1 : D.valuation t'⁻¹ < 1 :=
      (Valuation.one_lt_val_iff _ aux_sym_9449).1 (not_le.1 fun h => h_step_13995 ((D.valuation_le_one_iff _).1 h))
    exact ⟨π, 0, hπ.1, h_step_47520, AuxNs5368.coeff_lem_51 aux_sym_9449 aux_sym_4786 hs hs1 i⟩

end aux_sym_5167.AuxNs4562
