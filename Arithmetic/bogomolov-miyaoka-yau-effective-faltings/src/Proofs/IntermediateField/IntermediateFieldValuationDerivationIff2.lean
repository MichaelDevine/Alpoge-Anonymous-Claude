import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace Span

theorem aux_iff_lem_1376 {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem aux_lem_47 {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra aux_sym_8036
  simp only [not_exists, not_and] at aux_sym_8036
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (aux_sym_8036 i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem aux_sym_210 {k K : Type} [Field k] [Field K] [Algebra k K] (P : aux_sym_9762 k K) : P.aux_sym_61 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.localRingDef_6 0 = 0 := by
    unfold aux_sym_9762.localRingDef_6
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [aux_sym_9762.aux_sym_61, h0, hn]

theorem aux_ne_zero_lem_389 {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (hC : AuxNs2638)
    (Φ : Frame k K) (P : aux_sym_9762 k K) {z : K} (hz : P.aux_sym_61 z = 1) :
    Φ.D z ≠ 0 ∧ P.aux_sym_61 (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.fld_1197 k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, aux_sym_210] at hz
      exact absurd hz (by norm_num)
    · rw [hC.fld_124 k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.aux_sym_4124 k K z hnc
  have hD := hC.fld_949 k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem aux_sym_7696 : auxDef_8127 := by
  intro hK hLK h_step_16045 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : AuxNs2638 := hK.aux_sym_5632
  obtain ⟨-, -, -, h_step_6366, -, h_step_6662⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (aux_sym_2217 Ω (aux_sym_2075 M G)) := hC.fld_1753 Ω F (aux_sym_2075 M G)
  obtain ⟨r, e, h_step_26873, h_step_2341⟩ := h_step_6662 (aux_sym_2217 Ω (aux_sym_2075 M G)) inferInstance
  have he : ∀ k, e k ∈ auxDef_3305 M G := fun k => by
    rw [h_step_6366]
    refine ⟨by rw [← h_step_26873]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := h_step_2341 fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have h_step_36023 : ∀ φ ∈ auxDef_3305 M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [h_step_6366] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [h_step_26873]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := h_step_2341 c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have h_step_27993 := hLK.aux_sym_7363 L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, h_step_43658, -, h_step_16706⟩ := hR β
  have hO : ∀ f ∈ auxDef_3305 M G, f / G β ∈ M.AuxStruct4 β := fun f hf => hf β
  have aux_sym_7042 : ∀ a ∈ M.AuxStruct4 β, M.ev β a ≠ 0 → (auxDef_2326 M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((h_step_16706 a ha).2.2.2).1 h
    exact (Span.aux_iff_lem_1376 _ (h_step_16706 a ha).1).1 ⟨h0, (h_step_16706 a⁻¹ hi).1⟩
  have h_step_7566 : ∀ a ∈ M.AuxStruct4 β, (auxDef_2326 M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.AuxStruct4 β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.aux_iff_lem_1376 _ (h_step_16706 a ha).1).2 h
    exact ⟨h0, (h_step_16706 a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, aux_sym_398⟩ := (h_step_27993 β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, h_step_21904⟩ := h_step_36023 φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← h_step_21904, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have h_step_11021 := aux_sym_7042 _ (hO φ hφ) (by rw [aux_sym_398]; exact one_ne_zero)
  rw [hsum] at h_step_11021
  obtain ⟨k, -, hk⟩ := Span.aux_lem_47 (auxDef_2326 M β) Finset.univ _ _ (fun j _ => h_step_43658 _ (hc j))
    (fun j _ => (h_step_16706 _ (hO _ (he j))).1) h_step_11021
  obtain ⟨aux_sym_6142, h_step_35470⟩ := h_step_7566 _ (hO _ (he k)) hk
  have h_step_44514 : e k ≠ 0 := (div_ne_zero_iff.1 aux_sym_6142).1
  rw [inv_div] at h_step_35470
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), h_step_44514, h_step_35470, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have h_step_1027 : ∀ x ∈ M.AuxStruct4 β, ∀ y ∈ M.AuxStruct4 β, x * y ∈ M.AuxStruct4 β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have h_step_29701 : ∀ f ∈ auxDef_3305 M G, f / e k ∈ M.AuxStruct4 β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact h_step_1027 _ (hO f hf) _ h_step_35470
  have h_step_1592 : ∀ o ∈ M.AuxStruct4 β, M.gen X β * X.D o ∈ M.AuxStruct4 β := fun o ho =>
    (((h_step_16045 L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, h_step_26621, -⟩ := (h_step_27993 β).2 hd
  obtain ⟨c₂, hc₂, h_step_54792⟩ := h_step_36023 φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.AuxStruct4 β := h_step_29701 _ hφ₂
  have h_step_18087 : M.gen X β * X.D (φ₂ / e k) ∈ M.AuxStruct4 β := h_step_1592 _ hψ
  have hw : (auxDef_2326 M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.toAuxStruct159
    have aux_sym_5649 := hM.par β
    obtain ⟨-, h_step_7652, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have h_step_9735 := ((hK.loc.fld_2024 L Ω F t hB X b).1 _ _ h_step_7652).2
    have hrd := hK.loc.fld_2277 L Ω F t hB X b S M hM
    have aux_sym_1561 : ∀ a ∈ M.AuxStruct4 β, β.2.aux_decl_218 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (h_step_16706 a ha).1).2
    have h_step_42627 : M.red β.1 1 = 1 := by simpa using hV.aux_sym_4371 β.1 1
    have hu : e k / G β ∈ M.AuxStruct4 β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.aux_sym_6601 _ _ _ h_step_35470.2.1 hu.2.1, h1, h_step_42627]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have h_step_3624 : β.2.aux_sym_61 (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.aux_sym_7194 L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.aux_sym_61 (1 : S.K β.1) = 0 := by
        simpa using hC.fld_124 L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (aux_sym_1561 _ h_step_35470).resolve_left hx0
      have h4 := (aux_sym_1561 _ hu).resolve_left hy0
      omega
    have h_step_1004 : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.aux_sym_210] at h_step_26621
      exact absurd h_step_26621 (by norm_num)
    have h_step_36598 : β.2.aux_sym_61 (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.aux_sym_6601 _ _ _ (hO _ hφ₂).2.1 h_step_35470.2.1, hC.aux_sym_7194 L (S.K β.1) β.2 _ _ h_step_1004 hx0, h_step_26621,
        h_step_3624, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (h_step_9735 _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (h_step_9735 _).trans aux_sym_5649.1.2.1
    have h_step_11615 : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [AuxStruct121.aux_sym_8801] using hrd β.1 _ hψ.2.1
    have h_step_16523 : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [AuxStruct121.aux_sym_8801] using hrd β.1 _ aux_sym_5649.1.2.1
    obtain ⟨h_step_24464, h_step_45743⟩ := Span.aux_ne_zero_lem_389 hC (S.X β.1) β.2 h_step_36598
    obtain ⟨h_step_43624, h_step_13365⟩ := Span.aux_ne_zero_lem_389 hC (S.X β.1) β.2 aux_sym_5649.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => h_step_43624 (by
      rw [← h_step_16523, h, zero_div]
      exact (hV.aux_sym_2057 _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [AuxStruct121.gen, hβ]
    have h_step_4910 : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have h_step_23599 : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← h_step_11615, ← h_step_16523, h_step_4910]
      exact hV.aux_sym_6601 _ _ _ h_step_18087.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => h_step_24464 (by rw [h_step_23599, h, zero_mul])
    have h_step_33430 : β.2.aux_sym_61 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.aux_sym_7194 L (S.K β.1) β.2 _ _ hw0 h_step_43624
      rw [← h_step_23599] at h1
      omega
    refine aux_sym_7042 _ h_step_18087 fun h0 => ?_
    have h1 := hC.aux_sym_7926 L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have h_step_11829 : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← h_step_54792, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [h_step_11829] at hw
  obtain ⟨j, -, hj⟩ := Span.aux_lem_47 (auxDef_2326 M β) Finset.univ _ _ (fun j _ => h_step_43658 _ (hc₂ j))
    (fun j _ => (h_step_16706 _ (h_step_1592 _ (h_step_29701 _ (he j)))).1) hw
  obtain ⟨hj0, h_step_44046⟩ := h_step_7566 _ (h_step_1592 _ (h_step_29701 _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    h_step_1592 _ (h_step_29701 _ (he j)), h_step_44046⟩

end aux_sym_5167.AuxNs6225.AuxNs18
