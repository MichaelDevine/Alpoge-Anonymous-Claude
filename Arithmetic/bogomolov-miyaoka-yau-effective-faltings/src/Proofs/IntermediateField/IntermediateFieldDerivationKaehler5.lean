import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs1598

open aux_sym_5167.V.aux_sym_956

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem kaehler_lem_2 (p : ℕ) (a : K) (w : Fin p → K) :
    wedgeD_2 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold wedgeD_2
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem eq_zero_of_kaehler_lem (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    wedgeD_2 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [kaehler_lem_2]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem of_kaehler_lem (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    wedgeD_2 L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • wedgeD_2 L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • wedgeD_2 L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [kaehler_lem_2, kaehler_lem_2, kaehler_lem_2, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem kaehler_eq_zero_lem [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem eq_zero_of_kaehler_lem_2 {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    aux_sym_198 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold aux_sym_198
  exact Finset.sum_eq_zero fun a _ => by rw [eq_zero_of_kaehler_lem p s (y a) h, smul_zero]

theorem aux_lem_3844 {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    aux_sym_198 L (fun a => u * c a) y = u • aux_sym_198 L c y := by
  simp [aux_sym_198, Finset.smul_sum, mul_smul]

end

theorem aux_mem_lem_22 {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end AuxNs1598

namespace AuxNs1598

open aux_sym_5167.V.aux_sym_956

theorem aux_sym_188 {h_step_43083 K K' : Type} [Field h_step_43083] [CharZero h_step_43083] [Field K] [Algebra h_step_43083 K] [Field K']
    [Algebra h_step_43083 K'] [Algebra K K'] [IsScalarTower h_step_43083 K K'] [Algebra.IsAlgebraic K K']
    (trdeg : auxDef_11861) (aux_sym_1781 : derivationSumDef_9) (dual : Dual) (extend : AuxNs289)
    (hX : Nonempty (AuxNs400 h_step_43083 K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : aux_sym_198 h_step_43083 (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    aux_sym_198 h_step_43083 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg h_step_43083 K hX
  obtain ⟨D, hD⟩ := (dual h_step_43083 K n z).1 hz
  have hz' : IsTranscendenceBasis h_step_43083 (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual h_step_43083 K' n _).1 hz'
  have aux_sym_9549 : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend h_step_43083 K h_step_43083 K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply h_step_43083 K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have h_step_19501 : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (aux_sym_14 (D ∘ J) v) = aux_sym_14 (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold aux_sym_14
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [aux_sym_9549]
  have h0 : aux_sym_198 h_step_43083 (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [aux_sym_198]
  have hK' := ((aux_sym_1781 h_step_43083 K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((aux_sym_1781 h_step_43083 K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, h_step_19501, Fin.comp_cons]
      rfl)
  rw [key]
  simp [aux_sym_198]

theorem alg_hom_lem_92 {h_step_43083 K K' : Type} [Field h_step_43083] [Field K] [Algebra h_step_43083 K] [Field K']
    [Algebra h_step_43083 K'] [Algebra K K'] [IsScalarTower h_step_43083 K K'] (root : AuxNs153) (transport : auxDef_181)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (aux_sym_5417 : ∀ O : ValuationSubring K, (∀ a : h_step_43083, algebraMap h_step_43083 K a ∈ O) →
      sumProdDef_2 O (aux_sym_215 (m + 1) (aux_sym_198 h_step_43083 c y) g))
    (O' : ValuationSubring K') (h_step_27837 : ∀ a : h_step_43083, algebraMap h_step_43083 K' a ∈ O') :
    prodDef_20 O' (aux_sym_198 h_step_43083 (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : h_step_43083, algebraMap h_step_43083 K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact h_step_27837 a
  obtain ⟨t1, c1, aux_sym_2778, hc1, he⟩ := root h_step_43083 K p m (O'.comap φ) (aux_sym_198 h_step_43083 c y) g hg (aux_sym_5417 _ hO)
  have ht := transport h_step_43083 K h_step_43083 K' φ p t t1 c y (fun a => c1 a / ∏ i, aux_sym_2778 a i) aux_sym_2778
    (fun a => ⟨a, IsScalarTower.algebraMap_apply h_step_43083 K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (aux_sym_2778 a i), fun a => ?_, ?_⟩
  · apply aux_mem_lem_22 _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [aux_lem_3844]
    change u • aux_sym_198 h_step_43083 (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← aux_lem_3844]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end AuxNs1598

namespace AuxNs1598

open aux_sym_5167.V.aux_sym_956

theorem intermediate_field_nonempty_lem {h_step_43083 K Ω : Type} [Field h_step_43083] [Field K] [Algebra h_step_43083 K] [Field Ω] [Algebra K Ω]
    [Algebra h_step_43083 Ω] [IsScalarTower h_step_43083 K Ω] (X : AuxNs400 h_step_43083 K) (aux_sym_6612 h_step_6593 : Ω) (hr : aux_sym_6612 ≠ 0)
    (hσ : h_step_6593 ≠ 0) : Nonempty (AuxNs400 h_step_43083 (IntermediateField.adjoin K ({aux_sym_6612, h_step_6593} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({aux_sym_6612, h_step_6593} : Set Ω)
  let r : E := ⟨aux_sym_6612, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_step_6593, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have h_step_38859 : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin h_step_43083 (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin h_step_43083 (Set.range X.x) :=
        X.intermediate_field_fld_3 ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom h_step_43083 K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({aux_sym_6612, h_step_6593} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have h_step_11615 : r ∈ A := IntermediateField.subset_adjoin h_step_43083 _ ⟨_, hxr⟩
      have h_step_27709 : σ ∈ A := IntermediateField.subset_adjoin h_step_43083 _ ⟨_, h_step_38859⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, h_step_11615, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, h_step_27709, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', aux_sym_7719, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ aux_sym_7719

end AuxNs1598

namespace AuxNs1598

open aux_sym_5167.V.aux_sym_956

section

variable {h_step_43083 E : Type} [Field h_step_43083] [Field E] [Algebra h_step_43083 E]

theorem eq_zero_of_sum_lem_21 {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, wedgeD_2 h_step_43083 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, wedgeD_2 h_step_43083 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    aux_sym_198 h_step_43083 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD_2 h_step_43083 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • wedgeD_2 h_step_43083 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • wedgeD_2 h_step_43083 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => of_kaehler_lem p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • aux_sym_198 h_step_43083 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← aux_lem_3844]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem aux_lem_3561 {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : aux_sym_198 h_step_43083 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    aux_sym_198 h_step_43083 c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD_2 h_step_43083 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • wedgeD_2 h_step_43083 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [of_kaehler_lem p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold aux_sym_198 at h ⊢
  calc ∑ a, c a • wedgeD_2 h_step_43083 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • wedgeD_2 h_step_43083 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end AuxNs1598

namespace AuxNs1598

open aux_sym_5167.V.aux_sym_956

theorem aux_decl_21 {h_step_43083 K : Type} [Field h_step_43083] [Algebra h_step_43083 ℂ] [CharZero h_step_43083] [Field K] [Algebra h_step_43083 K]
    (trdeg : auxDef_11861) (aux_sym_1781 : derivationSumDef_9) (dual : Dual) (transport : auxDef_181) (extend : AuxNs289)
    (root : AuxNs153) (aux_sym_3917 : algHomComplexSumDef_2) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (AuxNs400 h_step_43083 K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (aux_sym_5417 : ∀ O : ValuationSubring K, (∀ a : h_step_43083, algebraMap h_step_43083 K a ∈ O) →
      sumProdDef_2 O (aux_sym_215 (m + 1) (aux_sym_198 h_step_43083 c y) f) ∧
        sumProdDef_2 O (aux_sym_215 (m + 1) (aux_sym_198 h_step_43083 c y) (s * f))) :
    aux_sym_198 h_step_43083 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨aux_sym_6612, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨h_step_6593, h_step_41279⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have h_step_13259 : aux_sym_6612 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have h_step_35294 : h_step_6593 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at h_step_41279
    exact hs h_step_41279
  set E := IntermediateField.adjoin K ({aux_sym_6612, h_step_6593} : Set (AlgebraicClosure K))
  have h_step_6774 : Nonempty (AuxNs400 h_step_43083 E) := intermediate_field_nonempty_lem hX.some aux_sym_6612 h_step_6593 h_step_13259 h_step_35294
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨aux_sym_6612, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_step_6593, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext h_step_41279
  have hr1 : r ≠ 0 := fun h => h_step_13259 (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := aux_sym_3917 h_step_43083 E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) h_step_6774
    (fun O' h_step_27837 => alg_hom_lem_92 root transport c y f r hf hr (fun O hO => (aux_sym_5417 O hO).1) O' h_step_27837)
  have h2 := aux_sym_3917 h_step_43083 E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) h_step_6774
    (fun O' h_step_27837 => alg_hom_lem_92 root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (aux_sym_5417 O hO).2) O' h_step_27837)
  have h3 := eq_zero_of_sum_lem_21 σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply aux_sym_188 (K' := E) trdeg aux_sym_1781 dual extend hX c y s
  exact aux_lem_3561 m σ (φ s) hσ _ _ h3

end AuxNs1598

theorem AuxNs1598 : auxDef_10974 := by
  intro trdeg aux_sym_1781 dual transport extend root aux_sym_6042 aux_sym_3917 L K _ _ _ _ p m t c y f s
    hX hf aux_sym_5417
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact AuxNs1598.eq_zero_of_kaehler_lem_2 c y s (AuxNs1598.kaehler_eq_zero_lem hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := aux_sym_6042 L K p (aux_sym_198 L c y) f fun O hO => (aux_sym_5417 O hO).1
      have h2 := aux_sym_6042 L K p (aux_sym_198 L c y) (s * f) fun O hO => (aux_sym_5417 O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact AuxNs1598.aux_decl_21 trdeg aux_sym_1781 dual transport extend root aux_sym_3917 c y f s hX hf hs0
    aux_sym_5417

end aux_sym_5167.AuxNs4944
