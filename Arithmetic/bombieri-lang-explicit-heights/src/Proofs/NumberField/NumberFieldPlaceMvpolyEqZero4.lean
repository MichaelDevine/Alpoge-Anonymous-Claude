module
public import Proofs.NumberField.NumberFieldMvpolyAevalMem
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem aux_eq_zero_lem_1601 {K F' : Type} [Field K] [Field F'] (z : AuxStruct13 K F') :
    z.val 0 = 0 := by
  simp only [AuxStruct13.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem ne_zero_of_number_field_place_lem_3 (hG : aux_sym_8606 G) (h_step_43910 : AuxNs228.algHomDef_74 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : auxDef_5547 P m k u f) (aux_sym_2965 : AuxNs302 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := aeval_ne_zero_of_number_field_place_lem hG aux_sym_2965 z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with h_step_6651
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.aux_sym_10671 (u ∘ I) = 0 := by
    intro I hI
    by_contra aux_sym_5952
    exact hcon ⟨I, aux_sym_5952, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := aux_sym_2965.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (auxDef_3148 P T hind).AuxStruct302 g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact aux_sym_2965.ratio i b
      · exact (aux_sym_2965.form j b).2
      · exact (aux_sym_2965.unit l).1
      · exact (aux_sym_2965.unit l).2
  have hFc : (auxDef_3148 P T hind).AuxStruct302 g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change aux_sym_9536 g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (aux_sym_2965.unit l).1
      · exact (aux_sym_2965.unit l).2
  have aux_sym_1515 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let h_step_47882 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ h_step_47882 ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have h_step_38679 : ∀ q : ℚ, (q : P.K) ∈ h_step_47882 := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ h_step_47882 := fun i => (hmem _).2 (ha (Sum.inl i))
    have aux_sym_1391 : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ h_step_47882 :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, h_step_50655, h_step_17229, aux_sym_2961, aux_sym_7560⟩ := ne_zero_of_aeval_lem_6 hF h_step_47882 h_step_38679 b hb₀ j hj0 aux_sym_1391 U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ h_step_47882 → d⁻¹ ∈ h_step_47882 → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [aux_eq_lem_16319 O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, h_step_50655⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ h_step_17229 aux_sym_2961 aux_sym_7560
    · exact key _ (inv_ne_zero h_step_17229) aux_sym_7560 (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, aux_eq_zero_lem_1601]
      · obtain ⟨hinv, -⟩ := aux_ne_zero_lem_179 z hG hz (aux_sym_2965.coord b).1 (aux_sym_2965.coord b).2 hxb
        rw [div_eq_mul_inv, aux_eq_lem_3892 z hG hz (aux_sym_2965.coord i).1 (aux_sym_2965.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have h_step_17229 : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, aux_eq_zero_lem_1601, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(aux_ne_zero_lem_179 z hG hz (aux_sym_2965.unit l).1 (aux_sym_2965.unit l).2 h_step_17229).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, h_step_33747, k, hk⟩ := h_step_43910 (auxDef_3148 P T hind) g₁ _ _ a c hFa hFc aux_sym_1515 F z w.1 hz ha
  rw [eq_of_place_lem_84, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ h_step_33747 hN₀
    rw [hN1] at hk
    exact hk
  have aux_sym_6640 : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm aux_sym_6640)
    have aux_sym_6142 : u k ≠ 0 := by
      intro h
      rw [h, aux_eq_zero_lem_1601, map_zero] at hgt
      linarith
    rw [(aux_ne_zero_lem_179 z hG hz (aux_sym_2965.unit k).1 (aux_sym_2965.unit k).2 aux_sym_6142).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end aux_sym_5167.AuxNs890.AuxNs1452
