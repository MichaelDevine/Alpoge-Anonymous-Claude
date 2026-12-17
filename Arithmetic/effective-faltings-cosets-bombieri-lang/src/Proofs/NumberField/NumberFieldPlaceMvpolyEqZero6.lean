module
public import Proofs.NumberField.NumberFieldPlaceMvpolyEqZero4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

section Helpers
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_eq_zero_lem_320 : z.val 0 = 0 := by
  simp only [AuxStruct13.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem aux_eq_lem_16657 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [AuxStruct13.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem aux_eq_lem_4586 {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [AuxStruct13.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem ne_zero_of_number_field_place_lem_4 (hG : aux_sym_8606 G) (h_step_43910 : AuxNs228.algHomDef_74 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : auxDef_5547 P m k u f) (aux_sym_2965 : AuxNs302 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.aux_sym_10671 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.aux_sym_10671 (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, aux_sym_9536 g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => aux_mem_lem_1526 z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := aeval_ne_zero_of_number_field_place_lem hG aux_sym_2965 z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, h_step_48169, h_step_4208⟩ := ne_zero_of_number_field_place_lem_3 hG h_step_43910 hind hF aux_sym_2965 z hz w hN hD
  obtain ⟨I, hIS, h_step_36687⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.aux_sym_10671 (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.aux_sym_10671 (u ∘ I)))) ⟨I₀, by simpa [U, h_step_48169] using h_step_4208⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS h_step_36687
  obtain ⟨h_step_29923, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, h_step_29923, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, aux_eq_zero_lem_320, map_zero]
    positivity
  obtain ⟨h_step_6039, h_step_49652⟩ := aux_ne_zero_lem_179 z hG hz (aux_sym_2965.coord b).1 (aux_sym_2965.coord b).2 (P.x_ne b)
  obtain ⟨hJi, h_step_35628⟩ := aux_ne_zero_lem_179 z hG hz (aux_sym_2965.jac I I).1 (aux_sym_2965.jac I I).2.1 hI0
  have h_step_23679 : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_step_49652).symm
  have h_step_54908 : 0 < w (z.val (P.aux_sym_10671 (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_step_35628).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.aux_sym_10671 (u ∘ I'.1) / P.aux_sym_10671 (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := aux_sym_2965.card
  have hτ : Fintype.card (auxDef_3148 P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, aux_sym_9536 g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact aux_sym_2965.ratio i' b
    · exact (aux_sym_2965.form j b).2
    · exact (aux_sym_2965.jac I I'.1).2.2
  have aux_sym_9897 : ∀ o, aux_sym_9536 g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact aux_sym_2965.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (aux_sym_2965.unit l.1).1
      · exact (aux_sym_2965.unit l.1).2
  have aux_sym_4153 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, aux_eq_lem_16657 z (hA _ (aux_sym_2965.coord i').1) (hA _ (aux_sym_2965.coord b).2), h_step_6039,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') h_step_23679.le
    · exact hj1
    · change w (z.val (P.aux_sym_10671 (u ∘ I'.1) / P.aux_sym_10671 (u ∘ I))) ≤ 1
      by_cases h0 : P.aux_sym_10671 (u ∘ I'.1) = 0
      · rw [h0, zero_div, aux_eq_zero_lem_320, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, aux_eq_lem_16657 z (hA _ (aux_sym_2965.jac I'.1 I).1) (hA _ (aux_sym_2965.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (h_step_36687 I'.1 ⟨I'.2, h0⟩) h_step_54908.le
  have aux_sym_1515 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let h_step_47882 := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ h_step_47882 ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have h_step_38679 : ∀ q : ℚ, (q : P.K) ∈ h_step_47882 := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_step_47882 := fun i' => (hm _).2 (ha (Sum.inl i'))
    have aux_sym_1391 := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.aux_sym_10671 (u ∘ I') ≠ 0 →
        P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I) ∈ h_step_47882 := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases aux_sym_980 hF h_step_47882 h_step_38679 b hb₀ j hj0 aux_sym_1391 U I hI0 hI₀ i with
      h | ⟨l, h_step_50655, h_step_17229, aux_sym_2961, aux_sym_7560⟩
    · refine ⟨none, aux_le_lem_5722 O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, h_step_50655⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (aux_eq_lem_16319 O ((map_ne_zero _).2 h_step_17229) ((hm _).1 aux_sym_2961) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 aux_sym_7560
      · refine (aux_eq_lem_16319 O ((map_ne_zero _).2 (inv_ne_zero h_step_17229))
          ((hm _).1 aux_sym_7560) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 aux_sym_2961
  obtain ⟨N', h_step_5684, h_step_38428, o, ho⟩ :=
    h_step_43910 (auxDef_3148 P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, aux_sym_9897⟩ aux_sym_1515 F z w.1 hz aux_sym_4153
  rw [eq_of_place_lem_84, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' h_step_38428 h_step_5684).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (aux_sym_2965.coord b).1
    have h_step_46070 := hA _ (aux_sym_2965.jac I I).1
    have aux_sym_6589 := congrArg (fun y => w (z.val y)) hc
    rw [aux_eq_lem_16657 z (hA _ (aux_sym_2965.sec i).1) (hA _ (aux_sym_2965.quot I b i)),
      aux_eq_lem_16657 z (z.A.pow_mem hxA k) (z.A.pow_mem h_step_46070 m), aux_eq_lem_4586 z hxA, aux_eq_lem_4586 z h_step_46070,
      map_mul, map_mul, map_pow, map_pow] at aux_sym_6589
    rw [← aux_sym_6589]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have h_step_17229 : u l.1 ≠ 0 := by
        intro h0
        rw [h0, aux_eq_zero_lem_320, map_zero] at hgt
        linarith
      rw [(aux_ne_zero_lem_179 z hG hz (aux_sym_2965.unit l.1).1 (aux_sym_2965.unit l.1).2 h_step_17229).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end aux_sym_5167.AuxNs890.AuxNs1452
