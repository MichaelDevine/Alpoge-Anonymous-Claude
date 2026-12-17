module
public import Proofs.Derivation.DerivationMvpolyFinrankEq
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe30
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1449
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem mvpoly_lem_34 {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem of_mvpoly_lem_180 {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (h_step_25479 : ∀ j, ∃ n, (aux_decl_431 (law j o)).IsHomogeneous n) (h_step_9504 : ∀ j, (aux_decl_431 (law j o)).totalDegree ≤ g)
    (hσ : AuxNs70 σ) (h_step_52197 : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (mvpolyDef_190 g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := h_step_25479 j
    exact mvpoly_lem_34 hn 2 (2 * g) b (by norm_num) (by have := h_step_9504 j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := mvpoly_lem_34 hn 1 (2 * g) l one_pos (by have := h_step_52197 i; omega)
    simpa [mvpolyDef_190] using this

private theorem aeval_ne_zero_of_mvpoly_lem_24 (S : AuxNs1802) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : AuxNs70 σ) (aux_sym_5944 : mvpolyAevalDef_22 S σ) (hL : mvpolyAevalDef_47 S σ law) {e : Fin (S.r + 1) → S.E}
    {h_step_41578 : Fin (S.r + 1)} (he : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) (he₀ : e h_step_41578 = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (mvpolyDef_190 g h_step_41578 law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases h_step_28580 : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := aux_sym_5944 x hx h_step_28580
    have h_step_20619 : P.aux_sym_7508 σ := (AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 hσ hP).2 h_step_28580
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x h_step_20619 h_step_20619 hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, h_step_12282⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 he h0
    have hg : aeval x (aux_decl_431 (law j h_step_41578)) = u := by
      rw [aeval_eq_of_mvpoly_lem_111]
      have := congrFun h_step_12282 h_step_41578
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [mvpolyDef_190, hg, hu, hl]
  · push Not at h_step_28580
    obtain ⟨i, hi⟩ := h_step_28580
    exact ⟨.inr (i, l), by simp [mvpolyDef_190, hi, hl]⟩

private theorem aeval_sum_eq_of_mvpoly_lem_7 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * mvpolyDef_190 g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (aux_sym_257 g o law a j) * aeval x (aux_decl_431 (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [mvpolyDef_190, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    aux_sym_257, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem aeval_sum_of_mvpoly_lem_9 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (mvpolySumDef_43 g o law a i l) * D (x l) =
      ∑ j, aeval x (aux_sym_257 g o law a j) * mvpolyAevalSumDef_3 (law j) o i x D := by
  simp only [mvpolySumDef_43, mvpolyAevalSumDef_3, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end AuxNs1449

open MvPolynomial NumberField Module AuxNs1449 in
theorem aux_lem_13251 : auxDef_11705 := by
  intro G G' aux_sym_5952 h_step_17727 S g m n σ law hΛ hσ aux_sym_5944 hL hg h_step_52197 h_step_9504
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let aux_sym_11000 : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => mvpoly_aux_2 (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : mvpolyAevalDef_47 S σ aux_sym_11000 := by
    have h := of_mvpoly_lem_435 S hσ hL h_step_9504
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, aux_sym_5952⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [aux_sym_11000] using aux_sym_5952⟩, fun J l aux_sym_5952 => ?_⟩
    exact hs (eq.symm J) l aux_sym_5952
  have aux_sym_6026 : ∀ J l, AuxNs499 (aux_sym_11000 J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => of_mvpoly_lem_263 _ _ _
  obtain ⟨h_step_41578, e, heC, he⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (0 : S.G.AuxStruct13 S.E)
  have he₀ : e h_step_41578 = 1 := heC.2.1
  have h_step_13311 : ∀ J l, (aux_sym_11000 J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (h_step_9504 (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (subset_of_mvpoly_lem_3 _ _ _)
  have h_step_36395 : ∀ J, (aux_decl_431 (aux_sym_11000 J h_step_41578)).totalDegree ≤ g := fun J => (mvpoly_le_lem_186 _).trans (h_step_13311 J h_step_41578)
  let f := mvpolyDef_190 g h_step_41578 aux_sym_11000 σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    of_mvpoly_lem_180 (fun J => ⟨_, (aux_sym_6026 J h_step_41578).of_mvpoly_lem_264⟩) h_step_36395 hσ h_step_52197
  have aux_sym_6647 : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := aeval_ne_zero_of_mvpoly_lem_24 S hσ aux_sym_5944 hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => h_step_17727 ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom aux_sym_6647 b
  choose N a ha using hC
  refine ⟨fun i b l => mvpolySumDef_43 g h_step_41578 aux_sym_11000 (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' h_step_41578 i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x h_step_6787 hxo h_step_28580
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (aux_sym_257 g h_step_41578 aux_sym_11000 (a b) J) * aeval y (aux_decl_431 (aux_sym_11000 J h_step_41578)) ^ 2 = 1 :=
      fun b y hyb h_step_1650 => aeval_sum_eq_of_mvpoly_lem_7 (ha b).1 hyb h_step_1650
    refine ⟨⟨h_step_6787, hxo, aeval_eq_zero_lem_17 S hσ aux_sym_5944 hx0 h_step_28580⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.aux_sym_42 a' o x D), ← hW o x hxo h_step_28580, Finset.mul_sum]
      simp only [Algebra.smul_def, aeval_sum_of_mvpoly_lem_9]
      calc ∑ J, S.ω.aux_sym_42 a' o x D * (aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) * aeval x (aux_decl_431 (aux_sym_11000 J h_step_41578)) ^ 2)
          = ∑ J, aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) * (aeval x (aux_decl_431 (aux_sym_11000 J h_step_41578)) ^ 2 * S.ω.aux_sym_42 a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' h_step_41578 i)) * mvpolyAevalSumDef_3 (aux_sym_11000 J) h_step_41578 i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [alg_hom_aeval_of_derivation_lem_5 S hΛ hσ aux_sym_5944 hL' he he₀ hxo h_step_28580 D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have aux_sym_5826 : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have h_step_1650 : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [aux_sym_5826, AuxNs1449.aeval_eq_of_mvpoly_lem_114 hd, h_step_28580 i, mul_zero]
      rw [hΛ b]
      simp only [aux_sym_3112, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (mvpolySumDef_43 g h_step_41578 aux_sym_11000 (a b) i l) * D (y l)
      rw [aeval_sum_of_mvpoly_lem_9, aeval_sum_of_mvpoly_lem_9]
      set t := (x b)⁻¹
      let aux_sym_10016 : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (aux_decl_431 (aux_sym_11000 J h_step_41578)) = t ^ aux_sym_10016 J * aeval x (aux_decl_431 (aux_sym_11000 J h_step_41578)) := fun J => by
        rw [aux_sym_5826]
        exact aeval_eq_of_mvpoly_lem_233 (aux_sym_6026 J h_step_41578) t x
      have h_step_31961 : ∀ J, mvpolyAevalSumDef_3 (aux_sym_11000 J) h_step_41578 i y D = t ^ (2 * aux_sym_10016 J) * mvpolyAevalSumDef_3 (aux_sym_11000 J) h_step_41578 i x D := fun J => by
        rw [aux_sym_5826]
        exact eq_of_derivation_mvpoly_lem_15 (aux_sym_6026 J) D h_step_41578 i t x
      have hK := fun J J' => aeval_of_derivation_lem S hσ aux_sym_5944 hL' he he₀ hx0 h_step_28580 D J J' i
      have hWx := hW o x hxo h_step_28580
      have h_step_22255 := hW b y hyb h_step_1650
      calc ∑ J, aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) * mvpolyAevalSumDef_3 (aux_sym_11000 J) h_step_41578 i x D
          = (∑ J, aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) * mvpolyAevalSumDef_3 (aux_sym_11000 J) h_step_41578 i x D) *
              ∑ J', aeval y (aux_sym_257 g h_step_41578 aux_sym_11000 (a b) J') * aeval y (aux_decl_431 (aux_sym_11000 J' h_step_41578)) ^ 2 := by
            rw [h_step_22255, mul_one]
        _ = (∑ J, aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) * aeval x (aux_decl_431 (aux_sym_11000 J h_step_41578)) ^ 2) *
              ∑ J', aeval y (aux_sym_257 g h_step_41578 aux_sym_11000 (a b) J') * mvpolyAevalSumDef_3 (aux_sym_11000 J') h_step_41578 i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', h_step_31961 J']
            linear_combination (aeval x (aux_sym_257 g h_step_41578 aux_sym_11000 (a o) J) * aeval y (aux_sym_257 g h_step_41578 aux_sym_11000 (a b) J') *
              t ^ (2 * aux_sym_10016 J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have h_step_41279 : 0 ≤ ∑ i, aux_decl_970 (σ i) := Finset.sum_nonneg fun i _ => le_of_mvpoly_lem_29 _
    have h_step_17229 : 0 ≤ ∑ j, ∑ l, aux_decl_970 (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => le_of_mvpoly_lem_29 _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, h_step_18713⟩ : ∃ s : ℝ, s = ∑ i, aux_decl_970 (σ i) + ∑ j, ∑ l, aux_decl_970 (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← h_step_18713]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have h_step_54578 : ∀ j l, aux_decl_970 (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : aux_decl_970 (law j l) ≤ ∑ l, aux_decl_970 (law j l) :=
        Finset.single_le_sum (fun l _ => le_of_mvpoly_lem_29 _) (Finset.mem_univ l)
      have h2 : ∑ l, aux_decl_970 (law j l) ≤ ∑ j, ∑ l, aux_decl_970 (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, aux_decl_970 (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => le_of_mvpoly_lem_29 _) (Finset.mem_univ j)
      push_cast
      linarith
    have h_step_47735 : ∀ i, aux_decl_970 (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : aux_decl_970 (σ i) ≤ ∑ i, aux_decl_970 (σ i) :=
        Finset.single_le_sum (fun i _ => le_of_mvpoly_lem_29 _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, aux_sym_9176⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have h_step_21584 : ∀ j l, AuxNs2706 C0 s (law j l) := fun j l => by
      have := card_of_mvpoly_lem_9 (h_step_9504 j l) (h_step_54578 j l) hs0
      simpa [aux_sym_9176, Fintype.card_sum, Fintype.card_fin] using this
    have h_step_23319 : ∀ i, AuxNs2706 C0 s (σ i) := fun i => by
      refine (card_of_mvpoly_lem_9 (h_step_52197 i) (h_step_47735 i) hs0).mono ?_ hs0
      simp only [aux_sym_9176, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h_step_48694 : ∀ J l, AuxNs2706 C0 s (aux_sym_11000 J l) := fun J l => (h_step_21584 _ _).mvpoly_aux_2 _ _
    obtain ⟨C1, aux_sym_9197⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have h_step_30596 : (C0 + 1) ^ 2 ≤ C1 := by rw [aux_sym_9197]; nlinarith
    have h_step_32632 : C0 ≤ C1 := le_trans (by nlinarith) h_step_30596
    have h_step_17771 : ∀ J, AuxNs2706 C1 s (aux_decl_431 (aux_sym_11000 J h_step_41578)) := fun J => ((h_step_48694 J h_step_41578).aux_decl_431 hs).mono h_step_30596 hs0
    have hpS : ∀ J i l, AuxNs2706 C1 s (aux_decl_431 (pderiv (Sum.inl l) (aux_sym_11000 J i))) := fun J i l => by
      have := (((h_step_48694 J i).aux_decl_121 hs (Sum.inl l)).aux_decl_431 hs)
      rw [aux_sym_9197]
      exact this.mono (by nlinarith) hs0
    have h_step_54352 : ∀ J i, AuxNs2706 C1 s (aux_decl_431 (aux_sym_11000 J i)) := fun J i => ((h_step_48694 J i).aux_decl_431 hs).mono h_step_30596 hs0
    obtain ⟨aux_sym_2246, aux_sym_2752⟩ : ∃ aux_sym_2246, aux_sym_2246 = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have h_step_692 : C1 ≤ aux_sym_2246 := by
      rw [aux_sym_2752]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨aux_sym_6164, aux_sym_2909⟩ : ∃ aux_sym_6164, aux_sym_6164 = 2 * (aux_sym_2246 + aux_sym_2246) := ⟨_, rfl⟩
    have h_step_32101 : ∀ J i l, AuxNs2706 aux_sym_6164 s (mvpolyDef_99 (aux_sym_11000 J) h_step_41578 i l) := fun J i l => by
      have := ((hpS J i l).mul hs (h_step_17771 J)).aux_sym_60 hs ((h_step_54352 J i).mul hs (hpS J h_step_41578 l))
      rw [aux_sym_2909, aux_sym_2752]
      exact this
    obtain ⟨aux_sym_8862, aux_sym_8179⟩ : ∃ aux_sym_8862, aux_sym_8862 = aux_sym_2246 + 2 * g := ⟨_, rfl⟩
    have aux_sym_3593 : ∀ κ, AuxNs2706 aux_sym_8862 s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((h_step_17771 J).mul hs (h_step_17771 J)).aux_lem_597 b' (2 * g - 2 * (aux_decl_431 (aux_sym_11000 J h_step_41578)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← aux_sym_2752] at h
        exact h.mono (C' := aux_sym_8862) (by rw [aux_sym_8179]; omega) hs0
      · have h := (h_step_23319 i').aux_lem_597 l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := aux_sym_8862) (by rw [aux_sym_8179]; have := h_step_32632.trans h_step_692; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have h_step_1161 : ∑ κ, aux_decl_970 (f κ) + finrank ℚ S.k ≤ ((K * aux_sym_8862 + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, aux_decl_970 (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (aux_sym_8862 : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (aux_sym_3593 κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * aux_sym_8862 + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((aux_sym_8862 : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨aux_sym_1531, hD0⟩ : ∃ aux_sym_1531, aux_sym_1531 = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = aux_sym_1531 * (K * aux_sym_8862 + 1) := ⟨_, rfl⟩
    obtain ⟨aux_sym_11020, aux_sym_6041⟩ : ∃ aux_sym_11020, aux_sym_11020 = aux_sym_1531 + H + (aux_sym_1531 + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, AuxNs2706 aux_sym_11020 s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : aux_decl_970 (a b κ) ≤ (H : ℝ) * s := by
        calc aux_decl_970 (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, aux_decl_970 (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * aux_sym_8862 + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_step_1161 (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := card_of_mvpoly_lem_9 (hd.trans hD0.symm.le) hh' hs0
      rw [aux_sym_6041]
      simpa [Fintype.card_fin] using this
    obtain ⟨aux_sym_10324, h_step_17493⟩ : ∃ aux_sym_10324, aux_sym_10324 = 2 * (S.r + 1 + 1) ^ 2 * (aux_sym_11020 + 2 * g) := ⟨_, rfl⟩
    have h_step_53232 : ∀ b J, AuxNs2706 aux_sym_10324 s (aux_sym_257 g h_step_41578 aux_sym_11000 (a b) J) := fun b J => by
      have := AuxNs2706.aux_sym_39 hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (aux_decl_431 (aux_sym_11000 J h_step_41578)).totalDegree)) (C := aux_sym_11020 + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).aux_lem_597 b' (2 * g - 2 * (aux_decl_431 (aux_sym_11000 J h_step_41578)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := aux_sym_11020 + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← h_step_17493] at this
      exact this
    obtain ⟨aux_sym_6541, h_step_48365⟩ : ∃ aux_sym_6541, aux_sym_6541 = (aux_sym_10324 + aux_sym_6164 + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨aux_sym_2359, h_step_3777⟩ : ∃ aux_sym_2359, aux_sym_2359 = 2 * (Fintype.card ι₁ + 1) ^ 2 * aux_sym_6541 := ⟨_, rfl⟩
    have aux_sym_10470 : AuxNs2706 aux_sym_2359 s (mvpolySumDef_43 g h_step_41578 aux_sym_11000 (a b) i l) := by
      have := AuxNs2706.aux_sym_39 hs Finset.univ
        (f := fun J => aux_sym_257 g h_step_41578 aux_sym_11000 (a b) J * mvpolyDef_99 (aux_sym_11000 J) h_step_41578 i l) (C := aux_sym_6541) fun J _ => by
          rw [h_step_48365]
          exact (h_step_53232 b J).mul hs (h_step_32101 J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← h_step_3777] at this
      exact this
    have hbound : aux_sym_2359 ≤ G' g := by
      have hG := aux_sym_5952.1
      have aux_sym_1247 : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.aux_sym_582 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.aux_le_lem_4309 g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.aux_sym_266 (aux_sym_1247 le_rfl) (c2 (by norm_num))
      have aux_sym_5656 : S.r + 1 ≤ G^[3] g := hG.aux_sym_266 (aux_sym_1247 (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.aux_sym_266 aux_sym_5656 aux_sym_5656
      have aux_sym_7858 : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.aux_sym_32 (up e1 (by norm_num)) e2
      have aux_sym_755 : C0 ≤ G^[6] g := by
        rw [aux_sym_9176]
        exact hG.aux_sym_266 (up e1 (by norm_num)) aux_sym_7858
      have aux_sym_6595 : C1 ≤ G^[10] g := by
        rw [aux_sym_9197]
        have a1 : C0 + 1 ≤ G^[7] g := hG.aux_sym_266 aux_sym_755 (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.aux_sym_32 a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.aux_sym_266 a2 (c 8 (by norm_num) (by norm_num))
        exact hG.aux_sym_32 a3 (c 9 (by norm_num) (by norm_num))
      have aux_sym_8197 : aux_sym_2246 ≤ G^[13] g := by
        rw [aux_sym_2752]
        have a1 : C1 + C1 ≤ G^[11] g := hG.aux_sym_266 aux_sym_6595 aux_sym_6595
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.aux_sym_266 a1 (c 11 (by norm_num) (by norm_num))
        exact hG.aux_sym_32 a2 (c 12 (by norm_num) (by norm_num))
      have h_step_33036 : aux_sym_6164 ≤ G^[15] g := by
        rw [aux_sym_2909]
        exact hG.aux_sym_351 (c 14 (by norm_num) (by norm_num)) (hG.aux_sym_266 aux_sym_8197 aux_sym_8197)
      have eg : 2 * g ≤ G^[3] g := hG.aux_sym_351 (c2 (by norm_num)) (aux_sym_1247 le_rfl)
      have aux_sym_8291 : aux_sym_8862 ≤ G^[14] g := by
        rw [aux_sym_8179]
        exact hG.aux_sym_266 aux_sym_8197 (up eg (by norm_num))
      have aux_sym_2418 : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.aux_sym_32 (hG.aux_sym_266 (aux_sym_1247 le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have aux_sym_1340 : K ≤ G^[4] g := hKP.trans aux_sym_2418
      have aux_sym_10327 : aux_sym_1531 ≤ G^[5] g := by
        rw [hD0]
        exact hG.aux_le_lem_6 aux_sym_2418
      have h_step_19138 : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * aux_sym_8862 ≤ G^[15] g := hG.aux_sym_351 (up aux_sym_1340 (by norm_num)) aux_sym_8291
        have a2 : K * aux_sym_8862 + 1 ≤ G^[16] g := hG.aux_sym_266 a1 (c 15 (by norm_num) (by norm_num))
        exact hG.aux_sym_351 (up aux_sym_10327 (by norm_num)) a2
      have h_step_46467 : aux_sym_11020 ≤ G^[19] g := by
        rw [aux_sym_6041]
        have a1 : aux_sym_1531 + H ≤ G^[18] g := hG.aux_sym_266 (up aux_sym_10327 (by norm_num)) h_step_19138
        have a2 : aux_sym_1531 + 1 ≤ G^[6] g := hG.aux_sym_266 aux_sym_10327 (c 5 (by norm_num) (by norm_num))
        have a3 : (aux_sym_1531 + 1) ^ (S.r + 1) ≤ G^[7] g := hG.aux_sym_32 a2 (up aux_sym_5656 (by norm_num))
        exact hG.aux_sym_266 a1 (up a3 (by norm_num))
      have h_step_28134 : aux_sym_10324 ≤ G^[21] g := by
        rw [h_step_17493]
        have a1 : aux_sym_11020 + 2 * g ≤ G^[20] g := hG.aux_sym_266 h_step_46467 (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.aux_sym_266 aux_sym_5656 (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.aux_sym_32 a2 (c 4 (by norm_num) (by norm_num))
        have aux_sym_6438 : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.aux_sym_351 (c 5 (by norm_num) (by norm_num)) a3
        exact hG.aux_sym_351 (up aux_sym_6438 (by norm_num)) a1
      have h_step_8709 : aux_sym_6541 ≤ G^[24] g := by
        rw [h_step_48365]
        have a1 : aux_sym_10324 + aux_sym_6164 ≤ G^[22] g := hG.aux_sym_266 h_step_28134 (up h_step_33036 (by norm_num))
        have a2 : aux_sym_10324 + aux_sym_6164 + 1 ≤ G^[23] g := hG.aux_sym_266 a1 (c 22 (by norm_num) (by norm_num))
        exact hG.aux_sym_32 a2 (c 23 (by norm_num) (by norm_num))
      have aux_sym_1206 : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have h_step_6506 : aux_sym_2359 ≤ G^[25] g := by
        rw [h_step_3777]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.aux_sym_266 (aux_sym_1206.trans aux_sym_1340) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.aux_sym_32 a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.aux_sym_351 (c 6 (by norm_num) (by norm_num)) a2
        exact hG.aux_sym_351 (up a3 (by norm_num)) h_step_8709
      exact aux_sym_5952.lift.le h_step_6506 (by norm_num)
    exact ⟨aux_sym_10470.1.trans hbound, aux_sym_10470.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end AuxNs3019.AuxNs3294
