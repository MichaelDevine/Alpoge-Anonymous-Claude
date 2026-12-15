module
public import Proofs.PolynomialRings.PolynomialRingsNs284PolynomialRings1166
public import Proofs.PolynomialRings.PolynomialRingsNs284ConvexMeasureStruct
public import Proofs.PolynomialRings.PolynomialRingsNs854PolynomialRingsMvpoly
public import Proofs.AbelianHeights.LogCotangentMvpolyPolyEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open NumberField MvPolynomial PolynomialRingsNs854

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem polynomial_rings_prop_lem_1226 {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (hab : a ≤ b) :
    Sized2 b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem mvpoly_poly_coeff_eq_lem_124 (θ : k) (j : Fin (n + 1)) : Sized2 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [GeneratedCotangent.specialise]⟩

private theorem mvpoly_poly_supp_le_lem_60 (a : ℕ) : Sized2 a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [GeneratedCotangent.specialise]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_874 {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (h' : Sized2 b θ p') :
    Sized2 (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [GeneratedCotangent.specialise]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_146 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (e : ℕ) :
    Sized2 (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [GeneratedCotangent.specialise]⟩

private theorem mvpoly_poly_coeff_eq_lem_168 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) : Sized2 a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [GeneratedCotangent.specialise]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_552 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (h' : Sized2 a θ p') :
    Sized2 (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [GeneratedCotangent.specialise]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_156 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : Sized2 a θ p) (h' : Sized2 a θ p') :
    Sized2 (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_552 h (mvpoly_poly_coeff_eq_lem_168 h')

private theorem card_sum_mem_of_mvpoly_poly_lem_2 {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized2 a θ (f i)) : Sized2 (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [GeneratedCotangent.specialise] at hqs ⊢
  simp [hqs]

private theorem card_prod_mem_of_mvpoly_poly_lem_8 {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, Sized2 a θ (f i)) : Sized2 (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [GeneratedCotangent.specialise] at hqs ⊢
  simp [hqs]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_128 {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    GeneratedCotangent.specialise θ (rename (Option.map f) q) = rename f (GeneratedCotangent.specialise θ q) := by
  simp only [GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1026 {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : Sized2 a θ p) : Sized2 a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, polynomial_rings_eq_of_mvpoly_poly_lem_128 f q⟩

end Sized

private theorem polynomial_rings_le_of_mvpoly_poly_lem_96 {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem card_supp_le_of_mvpoly_poly_lem_30 {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => polynomial_rings_le_of_mvpoly_poly_lem_96 hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem card_le_of_mvpoly_poly_lem_10 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (IsPolyCoeffNatDegLePred6 : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (ConvexMeasureStruct σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((card_supp_le_of_mvpoly_poly_lem_30 _ (IsPolyCoeffNatDegLePred6 i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem polynomial_rings_exists_lem_776 {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ abelianHeightsDef_646 g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have complex_analytic_lt_lem_12 : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : abelianHeightsDef_646 g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold abelianHeightsDef_646; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ complex_analytic_lt_lem_12

theorem polynomial_rings_le_lem_1370 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (IsPolyCoeffNatDegLePred6 : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (ConvexMeasureStruct σ) ≤ abelianHeightsDef_646 g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := polynomial_rings_exists_lem_776 (by omega) (card_le_of_mvpoly_poly_lem_10 hcard hr IsPolyCoeffNatDegLePred6)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_86 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : PolynomialRingsNs1216 ρ} (h : PolynomialRingsNs1504 g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (IsPolyCoeffNatDegLePred6 : ∀ i, (σ i).totalDegree ≤ g) :
    PolynomialRingsNs1504 (abelianHeightsDef_646 g) θ (Sum.elim (eqns ρ) (mvpolyPolyAbsDef k σ)) (core_arithmetic_prop_of_inj_lem (polynomialRingsDef_1166 (ConvexMeasureStruct σ) ω) (mvpolyPolyAbsDef k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, h_step_hyp_18892, h_step_hyp_5246, hPQ, h_step_hyp_9322, hQ⟩ := polynomial_rings_exists_lem_776 (by omega) (card_le_of_mvpoly_poly_lem_10 hcard hr IsPolyCoeffNatDegLePred6)
  have h_step_hyp_2524 : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ h_step_hyp_9322
  have h_le_hyp_14684 : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_step_hyp_9322 h_step_hyp_9322)
  have h_le_hyp_11632 : 34 ≤ abelianHeightsDef_646 g := by linarith only [hQ, h_le_hyp_14684, h_step_hyp_2524, h_step_hyp_9322]
  have constantH : g ≤ abelianHeightsDef_646 g := by linarith only [hQ, h_le_hyp_14684, h_step_hyp_2524, h_step_hyp_18892]
  have hN : (r + 1) * (Fintype.card (ConvexMeasureStruct σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 Unit Unit g _ μ μ).1 constantH h_step_hyp_38966, h_step_hyp_47262⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (ConvexMeasureStruct σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (ConvexMeasureStruct σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, h_le_hyp_14684, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, h_le_hyp_14684, hQ]
  · show ω.M + 1 ≤ abelianHeightsDef_646 g
    omega
  · show ω.g + Fintype.card (ConvexMeasureStruct σ × Fin 2) ≤ abelianHeightsDef_646 g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, h_step_hyp_18892, h_step_hyp_5246, h_step_hyp_2524, h_le_hyp_14684, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_156 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (mvpoly_poly_coeff_eq_lem_124 θ _) (mvpoly_poly_coeff_eq_lem_124 θ _)) (polynomial_rings_prop_of_mvpoly_poly_lem_874 (mvpoly_poly_coeff_eq_lem_124 θ _) (mvpoly_poly_coeff_eq_lem_124 θ _)))
        (by omega)
    · exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_1026 _ (hρ i)) constantH
    · refine polynomial_rings_prop_lem_1226 (?_ : Sized2 3 θ (mvpolyPolyAbsDef_2 (k := k) l s t)) (by omega)
      fin_cases t
      · show Sized2 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact polynomial_rings_prop_of_mvpoly_poly_lem_156 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (mvpoly_poly_coeff_eq_lem_124 θ _) (mvpoly_poly_coeff_eq_lem_124 θ _)) (polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_146 (mvpoly_poly_coeff_eq_lem_124 θ _) 2) (by norm_num))
      · show Sized2 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact polynomial_rings_prop_of_mvpoly_poly_lem_156 (polynomial_rings_prop_of_mvpoly_poly_lem_552 (mvpoly_poly_coeff_eq_lem_124 θ _) (mvpoly_poly_coeff_eq_lem_124 θ _)) (polynomial_rings_prop_lem_1226 (mvpoly_poly_coeff_eq_lem_124 θ _) (by norm_num))
      · show Sized2 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact polynomial_rings_prop_of_mvpoly_poly_lem_156 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (mvpoly_poly_coeff_eq_lem_124 θ _) (mvpoly_poly_coeff_eq_lem_124 θ _)) (polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_146 (mvpoly_poly_coeff_eq_lem_124 θ _) 2) (by norm_num))
    · show Sized2 _ θ (mvpolyPolyAbsDef k σ p)
      rw [mvpolyPolyAbsDef, ← Finset.sum_coe_sort]
      refine polynomial_rings_prop_lem_1226 (card_sum_mem_of_mvpoly_poly_lem_2 fun α => polynomial_rings_prop_of_mvpoly_poly_lem_874 (mvpoly_poly_coeff_eq_lem_124 θ _)
        (card_prod_mem_of_mvpoly_poly_lem_8 fun m => polynomial_rings_prop_lem_1226 (b := g) (polynomial_rings_prop_of_mvpoly_poly_lem_146 (mvpoly_poly_coeff_eq_lem_124 θ _) _) ?_)) ?_
      · rw [mul_one]
        exact polynomial_rings_le_of_mvpoly_poly_lem_96 (IsPolyCoeffNatDegLePred6 p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := card_supp_le_of_mvpoly_poly_lem_30 (σ p.2) (IsPolyCoeffNatDegLePred6 p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have h_step_hyp_53530 : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) h_step_hyp_18892
        linarith only [hs, hs', h_step_hyp_53530, h_step_hyp_2524, h_le_hyp_14684, hQ, h_step_hyp_9322]
  · intro a j j'
    show Sized2 _ θ (coeff (S := ConvexMeasureStruct σ) ω a j j')
    unfold coeff
    split
    · unfold mvpolyPolyMvpolyDef_312
      split_ifs
      · exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (mvpoly_poly_coeff_eq_lem_124 θ _) (polynomial_rings_prop_of_mvpoly_poly_lem_1026 _ (hc _ _ _))) (by omega)
      · exact mvpoly_poly_supp_le_lem_60 _
    · unfold mvpolyPolyDef_174
      split_ifs
      · exact polynomial_rings_prop_lem_1226 (mvpoly_poly_coeff_eq_lem_168 (polynomial_rings_prop_of_mvpoly_poly_lem_146 (mvpoly_poly_coeff_eq_lem_124 θ _) _)) (by omega)
      · exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (polynomial_rings_prop_of_mvpoly_poly_lem_146 (mvpoly_poly_coeff_eq_lem_124 θ _) _) (mvpoly_poly_coeff_eq_lem_124 θ _)) (by omega)
      · exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_146 (mvpoly_poly_coeff_eq_lem_124 θ _) _) (by omega)
      · exact mvpoly_poly_supp_le_lem_60 _

end Corollaries.LogCotangent.PolynomialRingsNs284
