import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace AuxNs2999

abbrev aux_sym_5683 := Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 7)

abbrev auxDef_35 (n : ℕ) := aux_sym_5683 ⊕ (aux_sym_5683 × Fin n) ⊕ Fin 3

abbrev AuxNs4661 := aux_sym_5683 ⊕ Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 3)

def auxDef_13001 {n : ℕ} : auxDef_35 n → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun t => t = 2))

def mvpolyPolyAevalDef_25 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![Polynomial.X, 0] P

def mvpolyPolyAevalDef_9 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : auxDef_35 n → MvPolynomial (Fin 2) k) (e : AuxNs4661) : MvPolynomial (Fin 2) k :=
  let F : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
  let φ := F ^ (2 * n ^ 2)
  let π := P (.inl (.inl 0))
  let g := P (.inl (.inl 1))
  let h := P (.inl (.inl 2))
  let E := fun i a j => P (.inl (.inr (i, a, j)))
  let A := P (.inr (.inr 0))
  let U := P (.inr (.inr 1))
  let R := P (.inr (.inr 2))
  Sum.elim (fun w => P (.inl w) ^ n +
      ∑ j : Fin n, P (.inr (.inl (w, j))) * P (.inl w) ^ (j : ℕ) * φ ^ (n - (j : ℕ)))
    (Sum.elim (fun t => ![U * A - R, π ^ n - F * g * φ ^ (n - 1), ∑ i, ∑ a, E i a 0 - φ - F * h] t)
      (fun x => ![if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * aux_sym_378 c 1 (X 0) (X 1) x.1 * φ - π * E x.1 x.2.1 1 - F * E x.1 x.2.1 2 * φ,
        if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * π ^ (x.2.1 : ℕ) -
            (aux_sym_378 c 1 (X 0) (X 1) x.1 * E x.1 x.2.1 3 + F ^ 7 * E x.1 x.2.1 4) * φ ^ (x.2.1 : ℕ),
        (E x.1 x.2.1 0 * A - F ^ aux_decl_113 n * E x.1 x.2.1 6) * φ ^ (aux_decl_113 n / aux_sym_199 x.2.1) -
          π ^ (aux_decl_113 n / aux_sym_199 x.2.1) * E x.1 x.2.1 5] x.2.2)) e

abbrev AuxStruct302 (n r : ℕ) := (Fin r × (auxDef_35 n ⊕ AuxNs4661)) ⊕ Fin r

abbrev auxDef_3365 {n r : ℕ} (j : Fin r) : AuxStruct302 n r := .inl (j, .inl (.inr (.inr 2)))

def mvpolyPolyDef_22 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [Field k]
    (D : MvPolynomial (Fin 2) k) (Q : k → Prop) (P : auxDef_35 n → MvPolynomial (Fin 2) k) : Prop :=
  (∀ s, AuxNs149 n k Q (P s)) ∧ (∀ s, auxDef_13001 s → ∀ m ∈ (P s).support, m 1 = 0) ∧
    (mvpolyPolyAevalDef_25 (P (.inr (.inr 2)))).Monic ∧
    (P (.inr (.inr 0))).totalDegree + 2 * aux_decl_113 n < aux_decl_113 n * f.natDegree ∧
    ∀ e, D ∣ mvpolyPolyAevalDef_9 n c f k P e

abbrev aux_sym_384 {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0) := Σ t : τ, (aux_sym_3623 t).support

def mvpolySumDef_39 {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    MvPolynomial (Fin 2) (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ) :=
  ∑ m : (aux_sym_3623 t).support, monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩)

def aux_decl_227 {τ : Type} (aux_sym_3623 : τ → MvPolynomial (Fin 2) ℂ) : aux_sym_384 aux_sym_3623 → ℂ :=
  fun v => (aux_sym_3623 v.1).coeff v.2

def mvpolyPolyComplexDef_45 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (aux_sym_3623 : AuxStruct302 n r → MvPolynomial (Fin 2) ℂ) : Set (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ) :=
  {p | ∃ (j : Fin r) (e : AuxNs4661) (m : Fin 2 →₀ ℕ), p =
      (mvpolyPolyAevalDef_9 n c f _ (fun s => mvpolySumDef_39 aux_sym_3623 (.inl (j, .inl s))) e -
        mvpolySumDef_39 aux_sym_3623 (.inr j) * mvpolySumDef_39 aux_sym_3623 (.inl (j, .inr e))).coeff m} ∪
  {p | ∃ (j : Fin r) (m : (aux_sym_3623 (auxDef_3365 j)).support),
      (m : Fin 2 →₀ ℕ) = Finsupp.single 0 (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).natDegree ∧ p = X ⟨auxDef_3365 j, m⟩ - 1} ∪
  {p | ∃ m : Fin 2 →₀ ℕ, p =
      (∏ j, mvpolySumDef_39 aux_sym_3623 (.inr j) - map (Int.castRingHom (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) Ψ).coeff m}

def aux_sym_2804 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  ∑ m ∈ Q.support, ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs

def aux_sym_6081 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  Q.support.sup fun m => (Q.coeff m).totalDegree

def auxDef_2486 (n : ℕ) : ℕ := 3 * aux_decl_113 n * aux_sym_4206 n

def aux_sym_5393 (n M : ℕ) : ℕ := 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1)

theorem le_of_mvpoly_lem_87 {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} {c : Fin 4 → Fin 3 → ℤ} {k : Type}
    [Field k] {s : Fin 4 → k} {b x y : k} (h : aux_sym_5167.aux_sym_6426.Field.Frame n Ψ c s b x y) : 1 ≤ n := by
  by_contra hn
  have h0 : Ψ.totalDegree = 0 := by have := h.size.1.1; omega
  have hirr := h.aux_sym_4779
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, map_C] at hirr
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with hq | hq
  · rw [hq, C_0] at hirr; exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem aux_le_lem_8643 {k : Type} [CommSemiring k] (P : MvPolynomial (Fin 2) k) :
    P.support.card ≤ (P.totalDegree + 1) ^ 2 := by
  have hsub : P.support ⊆
      ((Finset.range (P.totalDegree + 1)) ×ˢ (Finset.range (P.totalDegree + 1))).image
      (fun x => Finsupp.single 0 x.1 + Finsupp.single 1 x.2) := by
    intro m hm
    have hd := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(m 0, m 1), ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i <;> simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]; ring

theorem aux_sym_56 {k : Type} [Field k] (Ψ P : MvPolynomial (Fin 2) k) (h : Ψ ∣ P) :
    ∃ C, P = Ψ * C ∧ C.totalDegree ≤ P.totalDegree := by
  obtain ⟨C, rfl⟩ := h
  by_cases hΨ : Ψ = 0
  · exact ⟨0, by simp [hΨ], by simp⟩
  by_cases hC : C = 0
  · exact ⟨0, by simp [hC], by simp⟩
  exact ⟨C, rfl, by rw [totalDegree_mul_of_isDomain hΨ hC]; omega⟩

theorem aux_lem_14344 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {k : Type} [Field k] {D : MvPolynomial (Fin 2) k} {Q Q' : k → Prop}
    {P : auxDef_35 n → MvPolynomial (Fin 2) k}
    (h : mvpolyPolyDef_22 n c f k D Q P) (hQ : ∀ q, Q q → Q' q) : mvpolyPolyDef_22 n c f k D Q' P :=
  ⟨fun s => ⟨(h.1 s).1, fun m => hQ _ ((h.1 s).2 m)⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem eq_of_mvpoly_poly_lem_40 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k k' : Type) [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : auxDef_35 n → MvPolynomial (Fin 2) k) (e : AuxNs4661) :
    map φ (mvpolyPolyAevalDef_9 n c f k P e) = mvpolyPolyAevalDef_9 n c f k' (fun s => map φ (P s)) e := by
  have hF : map φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k') f := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    simp [zsmul_eq_mul]
  rcases e with w | t | ⟨i, a, t⟩
  · simp [mvpolyPolyAevalDef_9, hF, map_sum]
  · fin_cases t <;> simp [mvpolyPolyAevalDef_9, hF, map_sum]
  · fin_cases t <;> simp [mvpolyPolyAevalDef_9, hF, aux_sym_378] <;> split_ifs <;> simp [hF]


theorem mvpoly_poly_eq_zero_lem_6 {k : Type} [CommRing k] (p : Polynomial k) :
    ∀ m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p).support, m 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | monomial i a =>
    intro m hm
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
      mul_one] at hm
    have := support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    simp [this]

theorem mvpoly_poly_eq_lem_57 {k : Type} [CommRing k] (p : Polynomial k) :
    mvpolyPolyAevalDef_25 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p) = p := by
  unfold mvpolyPolyAevalDef_25
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp

theorem exists_of_mvpoly_poly_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (h : aux_sym_5167.aux_sym_6426.Field.AuxNs306 n c f D Q) : ∃ P, mvpolyPolyDef_22 n c f k D Q P := by
  obtain ⟨π, g, h, A, U, r, E, hW, hE, hA, hU, aux_sym_8921, hr, h_step_27972, h1, h2, h3, h4⟩ := h
  let W : aux_sym_5683 → MvPolynomial (Fin 2) k := Sum.elim ![π, g, h] (fun x => E x.1 x.2.1 x.2.2)
  have h_step_698 : ∀ w, aux_sym_5167.aux_sym_6426.Field.auxDef_1902 n f D Q (W w) := by
    rintro (t | ⟨i, a, j⟩)
    · fin_cases t
      · exact hW π (by simp)
      · exact hW g (by simp)
      · exact hW h (by simp)
    · exact hE i a j
  have hWW' : ∀ w, ∃ r : Fin n → Polynomial k,
      (∀ j, AuxNs149 n k Q (Polynomial.aeval (X 0) (r j))) ∧ D ∣
        W w ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * W w ^ (j : ℕ) *
          (up f k ^ (2 * n ^ 2)) ^ (n - j) := fun w => (h_step_698 w).2
  choose rr h_step_45207 h_step_25529 using hWW'
  let P : auxDef_35 n → MvPolynomial (Fin 2) k := Sum.elim W
    (Sum.elim (fun x => Polynomial.aeval (X 0) (rr x.1 x.2)) ![A, U, Polynomial.aeval (X 0) r])
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | x | t)
    · exact (h_step_698 w).1
    · exact h_step_45207 x.1 x.2
    · fin_cases t
      · exact hA
      · exact hU
      · exact h_step_27972
  · rintro (w | x | t) hs m hm
    · exact hs.elim
    · exact mvpoly_poly_eq_zero_lem_6 _ m hm
    · have ht : t = 2 := hs
      subst ht
      exact mvpoly_poly_eq_zero_lem_6 r m hm
  · show (mvpolyPolyAevalDef_25 (Polynomial.aeval (X 0) r)).Monic
    rw [mvpoly_poly_eq_lem_57]
    exact hr
  · exact aux_sym_8921
  · rintro (w | t | ⟨i, a, t⟩)
    · exact h_step_25529 w
    · fin_cases t
      · exact h1
      · exact h2
      · exact h3
    · fin_cases t
      · by_cases ha : a = 0
        · simp [mvpolyPolyAevalDef_9, ha]
        · simpa [mvpolyPolyAevalDef_9, ha, P, W, up] using ((h4 i a).1 ha).1
      · by_cases ha : a = 0
        · simp [mvpolyPolyAevalDef_9, ha]
        · simpa [mvpolyPolyAevalDef_9, ha, P, W, up] using ((h4 i a).1 ha).2
      · exact (h4 i a).2

theorem poly_aeval_eq_of_mvpoly_lem_22 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) : Polynomial.aeval (X 0) (mvpolyPolyAevalDef_25 P) = P := by
  have hc : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).comp
      (aeval ![Polynomial.X, 0] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) =
      aeval ![X 0, 0] := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1 : Polynomial.aeval (X 0) (mvpolyPolyAevalDef_25 P) = aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P := by
    rw [mvpolyPolyAevalDef_25, ← hc]; rfl
  rw [h1]
  calc aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P
        = aeval ![X 0, 0] (∑ m ∈ P.support, monomial m (P.coeff m)) := by
        rw [← P.as_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two, hP m hm]
        simp [algebraMap_eq]
    _ = P := P.as_sum.symm

theorem of_mvpoly_poly_lem_47 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (P : auxDef_35 n → MvPolynomial (Fin 2) k)
    (h : mvpolyPolyDef_22 n c f k D Q P) : aux_sym_5167.aux_sym_6426.Field.AuxNs306 n c f D Q := by
  obtain ⟨h_step_1921, h_step_32912, h_step_46071, h_step_28045, aux_sym_5944⟩ := h
  have h_step_9641 : ∀ w j, Polynomial.aeval (X 0) (mvpolyPolyAevalDef_25 (P (.inr (.inl (w, j))))) =
      P (.inr (.inl (w, j))) := fun w j => poly_aeval_eq_of_mvpoly_lem_22 _ (h_step_32912 _ (by simp [auxDef_13001]))
  have h_step_11028 : Polynomial.aeval (X 0) (mvpolyPolyAevalDef_25 (P (.inr (.inr 2)))) = P (.inr (.inr 2)) :=
    poly_aeval_eq_of_mvpoly_lem_22 _ (h_step_32912 _ (by simp [auxDef_13001]))
  have hW : ∀ w : aux_sym_5683, aux_sym_5167.aux_sym_6426.Field.auxDef_1902 n f D Q (P (.inl w)) := by
    intro w
    refine ⟨h_step_1921 _, fun j => mvpolyPolyAevalDef_25 (P (.inr (.inl (w, j)))), fun j => ?_, ?_⟩
    · rw [h_step_9641]; exact h_step_1921 _
    · have := aux_sym_5944 (.inl w)
      simp only [mvpolyPolyAevalDef_9, Sum.elim_inl] at this
      simp only [h_step_9641, up]
      exact this
  refine ⟨P (.inl (.inl 0)), P (.inl (.inl 1)), P (.inl (.inl 2)), P (.inr (.inr 0)),
    P (.inr (.inr 1)), mvpolyPolyAevalDef_25 (P (.inr (.inr 2))), fun i a j => P (.inl (.inr (i, a, j))), ?_⟩
  dsimp only
  refine ⟨?_, fun i a j => hW _, h_step_1921 _, h_step_1921 _, h_step_28045, h_step_46071, ?_, ?_, ?_, ?_, ?_⟩
  · intro aux_sym_8204 hPp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPp
    rcases hPp with rfl | rfl | rfl <;> exact hW _
  · rw [h_step_11028]; exact h_step_1921 _
  · have := aux_sym_5944 (.inr (.inl 0)); simpa [mvpolyPolyAevalDef_9, h_step_11028, up] using this
  · have := aux_sym_5944 (.inr (.inl 1)); simpa [mvpolyPolyAevalDef_9, up] using this
  · have := aux_sym_5944 (.inr (.inl 2)); simpa [mvpolyPolyAevalDef_9, up] using this
  · intro i a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · have := aux_sym_5944 (.inr (.inr (i, a, 0))); simpa [mvpolyPolyAevalDef_9, ha, up] using this
    · have := aux_sym_5944 (.inr (.inr (i, a, 1))); simpa [mvpolyPolyAevalDef_9, ha, up] using this
    · have := aux_sym_5944 (.inr (.inr (i, a, 2))); simpa [mvpolyPolyAevalDef_9, up] using this

theorem mvpoly_le_lem_240 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem mvpoly_le_lem_209 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem mvpoly_le_lem_334 {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem mvpoly_le_lem_332 {k : Type} [CommRing k] {p : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (m : ℕ) : (p ^ m).totalDegree ≤ m * a :=
  (totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)

theorem mvpoly_le_lem_216 {k : Type} [CommRing k] (s : Fin 2) :
    (X s : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  show (monomial (Finsupp.single s 1) (1 : k)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem mvpoly_eq_zero_lem_62 {k : Type} [CommRing k] (z : ℤ) :
    ((z : MvPolynomial (Fin 2) k)).totalDegree = 0 := by
  rw [← map_intCast (C : k →+* MvPolynomial (Fin 2) k) z, totalDegree_C]

theorem mvpoly_poly_le_lem_58 {k : Type} [CommRing k] (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [zsmul_eq_mul]
  refine (mvpoly_le_lem_334 (mvpoly_eq_zero_lem_62 (k := k) (f.coeff i)).le
    (mvpoly_le_lem_332 (mvpoly_le_lem_216 (k := k) 0) i)).trans ?_
  have := Finset.mem_range.mp hi
  omega

theorem mvpoly_le_lem_202 {k : Type} [CommRing k] (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  unfold aux_sym_378
  refine mvpoly_le_lem_240 (mvpoly_le_lem_240 ?_ ?_) ?_
  · rw [mul_one, mvpoly_eq_zero_lem_62]; omega
  · exact (mvpoly_le_lem_334 (mvpoly_eq_zero_lem_62 (k := k) _).le (mvpoly_le_lem_216 0)).trans (by omega)
  · exact (mvpoly_le_lem_334 (mvpoly_eq_zero_lem_62 (k := k) _).le (mvpoly_le_lem_216 1)).trans (by omega)

theorem mvpoly_le_of_poly_lem_5 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : auxDef_35 n → MvPolynomial (Fin 2) k) (hP : ∀ s, (P s).totalDegree ≤ aux_sym_4206 n)
    (hf : f.natDegree ≤ 6 * n ^ 2) (hn : 1 ≤ n) (e : AuxNs4661) :
    (mvpolyPolyAevalDef_9 n c f k P e).totalDegree ≤ auxDef_2486 n := by
  have h4 : 12 * n ^ 4 ≤ aux_sym_4206 n := by
    have h_step_11858 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
    have h_step_55089 : (9 : ℕ) ^ 2 ≤ 9 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    unfold aux_sym_4206
    rw [mul_pow]
    nlinarith
  have hN : n + 14 ≤ aux_decl_113 n := by unfold aux_decl_113; nlinarith
  have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  unfold auxDef_2486
  set d := aux_sym_4206 n
  have aux_sym_1538 : 1 ≤ d := by nlinarith [Nat.one_le_pow 4 n hn]
  have hF : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ d :=
    (mvpoly_poly_le_lem_58 f).trans (by nlinarith)
  have hφ : ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) ^ (2 * n ^ 2)).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by
      have := mvpoly_poly_le_lem_58 (k := k) f
      calc 2 * n ^ 2 * _ ≤ 2 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ (this.trans hf)
        _ = 12 * n ^ 4 := by ring
        _ ≤ d := h4)
  have hl : ∀ i, (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ d :=
    fun i => (mvpoly_le_lem_202 c i).trans aux_sym_1538
  have h_step_3918 : aux_decl_113 n * d ≤ 3 * aux_decl_113 n * d := by nlinarith
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [mvpolyPolyAevalDef_9, Sum.elim_inl]
    refine mvpoly_le_lem_240 ((mvpoly_le_lem_332 (hP _) n).trans (by nlinarith)) ?_
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (mvpoly_le_lem_334 (mvpoly_le_lem_334 (hP _) (mvpoly_le_lem_332 (hP _) _))
      (mvpoly_le_lem_332 hφ _)).trans ?_
    have hj : (j : ℕ) + (n - (j : ℕ)) = n := by have := j.2; omega
    calc d + (j : ℕ) * d + (n - (j : ℕ)) * d = d + ((j : ℕ) + (n - (j : ℕ))) * d := by ring
      _ = d + n * d := by rw [hj]
      _ ≤ 3 * aux_decl_113 n * d := by nlinarith
  · fin_cases t <;> simp only [mvpolyPolyAevalDef_9, Sum.elim_inr, Sum.elim_inl] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (mvpoly_le_lem_209 (mvpoly_le_lem_334 (hP _) (hP _)) ((hP _).trans (by omega))).trans
        (by nlinarith)
    · have h1 := mvpoly_le_lem_334 (mvpoly_le_lem_334 hF (hP (.inl (.inl 1))))
        (mvpoly_le_lem_332 hφ (n - 1))
      have h2 : (n - 1) * d + d = n * d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      refine (mvpoly_le_lem_209 ((mvpoly_le_lem_332 (hP _) n).trans (Nat.le_add_right _ d))
        (h1.trans (by omega))).trans (by nlinarith)
    · refine mvpoly_le_lem_209 (mvpoly_le_lem_209 ?_ (hφ.trans (by nlinarith)))
        ((mvpoly_le_lem_334 hF (hP _)).trans (by nlinarith))
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (hP _).trans (by nlinarith)))
  · have hm : aux_decl_113 n / aux_sym_199 a ≤ aux_decl_113 n := Nat.div_le_self _ _
    have hm' : aux_decl_113 n / aux_sym_199 a * d ≤ aux_decl_113 n * d := Nat.mul_le_mul_right _ hm
    have ha : (a : ℕ) ≤ 6 := by have := a.2; omega
    have ha' : (a : ℕ) * d ≤ 6 * d := Nat.mul_le_mul_right _ ha
    fin_cases t <;> simp only [mvpolyPolyAevalDef_9, Sum.elim_inr] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      try split_ifs
    · rw [totalDegree_zero]; omega
    · refine mvpoly_le_lem_209 (mvpoly_le_lem_209 ?_ ?_) ?_
      · exact (mvpoly_le_lem_334 (mvpoly_le_lem_334 (hP _) (hl _)) hφ).trans (by nlinarith)
      · exact (mvpoly_le_lem_334 (hP _) (hP _)).trans (by nlinarith)
      · exact (mvpoly_le_lem_334 (mvpoly_le_lem_334 hF (hP _)) hφ).trans (by nlinarith)
    · rw [totalDegree_zero]; omega
    · refine mvpoly_le_lem_209 ?_ ?_
      · exact (mvpoly_le_lem_334 (hP _) (mvpoly_le_lem_332 (hP _) _)).trans (by nlinarith)
      · refine (mvpoly_le_lem_334 (mvpoly_le_lem_240 (a := 8 * d) ?_ ?_) (mvpoly_le_lem_332 hφ _)).trans
          (by nlinarith)
        · exact (mvpoly_le_lem_334 (hl _) (hP _)).trans (by omega)
        · exact (mvpoly_le_lem_334 (mvpoly_le_lem_332 hF 7) (hP _)).trans (by omega)
    · refine mvpoly_le_lem_209 ?_ ?_
      · refine (mvpoly_le_lem_334 (mvpoly_le_lem_209 (a := aux_decl_113 n * d + d) ?_ ?_)
          (mvpoly_le_lem_332 hφ _)).trans (by nlinarith)
        · exact (mvpoly_le_lem_334 (hP _) (hP _)).trans (by nlinarith)
        · exact mvpoly_le_lem_334 (mvpoly_le_lem_332 hF _) (hP _)
      · exact (mvpoly_le_lem_334 (mvpoly_le_lem_332 (hP _) _) (hP _)).trans (by nlinarith)

theorem coeff_sum_eq_of_mvpoly_lem_68 {τ R : Type} [CommRing R] (N : R → ℕ) (aux_sym_6804 : N 0 = 0)
    (p : MvPolynomial τ R) (s : Finset (τ →₀ ℕ)) (hs : p.support ⊆ s) :
    ∑ m ∈ p.support, N (p.coeff m) = ∑ m ∈ s, N (p.coeff m) := by
  apply Finset.sum_subset hs
  intro m _ hm
  rw [notMem_support_iff.mp hm, aux_sym_6804]

theorem coeff_sum_le_of_mvpoly_lem_13 {τ R : Type} [CommRing R] (N : R → ℕ) (aux_sym_6804 : N 0 = 0)
    (aux_sym_1264 : ∀ a b, N (a + b) ≤ N a + N b) (p q : MvPolynomial τ R) :
    ∑ m ∈ (p + q).support, N ((p + q).coeff m) ≤
      ∑ m ∈ p.support, N (p.coeff m) + ∑ m ∈ q.support, N (q.coeff m) := by
  rw [coeff_sum_eq_of_mvpoly_lem_68 N aux_sym_6804 (p + q) _ support_add,
    coeff_sum_eq_of_mvpoly_lem_68 N aux_sym_6804 p (p.support ∪ q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_68 N aux_sym_6804 q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact aux_sym_1264 _ _

theorem coeff_sum_eq_of_mvpoly_lem_15 {τ R : Type} [CommRing R] (N : R → ℕ) (hneg : ∀ a, N (-a) = N a)
    (p : MvPolynomial τ R) :
    ∑ m ∈ (-p).support, N ((-p).coeff m) = ∑ m ∈ p.support, N (p.coeff m) := by
  rw [support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, hneg]

theorem coeff_sum_le_of_mvpoly_lem_20 {τ R : Type} [CommRing R] (N : R → ℕ) (aux_sym_6804 : N 0 = 0)
    (hmul : ∀ a b, N (a * b) ≤ N a * N b) (i : τ →₀ ℕ) (c : R) (q : MvPolynomial τ R) :
    ∑ m ∈ (monomial i c * q).support, N ((monomial i c * q).coeff m) ≤
      N c * ∑ m ∈ q.support, N (q.coeff m) := by
  have hs : (monomial i c * q).support ⊆ q.support.image (fun j => i + j) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with h
    · rw [Finset.mem_image]
      refine ⟨m - i, ?_, add_tsub_cancel_of_le h⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hm
      exact hm rfl
    · exact absurd rfl hm
  rw [coeff_sum_eq_of_mvpoly_lem_68 N aux_sym_6804 _ _ hs,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_monomial_mul]; exact hmul _ _

theorem coeff_sum_le_of_mvpoly_lem_21 {τ R : Type} [CommRing R] (N : R → ℕ) (aux_sym_6804 : N 0 = 0)
    (aux_sym_1264 : ∀ a b, N (a + b) ≤ N a + N b) (hmul : ∀ a b, N (a * b) ≤ N a * N b)
    (p q : MvPolynomial τ R) :
    ∑ m ∈ (p * q).support, N ((p * q).coeff m) ≤
      (∑ m ∈ p.support, N (p.coeff m)) * ∑ m ∈ q.support, N (q.coeff m) := by
  have hsum := Finset.le_sum_of_subadditive (fun r : MvPolynomial τ R =>
      ∑ m ∈ r.support, N (r.coeff m)) (by simp) (coeff_sum_le_of_mvpoly_lem_13 N aux_sym_6804 aux_sym_1264) p.support
    (fun i => monomial i (p.coeff i) * q)
  have hp : p * q = ∑ i ∈ p.support, monomial i (p.coeff i) * q := by
    conv_lhs => rw [as_sum p]
    rw [Finset.sum_mul]
  rw [hp]
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => coeff_sum_le_of_mvpoly_lem_20 N aux_sym_6804 hmul i _ q

theorem mvpoly_coeff_le_lem_42 {σ : Type} (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) : (P.coeff m).totalDegree ≤ aux_sym_6081 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).totalDegree) hm
  · rw [notMem_support_iff.mp hm, totalDegree_zero]
    exact Nat.zero_le _

theorem le_of_mvpoly_lem_63 {σ : Type} (P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) :
    aux_sym_2804 (P + Q) ≤ aux_sym_2804 P + aux_sym_2804 Q ∧ aux_sym_2804 (P * Q) ≤ aux_sym_2804 P * aux_sym_2804 Q ∧ aux_sym_2804 (-P) = aux_sym_2804 P ∧
      aux_sym_6081 (P + Q) ≤ max (aux_sym_6081 P) (aux_sym_6081 Q) ∧ aux_sym_6081 (P * Q) ≤ aux_sym_6081 P + aux_sym_6081 Q ∧
        aux_sym_6081 (-P) = aux_sym_6081 P := by
  have ha : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r + s).support, ((r + s).coeff a).natAbs ≤
      ∑ a ∈ r.support, (r.coeff a).natAbs + ∑ a ∈ s.support, (s.coeff a).natAbs :=
    coeff_sum_le_of_mvpoly_lem_13 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
  have hm : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r * s).support, ((r * s).coeff a).natAbs ≤
      (∑ a ∈ r.support, (r.coeff a).natAbs) * ∑ a ∈ s.support, (s.coeff a).natAbs :=
    coeff_sum_le_of_mvpoly_lem_21 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
      (fun a b => (Int.natAbs_mul a b).le)
  have h0 : ∑ a ∈ (0 : MvPolynomial σ ℤ).support,
      ((0 : MvPolynomial σ ℤ).coeff a).natAbs = 0 := by
    simp
  refine ⟨coeff_sum_le_of_mvpoly_lem_13 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      h0 ha P Q,
    coeff_sum_le_of_mvpoly_lem_21 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs) h0 ha hm P Q,
    coeff_sum_eq_of_mvpoly_lem_15 (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      (fun r => coeff_sum_eq_of_mvpoly_lem_15 Int.natAbs Int.natAbs_neg r) P, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    exact (totalDegree_add _ _).trans
      (max_le_max (mvpoly_coeff_le_lem_42 P m) (mvpoly_coeff_le_lem_42 Q m))
  · refine Finset.sup_le fun m _ => ?_
    rw [coeff_mul]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans
      (add_le_add (mvpoly_coeff_le_lem_42 P x.1) (mvpoly_coeff_le_lem_42 Q x.2)))
  · unfold aux_sym_6081
    rw [support_neg]
    simp only [coeff_neg, totalDegree_neg]

theorem mvpoly_eq_zero_lem_30 {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    aux_sym_2804 (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ z.natAbs ∧
      aux_sym_6081 (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [aux_sym_2804, aux_sym_6081]
  · have h_step_30659 : (C z : MvPolynomial σ ℤ) ≠ 0 := by simpa using hz
    refine ⟨le_of_eq ?_, ?_⟩
    · simp only [aux_sym_2804, support_monomial, h_step_30659, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
      simp only [C_apply, support_monomial, hz, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
    · simp only [aux_sym_6081, support_monomial, h_step_30659, Finset.sup_singleton, coeff_monomial, ↓reduceIte,
        totalDegree_C]

theorem mvpoly_eq_lem_204 {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = monomial m (C z) := by
  rw [← map_intCast (C : MvPolynomial σ ℤ →+* MvPolynomial (Fin 2) (MvPolynomial σ ℤ)),
    ← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id, C_mul_monomial, mul_one]

theorem sum_eq_zero_of_mvpoly_finset_lem_2 {σ ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (hg : ∀ i ∈ s, aux_sym_6081 (g i) = 0) :
    aux_sym_2804 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, aux_sym_2804 (g i) ∧ aux_sym_6081 (∑ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_2804, aux_sym_6081]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hD := le_of_mvpoly_lem_63 (g a) (∑ i ∈ s, g i)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨hD.1.trans (Nat.add_le_add_left ih'.1 _), Nat.le_zero.mp ?_⟩
    calc aux_sym_6081 (g a + ∑ i ∈ s, g i) ≤ max (aux_sym_6081 (g a)) (aux_sym_6081 (∑ i ∈ s, g i)) := hD.2.2.2.1
      _ = 0 := by rw [hga, ih'.2]; rfl

theorem mvpoly_poly_eq_zero_of_coeff_lem (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (σ : Type)
    (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n) (hf1 : f.natDegree ≤ 6 * n ^ 2)
    (hf2 : ∀ i, |f.coeff i| ≤ (aux_sym_1700 n : ℤ)) :
    aux_sym_2804 (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
            (6 * n ^ 2 + 1) * aux_sym_1700 n ∧
      aux_sym_6081 (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
      (∀ i, aux_sym_2804 (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 3 * 2 ^ n ∧
        aux_sym_6081 (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0) ∧
      ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
        aux_sym_2804 (P ^ k) ≤ aux_sym_2804 P ^ k ∧ aux_sym_6081 (P ^ k) ≤ k * aux_sym_6081 P := by
  have aux_sym_5406 : ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
      aux_sym_2804 (P ^ k) ≤ aux_sym_2804 P ^ k ∧ aux_sym_6081 (P ^ k) ≤ k * aux_sym_6081 P := by
    intro P k
    induction k with
    | zero =>
      have h1 := mvpoly_eq_zero_lem_30 (σ := σ) 0 1
      rw [← C_apply, map_one] at h1
      simp only [pow_zero, zero_mul]
      exact ⟨by simpa using h1.1, h1.2.le⟩
    | succ k ih =>
      have hD := le_of_mvpoly_lem_63 (P ^ k) P
      rw [pow_succ, pow_succ]
      refine ⟨hD.2.1.trans (Nat.mul_le_mul_right _ ih.1), hD.2.2.2.2.1.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ih.2 _
  have h_step_12338 : ∀ (z : ℤ) (m : Fin 2 →₀ ℕ),
      aux_sym_2804 ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) ≤ z.natAbs ∧
        aux_sym_6081 ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = 0 := by
    intro z m
    rw [mvpoly_eq_lem_204]
    exact mvpoly_eq_zero_lem_30 m z
  refine ⟨?_, ?_, ?_, aux_sym_5406⟩
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    have hs := sum_eq_zero_of_mvpoly_finset_lem_2 (Finset.range (f.natDegree + 1))
      (fun i => ((f.coeff i : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (Finsupp.single 0 i) 1) (fun i _ => (h_step_12338 _ _).2)
    refine hs.1.trans ?_
    calc ∑ i ∈ Finset.range (f.natDegree + 1), aux_sym_2804 (((f.coeff i : ℤ) :
          MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial (Finsupp.single 0 i) 1)
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), aux_sym_1700 n := by
          refine Finset.sum_le_sum fun i _ => (h_step_12338 _ _).1.trans ?_
          have h3 : ((f.coeff i).natAbs : ℤ) ≤ (aux_sym_1700 n : ℤ) := by
            rw [Int.natCast_natAbs]; exact hf2 i
          exact_mod_cast h3
      _ = (f.natDegree + 1) * aux_sym_1700 n := by simp
      _ ≤ (6 * n ^ 2 + 1) * aux_sym_1700 n := Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    exact (sum_eq_zero_of_mvpoly_finset_lem_2 _ _ (fun i _ => (h_step_12338 _ _).2)).2
  · intro i
    have e : (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) =
        ∑ j : Fin 3, ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1 := by
      simp [aux_sym_378, Fin.sum_univ_three, X, ← C_apply]
    rw [e]
    have hs := sum_eq_zero_of_mvpoly_finset_lem_2 (Finset.univ : Finset (Fin 3))
      (fun j => ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1) (fun j _ => (h_step_12338 _ _).2)
    refine ⟨hs.1.trans ?_, hs.2⟩
    calc ∑ j : Fin 3, aux_sym_2804 (((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1)
        ≤ ∑ _j : Fin 3, 2 ^ n := Finset.sum_le_sum fun j _ => (h_step_12338 _ _).1.trans (hc i j)
      _ = 3 * 2 ^ n := by simp

theorem le_of_mvpoly_lem_165 {σ : Type} {Y j j' d d' : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : aux_sym_2804 P ≤ Y ^ j ∧ aux_sym_6081 P ≤ d) (hQ : aux_sym_2804 Q ≤ Y ^ j' ∧ aux_sym_6081 Q ≤ d') :
    aux_sym_2804 (P * Q) ≤ Y ^ (j + j') ∧ aux_sym_6081 (P * Q) ≤ d + d' := by
  obtain ⟨-, h2, -, -, h5, -⟩ := le_of_mvpoly_lem_63 P Q
  refine ⟨h2.trans ?_, h5.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.1 hQ.1

theorem le_of_mvpoly_lem_159 {σ : Type} {Y j d : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} (k : ℕ)
    (aux_sym_5406 : aux_sym_2804 (P ^ k) ≤ aux_sym_2804 P ^ k ∧ aux_sym_6081 (P ^ k) ≤ k * aux_sym_6081 P)
    (hP : aux_sym_2804 P ≤ Y ^ j ∧ aux_sym_6081 P ≤ d) : aux_sym_2804 (P ^ k) ≤ Y ^ (k * j) ∧ aux_sym_6081 (P ^ k) ≤ k * d := by
  refine ⟨aux_sym_5406.1.trans ?_, aux_sym_5406.2.trans (Nat.mul_le_mul_left k hP.2)⟩
  rw [Nat.mul_comm k j, pow_mul]
  exact Nat.pow_le_pow_left hP.1 k

theorem le_of_mvpoly_lem_121 {σ : Type} {Y j d D V : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hY : 1 ≤ Y) (hP : aux_sym_2804 P ≤ Y ^ j ∧ aux_sym_6081 P ≤ d) (hj : j ≤ D) (hd : d ≤ V) :
    aux_sym_2804 P ≤ 1 * Y ^ D ∧ aux_sym_6081 P ≤ V :=
  ⟨by rw [one_mul]; exact hP.1.trans (Nat.pow_le_pow_right hY hj), hP.2.trans hd⟩

theorem le_of_mvpoly_lem_99 {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : aux_sym_2804 P ≤ a * Z ∧ aux_sym_6081 P ≤ V) (hQ : aux_sym_2804 Q ≤ b * Z ∧ aux_sym_6081 Q ≤ V) :
    aux_sym_2804 (P + Q) ≤ (a + b) * Z ∧ aux_sym_6081 (P + Q) ≤ V := by
  obtain ⟨h1, -, -, h4, -, -⟩ := le_of_mvpoly_lem_63 P Q
  refine ⟨h1.trans ?_, h4.trans (max_le hP.2 hQ.2)⟩
  rw [add_mul]
  exact Nat.add_le_add hP.1 hQ.1

theorem le_of_mvpoly_lem_146 {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : aux_sym_2804 P ≤ a * Z ∧ aux_sym_6081 P ≤ V) (hQ : aux_sym_2804 Q ≤ b * Z ∧ aux_sym_6081 Q ≤ V) :
    aux_sym_2804 (P - Q) ≤ (a + b) * Z ∧ aux_sym_6081 (P - Q) ≤ V := by
  obtain ⟨-, -, h3, -, -, aux_sym_10106⟩ := le_of_mvpoly_lem_63 Q Q
  rw [sub_eq_add_neg]
  exact le_of_mvpoly_lem_99 hP ⟨by rw [h3]; exact hQ.1, by rw [aux_sym_10106]; exact hQ.2⟩

theorem card_sum_le_of_mvpoly_lem_2 {σ ι : Type} {Z V a : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (h : ∀ i ∈ s, aux_sym_2804 (g i) ≤ a * Z ∧ aux_sym_6081 (g i) ≤ V) :
    aux_sym_2804 (∑ i ∈ s, g i) ≤ (s.card * a) * Z ∧ aux_sym_6081 (∑ i ∈ s, g i) ≤ V := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_2804, aux_sym_6081]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm,
      Nat.one_mul]
    exact le_of_mvpoly_lem_99 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem le_of_mvpoly_lem_105 {σ : Type} {Z V a b : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : aux_sym_2804 P ≤ a * Z ∧ aux_sym_6081 P ≤ V) (hab : a ≤ b) : aux_sym_2804 P ≤ b * Z ∧ aux_sym_6081 P ≤ V :=
  ⟨hP.1.trans (Nat.mul_le_mul_right Z hab), hP.2⟩

theorem aux_le_lem_10648 (n : ℕ) (hn : 1 ≤ n) : aux_decl_113 n + 2 + aux_decl_113 n * (2 * n ^ 2) ≤ aux_sym_4206 n := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h5 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have aux_sym_10106 : aux_sym_4206 n = 4782969 * n ^ 7 := by unfold aux_sym_4206; ring
  have h7 : aux_decl_113 n ≤ 252 * n ^ 2 := by unfold aux_decl_113; nlinarith
  have h_step_21241 : aux_decl_113 n * (2 * n ^ 2 + 1) ≤ 252 * n ^ 2 * (3 * n ^ 2) :=
    Nat.mul_le_mul h7 (by omega)
  rw [aux_sym_10106]
  nlinarith

theorem le_of_mvpoly_poly_lem_14 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {σ : Type}
    (T : auxDef_35 n → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (M : ℕ) (hM : 1 ≤ M)
    (hT : ∀ s, aux_sym_2804 (T s) ≤ M ∧ aux_sym_6081 (T s) ≤ 1) (hn : 1 ≤ n) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (aux_sym_1700 n : ℤ)) (e : AuxNs4661) :
    aux_sym_2804 (mvpolyPolyAevalDef_9 n c f _ T e) ≤ (n + 90) * aux_sym_5393 n M ^ aux_sym_4206 n ∧ aux_sym_6081 (mvpolyPolyAevalDef_9 n c f _ T e) ≤ aux_decl_113 n + 1 := by
  obtain ⟨hF, hF0, aux_sym_8385, aux_sym_5406⟩ := mvpoly_poly_eq_zero_of_coeff_lem n c f σ hc hf1 hf2
  have h_step_47949 : aux_sym_5393 n M = 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1) := rfl
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h_step_9368 : M ≤ aux_sym_5393 n M := by
    rw [h_step_47949, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1) =
      M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1)) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_40752 : 1 ≤ aux_sym_5393 n M := hM.trans h_step_9368
  have h_step_52333 : (6 * n ^ 2 + 1) * aux_sym_1700 n ≤ aux_sym_5393 n M := by
    rw [h_step_47949, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1) =
      (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1) * (4 * M * 2 ^ n) by ring]
    calc (6 * n ^ 2 + 1) * aux_sym_1700 n ≤ (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_5914 : 3 * 2 ^ n ≤ aux_sym_5393 n M := by
    rw [h_step_47949, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1) =
      4 * 2 ^ n * (M * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1)) by ring]
    calc 3 * 2 ^ n ≤ 4 * 2 ^ n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 : n ≤ aux_decl_113 n := by unfold aux_decl_113; nlinarith
  have aux_sym_8366 : 7 ≤ aux_decl_113 n := by unfold aux_decl_113; nlinarith
  have h_step_22190 := aux_le_lem_10648 n hn
  set F : MvPolynomial (Fin 2) (MvPolynomial σ ℤ) := Polynomial.aeval (X 0) f with h_step_29193
  have aux_sym_1120 : ∀ s, aux_sym_2804 (T s) ≤ aux_sym_5393 n M ^ 1 ∧ aux_sym_6081 (T s) ≤ 1 :=
    fun s => ⟨by rw [pow_one]; exact (hT s).1.trans h_step_9368, (hT s).2⟩
  have aux_sym_6110 : aux_sym_2804 F ≤ aux_sym_5393 n M ^ 1 ∧ aux_sym_6081 F ≤ 0 := ⟨by rw [pow_one]; exact hF.trans h_step_52333, hF0.le⟩
  have bL : ∀ i, aux_sym_2804 (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
      aux_sym_5393 n M ^ 1 ∧ aux_sym_6081 (aux_sym_378 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 0 :=
    fun i => ⟨by rw [pow_one]; exact (aux_sym_8385 i).1.trans h_step_5914, (aux_sym_8385 i).2.le⟩
  have h_step_14489 : ∀ k ≤ aux_decl_113 n, aux_sym_2804 ((F ^ (2 * n ^ 2)) ^ k) ≤ aux_sym_5393 n M ^ (aux_decl_113 n * (2 * n ^ 2)) ∧
      aux_sym_6081 ((F ^ (2 * n ^ 2)) ^ k) ≤ 0 := by
    intro k hk
    have h := le_of_mvpoly_lem_159 k (aux_sym_5406 _ _) (le_of_mvpoly_lem_159 (2 * n ^ 2) (aux_sym_5406 _ _) aux_sym_6110)
    refine ⟨h.1.trans (Nat.pow_le_pow_right h_step_40752 ?_), by simpa using h.2⟩
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ hk
  have h_step_4941 : aux_sym_2804 (F ^ (2 * n ^ 2)) ≤ aux_sym_5393 n M ^ (aux_decl_113 n * (2 * n ^ 2)) ∧
      aux_sym_6081 (F ^ (2 * n ^ 2)) ≤ 0 := by
    simpa using h_step_14489 1 (by omega)
  generalize aux_decl_113 n * (2 * n ^ 2) = C at h_step_14489 h_step_4941 h_step_22190
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [mvpolyPolyAevalDef_9, Sum.elim_inl]
    refine le_of_mvpoly_lem_105 (le_of_mvpoly_lem_99
      (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_159 n (aux_sym_5406 _ _) (aux_sym_1120 _)) (by omega) (by omega))
      (card_sum_le_of_mvpoly_lem_2 _ _ fun j _ => le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 (aux_sym_1120 _)
        (le_of_mvpoly_lem_159 j (aux_sym_5406 _ _) (aux_sym_1120 _))) (h_step_14489 (n - j) (by omega))) ?_ ?_)) ?_
    · have := j.isLt; omega
    · have := j.isLt; omega
    · simp; omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        aux_sym_2804 P ≤ b * aux_sym_5393 n M ^ aux_sym_4206 n ∧ aux_sym_6081 P ≤ aux_decl_113 n + 1 → b ≤ n + 90 →
        aux_sym_2804 P ≤ (n + 90) * aux_sym_5393 n M ^ aux_sym_4206 n ∧ aux_sym_6081 P ≤ aux_decl_113 n + 1 := fun h hb => le_of_mvpoly_lem_105 h hb
    fin_cases t <;>
      simp only [mvpolyPolyAevalDef_9, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact hS (le_of_mvpoly_lem_146 (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (aux_sym_1120 _) (aux_sym_1120 _)) (by omega)
        (by omega)) (le_of_mvpoly_lem_121 h_step_40752 (aux_sym_1120 _) (by omega) (by omega))) (by omega)
    · exact hS (le_of_mvpoly_lem_146
        (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_159 n (aux_sym_5406 _ _) (aux_sym_1120 _)) (by omega) (by omega))
        (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 aux_sym_6110 (aux_sym_1120 _)) (h_step_14489 (n - 1) (by omega)))
          (by omega) (by omega))) (by omega)
    · refine hS (le_of_mvpoly_lem_146 (le_of_mvpoly_lem_146
        (card_sum_le_of_mvpoly_lem_2 _ _ fun i _ => card_sum_le_of_mvpoly_lem_2 _ _ fun a _ =>
          le_of_mvpoly_lem_121 h_step_40752 (aux_sym_1120 _) (by omega) (by omega))
        (le_of_mvpoly_lem_121 h_step_40752 h_step_4941 (by omega) (by omega)))
        (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 aux_sym_6110 (aux_sym_1120 _)) (by omega) (by omega))) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        aux_sym_2804 P ≤ b * aux_sym_5393 n M ^ aux_sym_4206 n ∧ aux_sym_6081 P ≤ aux_decl_113 n + 1 → b ≤ n + 90 →
        aux_sym_2804 P ≤ (n + 90) * aux_sym_5393 n M ^ aux_sym_4206 n ∧ aux_sym_6081 P ≤ aux_decl_113 n + 1 := fun h hb => le_of_mvpoly_lem_105 h hb
    have h0 : aux_sym_2804 (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
        aux_sym_6081 (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by simp [aux_sym_2804, aux_sym_6081]
    have ha := a.isLt
    have hq := Nat.div_le_self (aux_decl_113 n) (aux_sym_199 a)
    fin_cases t <;>
      simp only [mvpolyPolyAevalDef_9, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · exact hS (le_of_mvpoly_lem_146 (le_of_mvpoly_lem_146
          (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 (aux_sym_1120 _) (bL _)) h_step_4941) (by omega)
            (by omega))
          (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (aux_sym_1120 _) (aux_sym_1120 _)) (by omega) (by omega)))
          (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 aux_sym_6110 (aux_sym_1120 _)) h_step_4941) (by omega)
            (by omega))) (by omega)
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · rw [add_mul]
        exact hS (le_of_mvpoly_lem_146
          (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (aux_sym_1120 _) (le_of_mvpoly_lem_159 _ (aux_sym_5406 _ _) (aux_sym_1120 _)))
            (by omega) (by omega))
          (le_of_mvpoly_lem_99
            (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 (bL _) (aux_sym_1120 _)) (h_step_14489 _ (by omega)))
              (by omega) (by omega))
            (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_159 7 (aux_sym_5406 _ _) aux_sym_6110)
              (aux_sym_1120 _)) (h_step_14489 _ (by omega))) (by omega) (by omega)))) (by omega)
    · rw [sub_mul]
      generalize aux_decl_113 n / aux_sym_199 a = q at hq ⊢
      exact hS (le_of_mvpoly_lem_146 (le_of_mvpoly_lem_146
        (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 (aux_sym_1120 _) (aux_sym_1120 _)) (h_step_14489 q hq)) (by omega)
          (by omega))
        (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_159 _ (aux_sym_5406 _ _) aux_sym_6110)
          (aux_sym_1120 _)) (h_step_14489 q hq)) (by omega) (by omega)))
        (le_of_mvpoly_lem_121 h_step_40752 (le_of_mvpoly_lem_165 (le_of_mvpoly_lem_159 q (aux_sym_5406 _ _) (aux_sym_1120 _)) (aux_sym_1120 _)) (by omega)
          (by omega))) (by omega)

theorem aux_le_lem_4233 (n : ℕ) : 9 * n ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem aux_le_lem_6897 (n : ℕ) (hn : 1 ≤ n) : auxDef_2486 n + 1 ≤ (9 * n) ^ 11 := by
  have h7 : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h4 : 3 * aux_decl_113 n + 1 ≤ (9 * n) ^ 4 := by
    unfold aux_decl_113
    have a : n ≤ n ^ 2 := by nlinarith
    have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    have c : 1 ≤ n ^ 2 := by nlinarith
    rw [mul_pow]
    norm_num
    omega
  calc auxDef_2486 n + 1 ≤ (3 * aux_decl_113 n + 1) * (9 * n) ^ 7 := by
        unfold auxDef_2486 aux_sym_4206
        rw [add_mul, one_mul]
        omega
    _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
    _ = (9 * n) ^ 11 := by rw [← pow_add]

theorem aux_le_lem_8349 (n : ℕ) (hn : 1 ≤ n) : (auxDef_2486 n + 1) ^ 2 ≤ 2 ^ (88 * n) := by
  calc (auxDef_2486 n + 1) ^ 2 ≤ ((9 * n) ^ 11) ^ 2 :=
        Nat.pow_le_pow_left (aux_le_lem_6897 n hn) 2
    _ ≤ ((16 ^ n) ^ 11) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (aux_le_lem_4233 n) 11) 2
    _ = 2 ^ (88 * n) := by
        rw [← pow_mul, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        congr 1
        ring

theorem aux_le_lem_4288 (n : ℕ) (hn : 1 ≤ n) : aux_sym_5393 n ((auxDef_2486 n + 1) ^ 2) ≤ 2 ^ (200 * n ^ 2) := by
  have aux_sym_10106 : 6 * n ^ 2 + 1 ≤ 2 ^ (8 * n) := by
    calc 6 * n ^ 2 + 1 ≤ (9 * n) ^ 2 := by nlinarith
      _ ≤ (16 ^ n) ^ 2 := Nat.pow_le_pow_left (aux_le_lem_4233 n) 2
      _ = 2 ^ (8 * n) := by
          rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          congr 1
          ring
  have hH : aux_sym_1700 n + 1 ≤ 2 ^ ((5 * n + 5) ^ 2 + 1) := by
    unfold aux_sym_1700
    have : 1 ≤ 2 ^ (5 * n + 5) ^ 2 := Nat.one_le_two_pow
    rw [pow_succ (2 : ℕ) ((5 * n + 5) ^ 2)]
    omega
  have hE : 2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1) ≤ 200 * n ^ 2 := by nlinarith
  calc aux_sym_5393 n ((auxDef_2486 n + 1) ^ 2)
        ≤ 2 ^ 2 * 2 ^ (88 * n) * 2 ^ n * 2 ^ (8 * n) * 2 ^ ((5 * n + 5) ^ 2 + 1) := by
          unfold aux_sym_5393
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by norm_num) (aux_le_lem_8349 n hn)) le_rfl) aux_sym_10106) hH
    _ = 2 ^ (2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1)) := by simp only [pow_add]
    _ ≤ 2 ^ (200 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) hE

theorem aux_le_lem_10095 (n : ℕ) (hn : 1 ≤ n) : n + 91 + 200 * n ^ 2 * aux_sym_4206 n ≤ aux_sym_4206 n ^ 4 := by
  have hq : 1 ≤ aux_sym_4206 n := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a : n ≤ n ^ 2 := by nlinarith
  have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_step_33405 : 292 * n ^ 2 ≤ aux_sym_4206 n := by
    unfold aux_sym_4206
    calc 292 * n ^ 2 ≤ 9 ^ 7 * n ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 9 ^ 7 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))
      _ = (9 * n) ^ 7 := by rw [mul_pow]
  have hq3 : 1 ≤ aux_sym_4206 n ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc n + 91 + 200 * n ^ 2 * aux_sym_4206 n ≤ 292 * n ^ 2 * aux_sym_4206 n := by nlinarith
    _ ≤ aux_sym_4206 n * aux_sym_4206 n := Nat.mul_le_mul_right _ h_step_33405
    _ ≤ aux_sym_4206 n * aux_sym_4206 n * aux_sym_4206 n ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    _ = aux_sym_4206 n ^ 4 := by ring

theorem aux_le_lem_4102 (n : ℕ) (hn : 1 ≤ n) :
    (n + 91) * aux_sym_5393 n ((auxDef_2486 n + 1) ^ 2) ^ aux_sym_4206 n ≤ 2 ^ (aux_sym_4206 n ^ 4) := by
  calc (n + 91) * aux_sym_5393 n ((auxDef_2486 n + 1) ^ 2) ^ aux_sym_4206 n ≤ 2 ^ (n + 91) * (2 ^ (200 * n ^ 2)) ^ aux_sym_4206 n :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (aux_le_lem_4288 n hn) _)
    _ = 2 ^ (n + 91 + 200 * n ^ 2 * aux_sym_4206 n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (aux_sym_4206 n ^ 4) := Nat.pow_le_pow_right (by norm_num) (aux_le_lem_10095 n hn)

theorem exp_le_lem_157 (n : ℕ) (hn : 1 ≤ n) :
    (((n + 91) * aux_sym_5393 n ((auxDef_2486 n + 1) ^ 2) ^ aux_sym_4206 n : ℕ) : ℝ) ≤ Real.exp ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (((n + 91) * aux_sym_5393 n ((auxDef_2486 n + 1) ^ 2) ^ aux_sym_4206 n : ℕ) : ℝ)
        ≤ ((2 ^ (aux_sym_4206 n ^ 4) : ℕ) : ℝ) := Nat.cast_le.mpr (aux_le_lem_4102 n hn)
    _ = (2 : ℝ) ^ (aux_sym_4206 n ^ 4) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ (aux_sym_4206 n ^ 4) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) := Real.exp_one_pow _

theorem mvpoly_le_lem_104 {σ : Type} (m : Fin 2 →₀ ℕ) (v : σ) :
    aux_sym_2804 (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 ∧
      aux_sym_6081 (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 := by
  have hX : (X v : MvPolynomial σ ℤ) ≠ 0 := X_ne_zero v
  refine ⟨?_, ?_⟩
  · simp [aux_sym_2804, support_monomial, hX, support_X, coeff_X]
  · simp [aux_sym_6081, support_monomial, hX, totalDegree_X]

theorem card_le_of_mvpoly_lem_8 {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    aux_sym_2804 (mvpolySumDef_39 aux_sym_3623 t) ≤ (aux_sym_3623 t).support.card ∧ aux_sym_6081 (mvpolySumDef_39 aux_sym_3623 t) ≤ 1 := by
  have h0 : aux_sym_2804 (0 : MvPolynomial (Fin 2) (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) ≤ 0 := by simp [aux_sym_2804]
  unfold mvpolySumDef_39
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ m : (aux_sym_3623 t).support,
            aux_sym_2804 (monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩ : MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) :=
          Finset.le_sum_of_subadditive aux_sym_2804 h0 (fun P Q => (le_of_mvpoly_lem_63 P Q).1) _ _
      _ ≤ ∑ _m : (aux_sym_3623 t).support, 1 := Finset.sum_le_sum fun m _ => (mvpoly_le_lem_104 _ _).1
      _ = (aux_sym_3623 t).support.card := by simp
  · exact Finset.sum_induction _ (fun Q => aux_sym_6081 Q ≤ 1)
      (fun P Q hP hQ => ((le_of_mvpoly_lem_63 P Q).2.2.2.1).trans (max_le hP hQ)) (by simp [aux_sym_6081])
      (fun m _ => (mvpoly_le_lem_104 _ _).2)

theorem mvpoly_coeff_eq_zero_lem_11 {σ : Type} (Ψ : MvPolynomial (Fin 2) ℤ) :
    aux_sym_2804 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) ≤ ∑ a ∈ Ψ.support, (Ψ.coeff a).natAbs ∧
      aux_sym_6081 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) = 0 := by
  have hc : ∀ m, (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).coeff m = C (Ψ.coeff m) := by
    intro m
    rw [coeff_map]
    exact DFunLike.congr_fun (RingHom.ext_int _ _) _
  have aux_sym_7472 : ∀ z : ℤ, ∑ a ∈ (C z : MvPolynomial σ ℤ).support,
      ((C z : MvPolynomial σ ℤ).coeff a).natAbs = z.natAbs := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · rw [support_C, if_neg hz, Finset.sum_singleton, coeff_C, if_pos rfl]
  refine ⟨?_, ?_⟩
  · unfold aux_sym_2804
    calc _ = ∑ m ∈ (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).support, (Ψ.coeff m).natAbs :=
          Finset.sum_congr rfl fun m _ => by rw [hc, aux_sym_7472]
      _ ≤ _ := Finset.sum_le_sum_of_subset (support_map_subset _ _)
  · unfold aux_sym_6081
    exact le_antisymm (Finset.sup_le fun m _ => by rw [hc, totalDegree_C]) (Nat.zero_le _)

theorem mvpoly_coeff_le_lem_34 {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) :
    (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) ≤ aux_sym_2804 Q ∧
      (Q.coeff m).totalDegree ≤ aux_sym_6081 Q := by
  by_cases hm : m ∈ Q.support
  · refine ⟨?_, Finset.le_sup (f := fun m => (Q.coeff m).totalDegree) hm⟩
    have h1 : (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) =
        ((∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Finset.single_le_sum
      (f := fun m => ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm]

theorem aux_le_lem_2289 (n : ℕ) (hn : 1 ≤ n) : aux_decl_113 n + 1 ≤ aux_sym_4206 n ^ 4 := by
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : aux_decl_113 n + 1 ≤ (9 * n) ^ 3 := by
    unfold aux_decl_113
    nlinarith
  calc aux_decl_113 n + 1 ≤ (9 * n) ^ 3 := h1
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = aux_sym_4206 n ^ 4 := by unfold aux_sym_4206; ring


theorem card_prod_le_of_mvpoly_lem {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (M : ℕ) (hP : ∀ i, aux_sym_2804 (P i) ≤ M ∧ aux_sym_6081 (P i) ≤ 1) :
    aux_sym_2804 (∏ i ∈ s, P i) ≤ M ^ s.card ∧ aux_sym_6081 (∏ i ∈ s, P i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [aux_sym_2804]
    · simp [aux_sym_6081]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨((le_of_mvpoly_lem_63 _ _).2.1).trans ?_, ((le_of_mvpoly_lem_63 _ _).2.2.2.2.1).trans ?_⟩
    · rw [pow_succ]
      calc aux_sym_2804 (P a) * aux_sym_2804 (∏ i ∈ s, P i) ≤ M * M ^ s.card := Nat.mul_le_mul (hP a).1 ih.1
        _ = M ^ s.card * M := by ring
    · have := (hP a).2; have := ih.2; omega

theorem mem_of_mvpoly_poly_lem_13 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (aux_sym_3623 : AuxStruct302 n r → MvPolynomial (Fin 2) ℂ)
    (aux_sym_8921 : ∀ t, (aux_sym_3623 t).totalDegree ≤ auxDef_2486 n)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : aux_sym_388 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (aux_sym_1700 n : ℤ)) :
    ∀ p ∈ mvpolyPolyComplexDef_45 n r Ψ c f aux_sym_3623, AuxNs302 (aux_sym_4206 n ^ 4) ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) p := by
  intro p hp
  have hM1 : 1 ≤ (auxDef_2486 n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTm : ∀ t, aux_sym_2804 (mvpolySumDef_39 aux_sym_3623 t) ≤ (auxDef_2486 n + 1) ^ 2 ∧ aux_sym_6081 (mvpolySumDef_39 aux_sym_3623 t) ≤ 1 := fun t =>
    ⟨(card_le_of_mvpoly_lem_8 aux_sym_3623 t).1.trans ((aux_le_lem_8643 _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (aux_sym_8921 t)) 2)), (card_le_of_mvpoly_lem_8 aux_sym_3623 t).2⟩
  have h_step_12838 : 1 ≤ aux_sym_4206 n ^ 4 := by have := aux_le_lem_2289 n hn; omega
  have h_step_35955 : 2 ≤ aux_sym_4206 n := by
    unfold aux_sym_4206
    calc 2 ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_step_51028 : n ≤ aux_sym_4206 n := by
    unfold aux_sym_4206
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  set M := (auxDef_2486 n + 1) ^ 2 with h_step_20107
  set Y := aux_sym_5393 n M with h_step_47949
  have h_step_9368 : M ≤ Y := by
    have h_step_20093 : Y = M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1)) := by
      rw [h_step_47949]; unfold aux_sym_5393; ring
    rw [h_step_20093]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_40752 : 1 ≤ Y := hM1.trans h_step_9368
  have h_step_10908 : 2 ^ n ≤ Y := by
    have h_step_20093 : Y = 2 ^ n * (4 * M * (6 * n ^ 2 + 1) * (aux_sym_1700 n + 1)) := by
      rw [h_step_47949]; unfold aux_sym_5393; ring
    rw [h_step_20093]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_16517 : Y ≤ Y ^ aux_sym_4206 n := Nat.le_self_pow (by omega) _
  have h_step_24407 : M * M ≤ Y ^ aux_sym_4206 n := by
    calc M * M ≤ Y * Y := Nat.mul_le_mul h_step_9368 h_step_9368
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ aux_sym_4206 n := Nat.pow_le_pow_right h_step_40752 h_step_35955
  have hfin : ∀ Q : MvPolynomial (Fin 2) (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ),
      aux_sym_2804 Q ≤ (n + 91) * Y ^ aux_sym_4206 n → aux_sym_6081 Q ≤ aux_decl_113 n + 1 → ∀ m,
        AuxNs302 (aux_sym_4206 n ^ 4) ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) (Q.coeff m) := by
    intro Q h_step_8187 h_step_21208 m
    obtain ⟨hc1, aux_sym_514⟩ := mvpoly_coeff_le_lem_34 Q m
    refine ⟨aux_sym_514.trans (h_step_21208.trans (aux_le_lem_2289 n hn)), hc1.trans ?_⟩
    calc (aux_sym_2804 Q : ℝ) ≤ (((n + 91) * Y ^ aux_sym_4206 n : ℕ) : ℝ) := by exact_mod_cast h_step_8187
      _ ≤ _ := exp_le_lem_157 n hn
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, rfl⟩
  · obtain ⟨hS1, hS2⟩ := le_of_mvpoly_poly_lem_14 n c f (fun s => mvpolySumDef_39 aux_sym_3623 (.inl (j, .inl s))) _ hM1
      (fun s => hTm _) hn hc hf1 hf2 e
    have hR1 : aux_sym_2804 (mvpolySumDef_39 aux_sym_3623 (.inr j) * mvpolySumDef_39 aux_sym_3623 (.inl (j, .inr e))) ≤ M * M :=
      ((le_of_mvpoly_lem_63 _ _).2.1).trans (Nat.mul_le_mul (hTm _).1 (hTm _).1)
    have h_step_2433 : aux_sym_6081 (mvpolySumDef_39 aux_sym_3623 (.inr j) * mvpolySumDef_39 aux_sym_3623 (.inl (j, .inr e))) ≤ 2 :=
      ((le_of_mvpoly_lem_63 _ _).2.2.2.2.1).trans
        (by have := (hTm (.inr j)).2; have := (hTm (.inl (j, .inr e))).2; omega)
    generalize mvpolySumDef_39 aux_sym_3623 (.inr j) * mvpolySumDef_39 aux_sym_3623 (.inl (j, .inr e)) = R at hR1 h_step_2433 ⊢
    generalize mvpolyPolyAevalDef_9 n c f _ (fun s => mvpolySumDef_39 aux_sym_3623 (.inl (j, .inl s))) e = S at hS1 hS2 ⊢
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (le_of_mvpoly_lem_63 S (-R)).1
      rw [(le_of_mvpoly_lem_63 R R).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((le_of_mvpoly_lem_63 S (-R)).2.2.2.1).trans (max_le hS2 ?_)
      rw [(le_of_mvpoly_lem_63 R R).2.2.2.2.2]
      have : 1 ≤ aux_decl_113 n := by unfold aux_decl_113; omega
      omega
  · refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [totalDegree_X, totalDegree_one]; omega
    · have aux_sym_8036 : (Finsupp.single (⟨auxDef_3365 j, m⟩ : aux_sym_384 aux_sym_3623) 1) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hsub : (X ⟨auxDef_3365 j, m⟩ - 1 : MvPolynomial (aux_sym_384 aux_sym_3623) ℤ).support ⊆
          {Finsupp.single ⟨auxDef_3365 j, m⟩ 1, 0} := by
        intro a ha
        rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X, coeff_one] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
        simp at ha
      calc _ ≤ ∑ a ∈ ({Finsupp.single ⟨auxDef_3365 j, m⟩ 1, 0} : Finset (aux_sym_384 aux_sym_3623 →₀ ℕ)),
            |((X ⟨auxDef_3365 j, m⟩ - 1 : MvPolynomial (aux_sym_384 aux_sym_3623) ℤ).coeff a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = 2 := by
            rw [Finset.sum_pair aux_sym_8036]
            simp [coeff_X, coeff_one, aux_sym_8036, aux_sym_8036.symm]
            norm_num
        _ ≤ _ := by
            have := Real.add_one_le_exp ((aux_sym_4206 n ^ 4 : ℕ) : ℝ)
            have h1 : (1 : ℝ) ≤ ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) := by exact_mod_cast h_step_12838
            linarith
  · obtain ⟨hP1, hP2⟩ := card_prod_le_of_mvpoly_lem Finset.univ (fun j => mvpolySumDef_39 aux_sym_3623 (.inr j)) M (fun j => hTm _)
    obtain ⟨h_step_8187, h_step_21208⟩ := mvpoly_coeff_eq_zero_lem_11 (σ := aux_sym_384 aux_sym_3623) Ψ
    rw [Finset.card_univ, Fintype.card_fin] at hP1 hP2
    generalize ∏ j, mvpolySumDef_39 aux_sym_3623 (.inr j) = R at hP1 hP2 ⊢
    generalize map (Int.castRingHom (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) Ψ = T at h_step_8187 h_step_21208 ⊢
    have hMr : M ^ r ≤ Y ^ aux_sym_4206 n :=
      (Nat.pow_le_pow_left h_step_9368 r).trans (Nat.pow_le_pow_right h_step_40752 (hr.trans h_step_51028))
    have hT : aux_sym_2804 T ≤ Y ^ aux_sym_4206 n := (h_step_8187.trans hΨ.2).trans (h_step_10908.trans h_step_16517)
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (le_of_mvpoly_lem_63 R (-T)).1
      rw [(le_of_mvpoly_lem_63 T T).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((le_of_mvpoly_lem_63 R (-T)).2.2.2.1).trans (max_le ?_ ?_)
      · have : r ≤ aux_decl_113 n := by unfold aux_decl_113; nlinarith
        omega
      · rw [(le_of_mvpoly_lem_63 T T).2.2.2.2.2]
        omega

theorem card_le_of_mvpoly_complex_lem_2 (n r : ℕ) (aux_sym_3623 : AuxStruct302 n r → MvPolynomial (Fin 2) ℂ)
    (aux_sym_8921 : ∀ t, (aux_sym_3623 t).totalDegree ≤ auxDef_2486 n) (hn : 1 ≤ n) (hr : r ≤ n) :
    Fintype.card (aux_sym_384 aux_sym_3623) ≤ aux_sym_4206 n ^ 4 := by
  have hcard : Fintype.card (aux_sym_384 aux_sym_3623) = ∑ t, (aux_sym_3623 t).support.card := by
    simp [aux_sym_384, Fintype.card_sigma, Fintype.card_coe]
  have hS : Fintype.card (AuxStruct302 n r) = r * (199 * n + 489) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm : 1 ≤ 9 * n := by omega
  have h4 : 252 * (n ^ 2 + n + 1) + 1 ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    omega
  have hD : auxDef_2486 n + 1 ≤ (9 * n) ^ 11 := by
    unfold auxDef_2486 aux_decl_113 aux_sym_4206
    calc 3 * (84 * (n ^ 2 + n + 1)) * (9 * n) ^ 7 + 1
        ≤ (252 * (n ^ 2 + n + 1) + 1) * (9 * n) ^ 7 := by
          have : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ hm
          nlinarith
      _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
      _ = (9 * n) ^ 11 := by ring
  have h3 : r * (199 * n + 489) ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have h5 : r * (199 * n + 489) ≤ n * (199 * n + 489) := Nat.mul_le_mul_right _ hr
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    nlinarith
  rw [hcard]
  calc ∑ t, (aux_sym_3623 t).support.card ≤ ∑ _t : AuxStruct302 n r, (auxDef_2486 n + 1) ^ 2 := by
        refine Finset.sum_le_sum fun t _ => (aux_le_lem_8643 _).trans ?_
        exact Nat.pow_le_pow_left (by have := aux_sym_8921 t; omega) 2
    _ = r * (199 * n + 489) * (auxDef_2486 n + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul]
    _ ≤ (9 * n) ^ 4 * ((9 * n) ^ 11) ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hD 2)
    _ = (9 * n) ^ 26 := by ring
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right hm (by norm_num)
    _ = aux_sym_4206 n ^ 4 := by unfold aux_sym_4206; ring

theorem coeff_finsupp_eq_of_mvpoly_lem_38 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (h : ∀ m ∈ P.support, m 1 = 0) (d : ℕ) :
    P.coeff (Finsupp.single 0 d) = (mvpolyPolyAevalDef_25 P).coeff d := by
  rw [mvpolyPolyAevalDef_25, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two, Polynomial.coeff_C_mul]
  · intro m hm aux_sym_8036
    have h1 := h m hm
    simp only [Fin.prod_univ_two, h1, pow_zero, mul_one, Matrix.cons_val_zero]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · exact absurd (by ext i; fin_cases i <;> simp [hd, h1]) aux_sym_8036
    · simp
  · intro hnot
    rw [MvPolynomial.notMem_support_iff] at hnot
    simp [hnot]

theorem eq_of_mvpoly_ring_hom_lem_45 {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0)
    (φ : MvPolynomial (aux_sym_384 aux_sym_3623) ℤ →+* K0) (hφ : ∀ v : aux_sym_384 aux_sym_3623, φ (X v) = (aux_sym_3623 v.1).coeff v.2)
    (t : τ) : map φ (mvpolySumDef_39 aux_sym_3623 t) = aux_sym_3623 t := by
  rw [mvpolySumDef_39, map_sum]
  conv_rhs => rw [(aux_sym_3623 t).as_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, hφ]

theorem of_mvpoly_poly_lem_55 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (aux_sym_3623 : AuxStruct302 n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, mvpolyPolyDef_22 n c f ℂ (aux_sym_3623 (.inr j)) (fun _ => True) (fun s => aux_sym_3623 (.inl (j, .inl s))))
    (hC : ∀ j e, mvpolyPolyAevalDef_9 n c f ℂ (fun s => aux_sym_3623 (.inl (j, .inl s))) e =
      aux_sym_3623 (.inr j) * aux_sym_3623 (.inl (j, .inr e)))
    (aux_sym_8200 : ∏ j, aux_sym_3623 (.inr j) = map (Int.castRingHom ℂ) Ψ) :
    AuxNs434 (mvpolyPolyComplexDef_45 n r Ψ c f aux_sym_3623) (aux_decl_227 aux_sym_3623) := by
  have hφ : ∀ v : aux_sym_384 aux_sym_3623, (aeval (R := ℤ) (aux_decl_227 aux_sym_3623)).toRingHom (X v) = (aux_sym_3623 v.1).coeff v.2 :=
    fun v => by simp [aux_decl_227]
  have hT := eq_of_mvpoly_ring_hom_lem_45 aux_sym_3623 _ hφ
  have hint : ((aeval (R := ℤ) (aux_decl_227 aux_sym_3623)).toRingHom).comp
      (Int.castRingHom (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  intro p hp
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, hm, rfl⟩) | ⟨m, rfl⟩
  · change (aeval (R := ℤ) (aux_decl_227 aux_sym_3623)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_mul, eq_of_mvpoly_poly_lem_40]
    simp only [hT]
    rw [hC, sub_self]
    simp
  · have h_step_16576 : (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).Monic := (hP j).2.2.1
    have hsupp : ∀ m ∈ (aux_sym_3623 (auxDef_3365 j)).support, m 1 = 0 :=
      (hP j).2.1 (.inr (.inr 2)) (by simp [auxDef_13001])
    have key : (aux_sym_3623 (auxDef_3365 j)).coeff (Finsupp.single 0 (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).natDegree) = 1 := by
      rw [coeff_finsupp_eq_of_mvpoly_lem_38 _ hsupp]; exact h_step_16576.coeff_natDegree
    simp only [map_sub, aeval_X, map_one, aux_decl_227]
    rw [hm, key, sub_self]
  · change (aeval (R := ℤ) (aux_decl_227 aux_sym_3623)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_prod]
    simp only [hT]
    rw [MvPolynomial.map_map, hint, aux_sym_8200, sub_self]
    simp

theorem coeff_aeval_mem_of_mvpoly_lem_4 {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : aux_sym_384 aux_sym_3623 → F) (m : Fin 2 →₀ ℕ) :
    (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 t)).coeff m =
      if h : m ∈ (aux_sym_3623 t).support then u ⟨t, ⟨m, h⟩⟩ else 0 := by
  rw [coeff_map, mvpolySumDef_39, coeff_sum, map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun aux_sym_4348 => hb (Subtype.ext aux_sym_4348)), map_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (show ¬ ((b : Fin 2 →₀ ℕ) = m) from fun aux_sym_4348 => h (aux_sym_4348 ▸ b.2)), map_zero]

theorem aeval_subset_of_mvpoly_lem {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : aux_sym_384 aux_sym_3623 → F) : (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 t)).support ⊆ (aux_sym_3623 t).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_aeval_mem_of_mvpoly_lem_4] at hm
  by_contra h
  rw [dif_neg h] at hm
  exact hm rfl

theorem coeff_finsupp_eq_of_mvpoly_lem_5 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) (i : ℕ) :
    (mvpolyPolyAevalDef_25 P).coeff i = P.coeff (Finsupp.single 0 i) := by
  have hm : ∀ m ∈ P.support, m = Finsupp.single 0 (m 0) := by
    intro m hm'
    ext j
    fin_cases j <;> simp [hP m hm']
  have h_step_12338 : ∀ m ∈ P.support, (aeval ![Polynomial.X, 0] (monomial m (P.coeff m))).coeff i =
      if m = Finsupp.single 0 i then P.coeff m else 0 := by
    intro m hm'
    rw [hm m hm', aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = m 0
    · subst hi; simp
    · rw [if_neg hi, if_neg]
      intro he
      exact hi (by simpa using (congrArg (fun x => x 0) he).symm)
  conv_lhs => rw [mvpolyPolyAevalDef_25, P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl h_step_12338, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem mvpoly_aeval_le_lem_3 {τ K0 : Type} [CommRing K0] (aux_sym_3623 : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : aux_sym_384 aux_sym_3623 → F) : (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 t)).totalDegree ≤ (aux_sym_3623 t).totalDegree :=
  Finset.sup_mono (aeval_subset_of_mvpoly_lem aux_sym_3623 t u)


theorem aeval_prod_eq_zero_of_mvpoly_lem (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (aux_sym_3623 : AuxStruct302 n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, mvpolyPolyDef_22 n c f ℂ (aux_sym_3623 (.inr j)) (fun _ => True) (fun s => aux_sym_3623 (.inl (j, .inl s))))
    (F : Type) [Field F] (u : aux_sym_384 aux_sym_3623 → F) (hu : AuxNs434 (mvpolyPolyComplexDef_45 n r Ψ c f aux_sym_3623) u) :
    ∏ j, map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (.inr j)) = map (Int.castRingHom F) Ψ ∧
    ∀ j, mvpolyPolyDef_22 n c f F (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (.inr j)))
      (fun q => q = 0 ∨ ∃ v, q = u v)
      (fun s => map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (.inl (j, .inl s)))) := by
  have hint : ((aeval (R := ℤ) u).toRingHom).comp
      (Int.castRingHom (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) = Int.castRingHom F := RingHom.ext_int _ _
  refine ⟨?_, fun j => ?_⟩
  · have aux_sym_6647 : map (aeval u).toRingHom
        (∏ j, mvpolySumDef_39 aux_sym_3623 (.inr j) - map (Int.castRingHom (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ)) Ψ) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inr ⟨m, rfl⟩)).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_prod, MvPolynomial.map_map, hint] at aux_sym_6647
    exact aux_sym_6647
  refine ⟨fun s => ?_, fun s hs m hm => ?_, ?_, ?_, fun e => ?_⟩
  · refine ⟨(mvpoly_aeval_le_lem_3 aux_sym_3623 _ u).trans ((hP j).1 s).1, fun m => ?_⟩
    rw [coeff_aeval_mem_of_mvpoly_lem_4]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact (hP j).2.1 s hs m (aeval_subset_of_mvpoly_lem aux_sym_3623 _ u hm)
  · have huni : ∀ m ∈ (aux_sym_3623 (auxDef_3365 j)).support, m 1 = 0 := (hP j).2.1 (.inr (.inr 2)) rfl
    have h_step_16576 : (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).Monic := (hP j).2.2.1
    have aux_sym_1538 : (aux_sym_3623 (auxDef_3365 j)).coeff (Finsupp.single 0 (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).natDegree) = 1 := by
      rw [← coeff_finsupp_eq_of_mvpoly_lem_5 _ huni]
      exact h_step_16576.coeff_natDegree
    have hmem : Finsupp.single 0 (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).natDegree ∈ (aux_sym_3623 (auxDef_3365 j)).support := by
      rw [MvPolynomial.mem_support_iff, aux_sym_1538]
      exact one_ne_zero
    have hu1 : u ⟨auxDef_3365 j, ⟨_, hmem⟩⟩ = 1 := by
      have := hu _ (Or.inl (Or.inr ⟨j, ⟨_, hmem⟩, rfl, rfl⟩))
      simpa [sub_eq_zero] using this
    have h_step_7136 : ∀ m ∈ (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (auxDef_3365 j))).support, m 1 = 0 :=
      fun m hm => huni m (aeval_subset_of_mvpoly_lem aux_sym_3623 _ u hm)
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).natDegree
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      change (mvpolyPolyAevalDef_25 (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (auxDef_3365 j)))).coeff i = 0
      rw [coeff_finsupp_eq_of_mvpoly_lem_5 _ h_step_7136, coeff_aeval_mem_of_mvpoly_lem_4, dif_neg]
      intro hmi
      have h0 : (mvpolyPolyAevalDef_25 (aux_sym_3623 (auxDef_3365 j))).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [coeff_finsupp_eq_of_mvpoly_lem_5 _ huni] at h0
      exact (MvPolynomial.mem_support_iff.mp hmi) h0
    · change (mvpolyPolyAevalDef_25 (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (auxDef_3365 j)))).coeff _ = 1
      rw [coeff_finsupp_eq_of_mvpoly_lem_5 _ h_step_7136, coeff_aeval_mem_of_mvpoly_lem_4, dif_pos hmem]
      exact hu1
  · have hle : (map (aeval u).toRingHom (mvpolySumDef_39 aux_sym_3623 (.inl (j, .inl (.inr (.inr 0)))))).totalDegree ≤
        (aux_sym_3623 (.inl (j, .inl (.inr (.inr 0))))).totalDegree :=
      mvpoly_aeval_le_lem_3 aux_sym_3623 _ u
    have hlt := (hP j).2.2.2.1
    simp only at hlt ⊢
    omega
  · have aux_sym_6647 : map (aeval u).toRingHom
        (mvpolyPolyAevalDef_9 n c f (MvPolynomial (aux_sym_384 aux_sym_3623) ℤ) (fun s => mvpolySumDef_39 aux_sym_3623 (.inl (j, .inl s))) e -
          mvpolySumDef_39 aux_sym_3623 (.inr j) * mvpolySumDef_39 aux_sym_3623 (.inl (j, .inr e))) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inl (Or.inl ⟨j, e, m, rfl⟩))).trans ?_
      simp
    rw [map_sub, sub_eq_zero, eq_of_mvpoly_poly_lem_40, map_mul] at aux_sym_6647
    rw [aux_sym_6647]
    exact dvd_mul_right _ _


theorem exists_of_mvpoly_complex_lem_5 {σ : Type} [Fintype σ] (I : Set (MvPolynomial σ ℤ)) (u : σ → ℂ)
    (hu : AuxNs434 I u) : ∃ w : σ → AlgebraicClosure ℚ, AuxNs434 I w := by
  let J : Ideal (MvPolynomial σ ℚ) := Ideal.span (map (algebraMap ℤ ℚ) '' I)
  have aux_sym_5952 : J ≠ ⊤ := by
    intro aux_sym_5952
    have hle : J ≤ RingHom.ker (aeval (R := ℚ) u).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap]
      exact hu p hp
    have h1 : (1 : MvPolynomial σ ℚ) ∈ RingHom.ker (aeval (R := ℚ) u).toRingHom :=
      hle (aux_sym_5952 ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, h_step_6228⟩ := Ideal.exists_le_maximal J aux_sym_5952
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun p hp => ?_⟩
  have h_step_53116 : map (algebraMap ℤ ℚ) p ∈ M := h_step_6228 (Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [hx] at h_step_53116
  have h2 := h_step_53116 x rfl
  rwa [aeval_map_algebraMap] at h2

theorem mvpoly_le_lem_46 {k : Type} [Field k] {a b : MvPolynomial (Fin 2) k} (h : a ∣ b) (hb : b ≠ 0) :
    a.totalDegree ≤ b.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [totalDegree_mul_of_isDomain ha hc]; omega

theorem aux_sym_216 (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : aux_sym_388 n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (h_step_20187 : Ψ ≠ 0) (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (aux_sym_1700 n : ℤ))
    (Φ : Fin r → MvPolynomial (Fin 2) ℂ) (aux_sym_8200 : ∏ j, Φ j = map (Int.castRingHom ℂ) Ψ)
    (P : Fin r → auxDef_35 n → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, mvpolyPolyDef_22 n c f ℂ (Φ j) (fun _ => True) (P j)) :
    ∃ (σ : Type) (_ : Fintype σ) (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ aux_sym_4206 n ^ 4 ∧
      (∀ p ∈ I, AuxNs302 (aux_sym_4206 n ^ 4) ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) p) ∧
      (∃ u : σ → AlgebraicClosure ℚ, AuxNs434 I u) ∧
      ∀ (F : Type) [Field F] (u : σ → F), AuxNs434 I u →
        ∃ (Φ' : Fin r → MvPolynomial (Fin 2) F) (P' : Fin r → auxDef_35 n → MvPolynomial (Fin 2) F),
          ∏ j, Φ' j = map (Int.castRingHom F) Ψ ∧
          ∀ j, mvpolyPolyDef_22 n c f F (Φ' j) (fun q => q = 0 ∨ ∃ v, q = u v) (P' j) := by
  have hD : aux_sym_4206 n ≤ auxDef_2486 n := by
    have h1 : 1 ≤ aux_decl_113 n := by unfold aux_decl_113; omega
    unfold auxDef_2486; nlinarith
  have h_step_25156 : n ≤ aux_sym_4206 n := by
    unfold aux_sym_4206
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_step_45121 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h0
    apply h_step_20187
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h0, map_zero]
  have h_step_48488 : ∀ j, (Φ j).totalDegree ≤ auxDef_2486 n := by
    intro j
    have h1 : Φ j ∣ map (Int.castRingHom ℂ) Ψ :=
      aux_sym_8200 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := mvpoly_le_lem_46 h1 h_step_45121
    have h3 : (map (Int.castRingHom ℂ) Ψ).totalDegree ≤ Ψ.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have h4 := hΨ.1
    omega
  have h_step_26664 : ∀ j e, ∃ C, mvpolyPolyAevalDef_9 n c f ℂ (P j) e = Φ j * C ∧ C.totalDegree ≤ auxDef_2486 n := by
    intro j e
    obtain ⟨C, h1, h2⟩ := aux_sym_56 _ _ ((hP j).2.2.2.2 e)
    exact ⟨C, h1, h2.trans (mvpoly_le_of_poly_lem_5 n c f ℂ (P j) (fun s => ((hP j).1 s).1) hf1 hn e)⟩
  choose C aux_sym_9197 aux_sym_2752 using h_step_26664
  let aux_sym_3623 : AuxStruct302 n r → MvPolynomial (Fin 2) ℂ :=
    Sum.elim (fun x => Sum.elim (P x.1) (C x.1) x.2) Φ
  have aux_sym_8921 : ∀ t, (aux_sym_3623 t).totalDegree ≤ auxDef_2486 n := by
    rintro (⟨j, s | e⟩ | j)
    · exact (((hP j).1 s).1).trans hD
    · exact aux_sym_2752 j e
    · exact h_step_48488 j
  refine ⟨aux_sym_384 aux_sym_3623, inferInstance, mvpolyPolyComplexDef_45 n r Ψ c f aux_sym_3623, card_le_of_mvpoly_complex_lem_2 n r aux_sym_3623 aux_sym_8921 hn hr,
    mem_of_mvpoly_poly_lem_13 n r Ψ c f aux_sym_3623 aux_sym_8921 hn hr hΨ hc hf1 hf2,
    exists_of_mvpoly_complex_lem_5 _ (aux_decl_227 aux_sym_3623) (of_mvpoly_poly_lem_55 n r Ψ c f aux_sym_3623 hP aux_sym_9197 aux_sym_8200), fun F _ u hu => ?_⟩
  obtain ⟨h1, h2⟩ := aeval_prod_eq_zero_of_mvpoly_lem n r Ψ c f aux_sym_3623 hP F u hu
  exact ⟨_, _, h1, h2⟩


end AuxNs2999


theorem AuxNs2999 : auxDef_134 := by
  intro F _ _ n Ψ c s b x y hF G f hG hf h_step_5171
  have hn := AuxNs2999.le_of_mvpoly_lem_87 hF
  have h_step_20187 : Ψ ≠ 0 := by
    intro h0
    have hirr := hF.aux_sym_4779
    rw [h0, map_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨r, hr, Φ, aux_sym_8200, h_step_35614⟩ := h_step_5171
  have hA : ∀ j, ∃ P, AuxNs2999.mvpolyPolyDef_22 n c f ℂ (Φ j) (fun _ => True) P :=
    fun j => AuxNs2999.exists_of_mvpoly_poly_lem n c f ℂ (Φ j) _ (h_step_35614 j)
  choose P hP using hA
  obtain ⟨σ, hσ, I, hcard, aux_sym_2965, hz, h_step_14939⟩ :=
    AuxNs2999.aux_sym_216 n r Ψ c f hn hr hF.size.1 hF.size.2 h_step_20187 hf.2.1 hf.2.2 Φ aux_sym_8200 P hP
  obtain ⟨E, aux_sym_4735, aux_sym_2947, u, ⟨aux_sym_8921, hdisc⟩, hu, hh⟩ :=
    hG (aux_sym_4206 n ^ 4) ((aux_sym_4206 n ^ 4 : ℕ) : ℝ) σ I hcard (by positivity) aux_sym_2965 hz
  obtain ⟨Φ', P', h_step_38865, hP'⟩ := h_step_14939 E u hu
  refine ⟨E, aux_sym_4735, aux_sym_2947, ⟨?_, ?_⟩, r, hr, Φ', h_step_38865, fun j =>
    AuxNs2999.of_mvpoly_poly_lem_47 n c f E (Φ' j) _ (P' j) (AuxNs2999.aux_lem_14344 (hP' j) ?_)⟩
  · unfold aux_sym_8643; exact aux_sym_8921.trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine hdisc.trans (le_of_eq ?_); unfold aux_sym_8643; push_cast; ring
  · rintro q (rfl | ⟨v, rfl⟩)
    · rw [logHeight₁_zero]; positivity
    · exact (hh v).trans (le_of_eq (by unfold aux_sym_8643; push_cast; ring))


end aux_sym_5167.aux_sym_6426.Field
