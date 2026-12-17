module
public import Proofs.Derivation.DerivationMvpolyPolyDefs
public import Proofs.Valuation.ValuationDerivationMvpoly

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial

namespace AuxNs732

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def aux_sym_270 (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma sum_lt_of_finset_lem_4 {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma aux_lem_263 {F G : MvPolynomial (Fin c) Ω} (hF : aux_sym_270 O F) (hG : aux_sym_270 O G) :
    aux_sym_270 O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma aux_lem_269 {F G : MvPolynomial (Fin c) Ω} (hF : aux_sym_270 O F) (hG : aux_sym_270 O G) :
    aux_sym_270 O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma aux_lem_312 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, aux_sym_270 O (F i)) : aux_sym_270 O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact sum_lt_of_finset_lem_4 O _ _ fun i hi => h i hi α

private lemma aux_lem_353 {F G : MvPolynomial (Fin c) Ω} (hF : aux_sym_270 O F) (hG : Integral O G) :
    aux_sym_270 O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine sum_lt_of_finset_lem_4 O _ _ fun x _ => ?_
  rw [mul_comm]
  exact aux_lt_lem_1337 O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma aux_sym_221 (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma aux_lem_1340 (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : aux_sym_270 O (mvpolySumDef_36 b₀ b) := by
  classical
  refine aux_lem_263 O (fun α => ?_) (aux_lem_312 O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine aux_lt_lem_1337 O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma local_ring_eq_zero_of_mvpoly_lem (G : MvPolynomial (Fin c) O) (h : aux_sym_270 O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (local_ring_iff_lem_11 O _).1 this

end Small

private lemma coeff_lem_17 {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma sum_aux_4 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (h_step_19246 : Fin n → O) (aux_sym_5987 aux_sym_5380 : Fin n → Fin c → O) (aux_sym_4419 : Fin c → O)
    (h_step_34467 : map (IsLocalRing.residue O) (∑ l, mvpolySumDef_36 0 (fun j => aux_sym_5987 l j * aux_sym_5380 l j) *
      ∏ k ∈ Finset.univ.erase l, mvpolySumDef_36 (h_step_19246 k) (aux_sym_5987 k)) = 0)
    (hκ : O.valuation (aux_sym_4419 j₀ : Ω) = 1)
    (h_step_50624 : ∀ l ∈ S, h_step_19246 l = 1 ∧ ∀ j, O.valuation ((aux_sym_5987 l j : Ω) - aux_sym_4419 j) < 1)
    (hTm : ∀ l ∉ S, (h_step_19246 l = 1 ∧ ¬ ∀ j, O.valuation ((aux_sym_5987 l j : Ω) - aux_sym_4419 j) < 1) ∨
      (O.valuation (h_step_19246 l : Ω) < 1 ∧ ∃ j, aux_sym_5987 l j = -1)) :
    O.valuation (∑ l ∈ S, (aux_sym_5380 l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← local_ring_iff_lem_11]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (aux_sym_4419 j₀) ≠ 0 := fun h => by
    have h1 := (local_ring_iff_lem_11 O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (mvpolySumDef_36 (h_step_19246 l) (aux_sym_5987 l)) =
      mvpolySumDef_36 1 (fun j => IsLocalRing.residue O (aux_sym_4419 j)) := fun l hl => by
    rw [aux_eq_lem_1133, (h_step_50624 l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((h_step_50624 l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (mvpolySumDef_36 (h_step_19246 l) (aux_sym_5987 l)) = mvpolySumDef_36 b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (aux_sym_4419 j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (h_step_19246 l), fun j => IsLocalRing.residue O (aux_sym_5987 l j), aux_eq_lem_1133 _ _ _,
      fun aux_sym_3246 => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, aux_sym_9735, h2⟩
    · refine h2 fun j => ?_
      have h3 := aux_sym_3246 j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := aux_sym_3246 aux_sym_9735
      rw [(local_ring_iff_lem_11 O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, mvpolySumDef_36 0 (fun j => IsLocalRing.residue O (aux_sym_5987 l j * aux_sym_5380 l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (mvpolySumDef_36 (h_step_19246 k) (aux_sym_5987 k)) = 0 := by
    rw [← h_step_34467, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, aux_eq_lem_1133, map_zero]
  have key := sum_eq_zero_of_mvpoly_finset_lem (fun l => map (IsLocalRing.residue O) (mvpolySumDef_36 (h_step_19246 l) (aux_sym_5987 l)))
    (fun l j => IsLocalRing.residue O (aux_sym_5987 l j * aux_sym_5380 l j)) S _ j₀ hκ' hS' hT' hsum
  have aux_sym_4918 : IsLocalRing.residue O (aux_sym_4419 j₀) * IsLocalRing.residue O (∑ l ∈ S, aux_sym_5380 l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((h_step_50624 l hl).2 j₀)]
  have h := (local_ring_iff_lem_11 O _).2 ((mul_eq_zero.1 aux_sym_4918).resolve_left hκ')
  rwa [show ((∑ l ∈ S, aux_sym_5380 l j₀ : O) : Ω) = ∑ l ∈ S, (aux_sym_5380 l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : AuxNs175 O N)
  (D : Derivation ℚ Ω Ω)

private lemma sum_lt_of_mvpoly_finset_lem {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (h_step_42453 : ∀ α, 𝒲.aux_sym_7087 D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => aux_ne_zero_lem_1141 𝒲 (hr j).1
  have h_step_50125 : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (aux_eq_lem_6363 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have h_step_42409 : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have h_step_370 : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (aux_eq_lem_13205 𝒲 ((hp l j).resolve_left h).1 (h_step_50125 j)).1
  have h_step_36126 : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have h_step_45050 : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (h_step_36126 l hl j).le
    simpa using O.add_mem _ _ h1 (h_step_42409 j)
  have aux_sym_6910 : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨aux_sym_9735, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l aux_sym_9735) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have aux_sym_8036 : q l aux_sym_9735 ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l aux_sym_9735 ≠ 0 := fun h0 => aux_sym_8036 (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l aux_sym_9735) := lt_trans zero_lt_one hgt
      refine ⟨q l aux_sym_9735, h_step_370 l aux_sym_9735 hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, aux_sym_9735, mul_inv_cancel₀ aux_sym_8036⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam h_step_5403 h_step_597 h_step_41335 h_step_32984 h_step_42996 using aux_sym_6910
  have h_step_41741 : ∀ l, lam l ≠ 0 := fun l => aux_ne_zero_lem_1141 𝒲 (h_step_5403 l)
  have h_step_25914 : ∀ l ∈ S, lam l = 1 := fun l hl => h_step_32984 l (h_step_45050 l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have h_step_15612 : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨aux_sym_1749, h_step_51704⟩ : ∃ aux_sym_1749 : Fin n → Fin c → Ω, aux_sym_1749 = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have h_step_50448 : ∀ l j, aux_sym_1749 l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [h_step_51704]
  have h_step_13153 : ∀ l j, aux_sym_1749 l j ∈ O := fun l j => by rw [h_step_50448]; exact O.neg_mem _ (h_step_41335 l j)
  let aux_sym_9554 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvpolySumDef_36 ⟨(lam l)⁻¹, h_step_597 l⟩ (fun j => ⟨aux_sym_1749 l j, h_step_13153 l j⟩)
  let aux_sym_9386 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvpolySumDef_36 0 (fun j => ⟨aux_sym_1749 l j, h_step_13153 l j⟩ * ⟨a l j, h_step_15612 l j⟩)
  have h_step_12353 : ∀ l, map O.subtype (aux_sym_9554 l) = mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l) := fun l => by
    simp only [aux_sym_9554, aux_eq_lem_1133]; rfl
  have h_step_13260 : ∀ l, map O.subtype (aux_sym_9386 l) = mvpolySumDef_36 0 (fun j => aux_sym_1749 l j * a l j) := fun l => by
    simp only [aux_sym_9386, aux_eq_lem_1133, map_zero, map_mul]; rfl
  have h_step_18010 : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k)) := fun s => by
    have : ∏ k ∈ s, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k) = map O.subtype (∏ k ∈ s, aux_sym_9554 k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (h_step_12353 k).symm
    rw [this]; exact aux_sym_221 O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, aux_sym_270 O (aux_decl_96 D ρ (mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) +
      C (κ l) * mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l) -
      mvpolySumDef_36 0 (fun j => aux_sym_1749 l j * a l j)) := by
    intro l
    rw [eq_of_derivation_lem_444, aux_lem_981]
    refine aux_lem_1340 O _ _ ?_ fun j => ?_
    · have h_step_27632 := aux_eq_lem_6363 𝒲 (h_step_5403 l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-auxDef_7970 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [aux_eq_lem_11198 𝒲 (h_step_5403 l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [h_step_41741 l]
        ring
      rw [e]
      refine lt_of_local_ring_lem 𝒲 (h_step_597 l) h_step_27632.1 _ ?_
      rw [map_neg, h_step_27632.2]
      rfl
    · by_cases h0 : p l j = 0
      · have aux_sym_989 : aux_sym_1749 l j = 0 := by rw [h_step_50448, hqv, h0]; simp
        simp [aux_sym_989]
      · have h_step_27425 := ((hp l j).resolve_left h0).1
        have h1 := aux_eq_lem_13205 𝒲 h_step_27425 (aux_eq_lem_6363 𝒲 (hr j).1).1
        have h2 := aux_eq_lem_13205 𝒲 h1.1 (aux_eq_lem_6363 𝒲 (h_step_5403 l)).1
        have h3 := aux_eq_lem_13205 𝒲 (aux_eq_zero_lem_62 𝒲).1 h2.1
        have hbe : aux_sym_1749 l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [h_step_50448, hqv]; ring
        have h_step_37044 : aux_sym_1749 l j ∈ 𝒲.H ∧
            localRingDef_3 𝒲 (aux_sym_1749 l j) =
              localRingDef_3 𝒲 (p l j) - localRingDef_3 𝒲 (r j) - localRingDef_3 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (aux_eq_zero_lem_62 𝒲).2, (aux_eq_lem_6363 𝒲 (hr j).1).2,
            (aux_eq_lem_6363 𝒲 (h_step_5403 l)).2]
          ring
        have e : D (aux_sym_1749 l j) + ρ j * aux_sym_1749 l j + κ l * aux_sym_1749 l j - aux_sym_1749 l j * a l j =
            aux_sym_1749 l j * ((auxDef_7970 𝒲 (p l j) - auxDef_7970 𝒲 (r j) - auxDef_7970 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [aux_eq_lem_11198 𝒲 h_step_27425, aux_eq_lem_11198 𝒲 (hr j).1, aux_eq_lem_11198 𝒲 (h_step_5403 l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, h_step_41741 l]
          ring
        rw [e]
        refine lt_of_local_ring_lem 𝒲 (h_step_13153 l j) h_step_37044.1 _ ?_
        rw [map_sub, map_sub, h_step_37044.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have h_step_26607 : ∀ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, mvpolySumDef_36, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, h_step_50448, hqv, map_neg]
    ring
  have hQ : ∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => h_step_26607 l
  have hB : aux_sym_270 O (aux_decl_96 D ρ (∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) +
      C (∑ l, κ l) * ∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) := by
    intro α
    have h_step_29086 := h_step_18010 Finset.univ α
    have hcoeff : (∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, coeff_lem_17]
    rw [coeff_add', coeff_eq_lem_10, coeff_C_mul, hcoeff]
    rw [hcoeff] at h_step_29086
    have hnα := h_step_42453 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, h_step_531⟩
    · rw [he]; simp
    have hu := sum_prod_eq_of_finset_lem_15 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (aux_eq_lem_6363 𝒲 (h_step_5403 l)).1
    have hs := sum_prod_eq_of_finset_lem_15 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (aux_eq_lem_9328 𝒲 (h_step_50125 j) _).1
    have aux_sym_7598 := aux_eq_lem_13205 𝒲 hs.1 heH
    have hc := aux_eq_lem_13205 𝒲 hu.1 aux_sym_7598.1
    have hu0 := aux_ne_zero_lem_1141 𝒲 hu.1
    have hs0 := aux_ne_zero_lem_1141 𝒲 hs.1
    have he0 := aux_ne_zero_lem_1141 𝒲 heH
    have hc0 := aux_ne_zero_lem_1141 𝒲 hc.1
    have h_step_32482 : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [sum_prod_eq_of_finset_lem_11 D _ _ fun l _ => inv_ne_zero (h_step_41741 l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => aux_eq_lem_7247 D (h_step_41741 l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [sum_prod_eq_of_finset_lem_11 D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aux_eq_lem_6416 D (inv_ne_zero (hr0 j)), aux_eq_lem_7247 D (hr0 j)]
      ring
    have h_step_3241 := aux_eq_lem_310 D hu0 (mul_ne_zero hs0 he0)
    rw [aux_eq_lem_310 D hs0 he0, h_step_32482, hDs] at h_step_3241
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have h_step_21046 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← h_step_3241]; field_simp
    have hwt : sumDef_205 ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [sumDef_205, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let aux_sym_2406 : O := auxDef_7970 𝒲 (P.coeff α) - ∑ j, (α j : O) * auxDef_7970 𝒲 (r j) - ∑ l, auxDef_7970 𝒲 (lam l)
    have h_step_7433 : (aux_sym_2406 : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [aux_sym_2406]
      push_cast
      rw [aux_eq_lem_11198 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_11198 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => aux_eq_lem_11198 𝒲 (h_step_5403 l)
    have e : D cc + sumDef_205 ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * aux_sym_2406 := by
      rw [h_step_21046, hwt, hκs, h_step_7433]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (aux_lt_lem_1337 O ((O.valuation_le_one_iff _).2 h_step_29086) h_step_531) ?_
    refine lt_of_local_ring_lem 𝒲 h_step_29086 hc.1 aux_sym_2406 ?_
    rw [hc.2, aux_sym_7598.2, hu.2, hs.2]
    simp only [aux_sym_2406, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, localRingDef_3 𝒲 (lam l)⁻¹ = -∑ l, localRingDef_3 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (aux_eq_lem_6363 𝒲 (h_step_5403 l)).2
    have h2 : ∑ j, localRingDef_3 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * localRingDef_3 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(aux_eq_lem_9328 𝒲 (h_step_50125 j) _).2, (aux_eq_lem_6363 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [localRingDef_3]
    ring
  have hF : aux_sym_270 O (∑ l, mvpolySumDef_36 0 (fun j => aux_sym_1749 l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k)) := by
    have h_step_55471 := sum_prod_eq_of_derivation_lem_3 D ρ Finset.univ (fun l => mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l))
    have h_step_52052 : C (∑ l, κ l) * ∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l) =
        ∑ l, (C (κ l) * mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) *
        ∏ k ∈ Finset.univ.erase l, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k))
          (Finset.mem_univ l)]
    have e : ∑ l, mvpolySumDef_36 0 (fun j => aux_sym_1749 l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k) =
        (aux_decl_96 D ρ (∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) + C (∑ l, κ l) * ∏ l, mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) -
        ∑ l, (aux_decl_96 D ρ (mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l)) + C (κ l) * mvpolySumDef_36 (lam l)⁻¹ (aux_sym_1749 l) -
          mvpolySumDef_36 0 (fun j => aux_sym_1749 l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k) := by
      rw [h_step_55471, h_step_52052, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact aux_lem_269 O hB (aux_lem_312 O _ _ fun l _ => aux_lem_353 O (hA l) (h_step_18010 _))
  have h_step_34467 : map (IsLocalRing.residue O) (∑ l, aux_sym_9386 l * ∏ k ∈ Finset.univ.erase l, aux_sym_9554 k) = 0 := by
    refine local_ring_eq_zero_of_mvpoly_lem O _ ?_
    have : map O.subtype (∑ l, aux_sym_9386 l * ∏ k ∈ Finset.univ.erase l, aux_sym_9554 k) =
        ∑ l, mvpolySumDef_36 0 (fun j => aux_sym_1749 l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, mvpolySumDef_36 (lam k)⁻¹ (aux_sym_1749 k) := by
      simp only [map_sum, map_mul, map_prod, h_step_12353, h_step_13260]
    rw [this]
    exact hF
  have hfin := sum_aux_4 S j₀ (fun l => ⟨(lam l)⁻¹, h_step_597 l⟩) (fun l j => ⟨aux_sym_1749 l j, h_step_13153 l j⟩)
    (fun l j => ⟨a l j, h_step_15612 l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (h_step_42409 j)⟩) h_step_34467 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := h_step_36126 l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [h_step_25914 l hl]), fun j => ?_⟩
    change O.valuation (aux_sym_1749 l j - -(q i j)) < 1
    rw [h_step_50448, h_step_25914 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact h_step_36126 l hl j
  · intro l hl
    rcases h_step_42996 l with h1 | ⟨aux_sym_4595, aux_sym_9735, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun aux_sym_3246 => hl ((hS l).2 fun j => ?_)⟩
      have h2 := aux_sym_3246 j
      change O.valuation (aux_sym_1749 l j - -(q i j)) < 1 at h2
      rw [h_step_50448, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨aux_sym_4595, aux_sym_9735, Subtype.ext (by change aux_sym_1749 l aux_sym_9735 = -1; rw [h_step_50448, hjm])⟩

end Main

end AuxNs732

open AuxNs732 in
theorem aux_sym_5954 : AuxNs732 := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi h_step_42453
  exact sum_lt_of_mvpoly_finset_lem 𝒲 D p r i j₀ _ hp hr hi h_step_42453 fun l => by simp

end aux_sym_5167.V.AuxNs1303
