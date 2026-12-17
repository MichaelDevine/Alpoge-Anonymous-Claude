import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs3249

section Basic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_lem_18880 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem of_alg_hom_lem_215 {t : L} {N : ℕ} (hN : 0 < N) (c : k) (h : t ^ N = algebraMap k L c) :
    IsAlgebraic k t :=
  IsAlgebraic.of_pow hN (h ▸ isAlgebraic_algebraMap c)

theorem alg_hom_lem_191 (c : k) {x : L} (h : IsAlgebraic k x) :
    IsAlgebraic k (algebraMap k L c * x) :=
  isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap.mul (isAlgebraic_iff_isIntegral.mp h))

theorem of_alg_hom_lem_156 {a : Fin 4 → L} {N : ℕ} (hN : 0 < N) (w : L)
    (h : ∀ i, ∃ c : k, a i ^ N = algebraMap k L c * w) : ¬ AuxNs2755 k a := by
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  obtain ⟨ci, hi⟩ := h i
  obtain ⟨aux_sym_4629, hcj⟩ := h j
  have aux_sym_8036 : algebraMap k L aux_sym_4629 * w ≠ 0 := hcj ▸ pow_ne_zero N hj
  have hw : w ≠ 0 := right_ne_zero_of_mul aux_sym_8036
  refine of_alg_hom_lem_215 hN (ci / aux_sym_4629) ?_
  rw [div_pow, hi, hcj, map_div₀, mul_div_mul_right _ _ hw]

theorem of_alg_hom_lem_18 {a b : Fin 4 → L}
    (h : ∀ i, ∃ (i' : Fin 4) (κ : k), a i = algebraMap k L κ * b i') (ha : AuxNs2755 k a) :
    AuxNs2755 k b := by
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨i', h_step_49163, hi⟩ := h i
  obtain ⟨j', h_step_24951, hj⟩ := h j
  refine ⟨i', j', fun hb => hij ?_⟩
  rw [hi, hj, mul_div_mul_comm, ← map_div₀]
  exact alg_hom_lem_191 _ hb

theorem aux_lem_11398 {a : Fin 4 → L} (σ : Equiv.Perm (Fin 4)) (ha : AuxNs2755 k a) :
    AuxNs2755 k (a ∘ σ) := by
  obtain ⟨i, j, hij⟩ := ha
  exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem aux_iff_lem_1772 (a : Fin 4 → L) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → k) :
    x ∈ aux_decl_194 k a ↔ x ∘ σ ∈ aux_decl_194 k (a ∘ σ) := by
  unfold aux_decl_194
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx n G hG h_step_16401
    have h1 := hx n (MvPolynomial.rename σ G) hG.rename_isHomogeneous
      (by rw [MvPolynomial.aeval_rename]; exact h_step_16401)
    rwa [MvPolynomial.eval_rename] at h1
  · intro hx n G hG h_step_16401
    have aux_sym_10896 : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
    have ex : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
    have h1 := hx n (MvPolynomial.rename σ.symm G) hG.rename_isHomogeneous (by
      rw [MvPolynomial.aeval_rename, aux_sym_10896]; exact h_step_16401)
    rwa [MvPolynomial.eval_rename, ex] at h1

theorem eq_of_ring_hom_lem_140 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    auxDef_523 (f ∘ u) = f (auxDef_523 u) := by
  simp only [auxDef_523, aux_sym_3862, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

end Basic

theorem of_sum_lem_24 (hP : auxDef_883) (h_step_21241 : sumDef_72) {k L : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L)
    (hc : AuxNs699 k L) (hg : aux_sym_2928 k L ≤ 1) (hm : AuxNs2755 k a) (hs : ∑ i, a i ^ N = 0)
    (h0 : a 0 = 0) : False := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have aux_sym_6804 : 0 < N := by omega
  have hz : (0 : L) ^ N = 0 := zero_pow aux_sym_6804.ne'
  rw [Fin.sum_univ_four, h0, hz, zero_add] at hs
  have K : ∀ (w : L) (c1 c2 aux_sym_10146 : k), a 1 ^ N = algebraMap k L c1 * w →
      a 2 ^ N = algebraMap k L c2 * w → a 3 ^ N = algebraMap k L aux_sym_10146 * w → False :=
    fun w c1 c2 aux_sym_10146 e1 e2 aux_sym_7858 => of_alg_hom_lem_156 aux_sym_6804 w
      (aux_lem_18880 ⟨0, by simp [h0, hz]⟩ ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨aux_sym_10146, aux_sym_7858⟩) hm
  by_cases h1 : a 1 = 0
  · exact K (a 2 ^ N) 0 1 (-1) (by simp [h1, hz]) (by simp)
      (by simp only [map_neg, map_one]; rw [h1, hz] at hs; linear_combination hs)
  by_cases h2 : a 2 = 0
  · exact K (a 1 ^ N) 1 0 (-1) (by simp) (by simp [h2, hz])
      (by simp only [map_neg, map_one]; rw [h2, hz] at hs; linear_combination hs)
  by_cases h3 : a 3 = 0
  · exact K (a 1 ^ N) 1 (-1) 0 (by simp)
      (by simp only [map_neg, map_one]; rw [h3, hz] at hs; linear_combination hs)
      (by simp [h3, hz])
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) aux_sym_6804
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) aux_sym_6804
  have h_step_22640 : ρ ≠ 0 := by rintro rfl; simp [zero_pow aux_sym_6804.ne'] at hρ
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → L,
      b = ![algebraMap k L ρ * a 1, algebraMap k L σ * a 1, a 2, a 3] := ⟨_, rfl⟩
  have aux_sym_3389 : b 0 = algebraMap k L ρ * a 1 := by simp [hb]
  have aux_sym_8407 : b 1 = algebraMap k L σ * a 1 := by simp [hb]
  have aux_sym_6691 : b 2 = a 2 := by simp [hb]
  have aux_sym_5404 : b 3 = a 3 := by simp [hb]
  have e0 : b 0 ^ N = 2 * a 1 ^ N := by rw [aux_sym_3389, mul_pow, ← map_pow, hρ, map_ofNat]
  have e1 : b 1 ^ N = -a 1 ^ N := by rw [aux_sym_8407, mul_pow, ← map_pow, hσ, map_neg, map_one]; ring
  have p1 : a 1 ^ N ≠ 0 := pow_ne_zero _ h1
  have K' : ∀ c2 aux_sym_10146 : k, a 2 ^ N = algebraMap k L c2 * a 1 ^ N →
      a 3 ^ N = algebraMap k L aux_sym_10146 * a 1 ^ N → False :=
    fun c2 aux_sym_10146 e2 aux_sym_7858 => K (a 1 ^ N) 1 c2 aux_sym_10146 (by simp) e2 aux_sym_7858
  have hmb : AuxNs2755 k b := by
    refine of_alg_hom_lem_18 (a := a) (aux_lem_18880 ⟨0, 0, by simp [h0]⟩ ⟨0, ρ⁻¹, ?_⟩
      ⟨2, 1, by simp [aux_sym_6691]⟩ ⟨3, 1, by simp [aux_sym_5404]⟩) hm
    rw [aux_sym_3389, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h_step_22640, map_one, one_mul]
  have lt : ∀ i j : Fin 4, i < j → b i ^ N + b j ^ N ≠ 0 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, e0, e1, aux_sym_6691, aux_sym_5404] at hc
    · exact p1 (by linear_combination hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hc)
        (by simp only [map_one]; linear_combination hs - hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hs - hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
        (by simp only [map_one]; linear_combination hc)
    · exact p1 (by linear_combination hs - hc)
  have hpr : auxDef_210 fun i => b i ^ N := by
    refine ⟨?_, fun i => pow_ne_zero _ ?_, fun i j hij => ?_⟩
    · simp only [Fin.sum_univ_four, e0, e1, aux_sym_6691, aux_sym_5404]; linear_combination hs
    · refine aux_lem_18880 (P := fun i => b i ≠ 0) ?_ ?_ ?_ ?_ i
      · rw [aux_sym_3389]; exact mul_ne_zero ((algebraMap k L).injective.ne h_step_22640 |>.trans_eq (map_zero _))
          h1
      · rw [aux_sym_8407]; refine mul_ne_zero ?_ h1
        rw [ne_eq, map_eq_zero]; rintro rfl; simp [zero_pow aux_sym_6804.ne'] at hσ
      · rwa [aux_sym_6691]
      · rwa [aux_sym_5404]
    · rcases lt_or_gt_of_ne hij with h | h
      · exact lt i j h
      · rw [add_comm]; exact lt j i h
  have h_step_19103 := hP k L N b hN hc hg hmb hpr
  have aux_sym_6778 := (h_step_21241 k L N b hN hc hg hmb hpr.1 h_step_19103).2 0 1 (by decide)
  apply aux_sym_6778
  rw [aux_sym_3389, aux_sym_8407, mul_div_mul_right _ _ h1, ← map_div₀]
  exact isAlgebraic_algebraMap _


theorem aux_sym_177 {k L : Type} [Field k] [Field L] [Algebra k L] (hc : AuxNs699 k L) {N : ℕ}
    (hN : 0 < N) {u v : L} (aux_sym_6589 : v ≠ 0) (h : u ^ N + v ^ N = 0) :
    ∃ ζ : k, ζ ^ N = -1 ∧ u = ζ • v := by
  have ht : (u / v) ^ N = algebraMap k L (-1) := by
    rw [div_pow, map_neg, map_one, div_eq_iff (pow_ne_zero _ aux_sym_6589)]; linear_combination h
  obtain ⟨ζ, hζ⟩ := hc.2 _ (of_alg_hom_lem_215 hN (-1) ht)
  refine ⟨ζ, (algebraMap k L).injective ?_, ?_⟩
  · rw [map_pow, hζ, ht]
  · rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ aux_sym_6589]

theorem aux_eq_zero_lem_2083 : (∀ j, aux_sym_71 j 0 = 0) ∧ aux_sym_71 0 1 = 1 ∧ aux_sym_71 1 1 = 2 ∧
    aux_sym_71 2 1 = 3 := by
  decide

theorem aux_sym_60 (hP : auxDef_883) (h_step_21241 : sumDef_72) (h_step_51027 : sumDef_122) (h_step_51424 : AuxNs285)
    (h_step_15425 : auxDef_4126) (h_step_34479 : auxDef_13996) {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L) (hc : AuxNs699 k L)
    (hg : aux_sym_2928 k L ≤ 1) (hm : AuxNs2755 k a) (hs : ∑ i, a i ^ N = 0) :
    aux_decl_194 k a ∈ (if N = 8 then aux_sym_51 k N ∪ auxDef_556 k else aux_sym_51 k N) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have aux_sym_6804 : 0 < N := by omega
  have hnz : ∀ i, a i ≠ 0 := by
    intro m hm0
    exact of_sum_lem_24 hP h_step_21241 hN (a ∘ Equiv.swap 0 m) hc hg (aux_lem_11398 _ hm)
      ((Equiv.sum_comp (Equiv.swap 0 m) (fun i => a i ^ N)).trans hs) (by simp [hm0])
  have line : ∀ j : Fin 3, (a ∘ aux_sym_71 j) 0 ^ N + (a ∘ aux_sym_71 j) 1 ^ N = 0 →
      aux_decl_194 k a ∈ aux_sym_51 k N := by
    intro j aux_sym_3145
    have hsj : ∑ i, (a ∘ aux_sym_71 j) i ^ N = 0 :=
      (Equiv.sum_comp (aux_sym_71 j) (fun i => a i ^ N)).trans hs
    rw [Fin.sum_univ_four] at hsj
    obtain ⟨ζ, hζ, e0⟩ := aux_sym_177 hc aux_sym_6804 (hnz _) aux_sym_3145
    have h23 : (a ∘ aux_sym_71 j) 2 ^ N + (a ∘ aux_sym_71 j) 3 ^ N = 0 := by
      linear_combination hsj - aux_sym_3145
    obtain ⟨η, hη, e2⟩ := aux_sym_177 hc aux_sym_6804 (hnz _) h23
    have hcone := h_step_15425 k L ζ η (a ∘ aux_sym_71 j) (aux_lem_11398 _ hm) ⟨e0, e2⟩
    exact ⟨j, ζ, η, hζ, hη, Set.ext fun x =>
      (aux_iff_lem_1772 a (aux_sym_71 j) x).trans (Set.ext_iff.mp hcone (x ∘ aux_sym_71 j))⟩
  by_cases hpr : auxDef_210 fun i => a i ^ N
  · have h_step_19103 := hP k L N a hN hc hg hm hpr
    obtain ⟨rfl, -⟩ := h_step_21241 k L N a hN hc hg hm hs h_step_19103
    have hY := h_step_51027 (AlgebraicClosure L) (fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8))
      (by have := congrArg (algebraMap L (AlgebraicClosure L)) hs; rwa [map_sum, map_zero] at this)
      (by
        obtain ⟨j, hj⟩ := h_step_19103
        exact ⟨j, (eq_of_ring_hom_lem_140 (algebraMap L (AlgebraicClosure L))
          ((fun i => a i ^ 8) ∘ aux_sym_71 j)).trans (by rw [hj, map_zero])⟩)
    obtain ⟨j, δ, β, γ, hδ, hβ, hγ, hq⟩ := h_step_51424 k L a hY
    have hcone := h_step_34479 k L δ β γ (a ∘ aux_sym_71 j) hδ hβ hγ (aux_lem_11398 _ hm) hq
    simp only [↓reduceIte]
    exact Or.inr ⟨j, δ, β, γ, hδ, hβ, hγ, Set.ext fun x =>
      (aux_iff_lem_1772 a (aux_sym_71 j) x).trans (Set.ext_iff.mp hcone (x ∘ aux_sym_71 j))⟩
  · have key : ∃ j : Fin 3, (a ∘ aux_sym_71 j) 0 ^ N + (a ∘ aux_sym_71 j) 1 ^ N = 0 := by
      by_contra aux_sym_8036
      rw [not_exists] at aux_sym_8036
      obtain ⟨q0, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_eq_zero_lem_2083
      have aux_sym_1305 : a 0 ^ N + a 1 ^ N ≠ 0 := by simpa [q0, aux_sym_1323] using aux_sym_8036 0
      have f1 : a 0 ^ N + a 2 ^ N ≠ 0 := by simpa [q0, aux_sym_1492] using aux_sym_8036 1
      have f2 : a 0 ^ N + a 3 ^ N ≠ 0 := by simpa [q0, aux_sym_4257] using aux_sym_8036 2
      have h_step_6837 := hs
      rw [Fin.sum_univ_four] at h_step_6837
      refine hpr ⟨hs, fun i => pow_ne_zero _ (hnz i), fun i j hij hc => ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
        first
        | exact aux_sym_1305 (by linear_combination hc)
        | exact aux_sym_1305 (by linear_combination h_step_6837 - hc)
        | exact f1 (by linear_combination hc)
        | exact f1 (by linear_combination h_step_6837 - hc)
        | exact f2 (by linear_combination hc)
        | exact f2 (by linear_combination h_step_6837 - hc)
    obtain ⟨j, hj⟩ := key
    split_ifs
    · exact Or.inl (line j hj)
    · exact line j hj

theorem aux_lem_8707 {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → L) (hc : AuxNs699 k L) (hg : aux_sym_2928 k L ≤ 1)
    (hm : AuxNs2755 k b) (hs : ∑ i, b i ^ N = 0) (S : Set (Fin 4 → k)) (hS : aux_decl_194 k b = S) :
    {x | x ∘ σ ∈ S} ∈ sumDef_28 k N := by
  have e : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  refine ⟨L, inferInstance, inferInstance, b ∘ σ.symm, hc, hg, aux_lem_11398 _ hm,
    (Equiv.sum_comp σ.symm (fun i => b i ^ N)).trans hs, ?_⟩
  ext x
  show x ∘ σ ∈ S ↔ x ∈ aux_decl_194 k (b ∘ σ.symm)
  rw [aux_iff_lem_1772 (b ∘ σ.symm) σ x, e, hS]

theorem aux_sym_9525 (h_step_15425 : auxDef_4126) (h_step_34479 : auxDef_13996) (hQP : sumDef_213) {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {N : ℕ} {C : Set (Fin 4 → k)}
    (hC : C ∈ (if N = 8 then aux_sym_51 k N ∪ auxDef_556 k else aux_sym_51 k N)) : C ∈ sumDef_28 k N := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (4 : k) (by norm_num : 0 < 8)
  obtain ⟨L, _, _, b, hc, hg, hm, -, -⟩ := hQP k δ β β hδ hβ hβ
  have h_step_39849 : C ∈ aux_sym_51 k N → C ∈ sumDef_28 k N := by
    rintro ⟨j, ζ, η, hζ, hη, rfl⟩
    obtain ⟨i, i', ht⟩ := hm
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L,
        y = ![ζ • (b i / b i'), b i / b i', η • (1 : L), 1] := ⟨_, rfl⟩
    have h_step_28654 : AuxNs2755 k y := ⟨1, 3, by simpa [hy] using ht⟩
    have hsy : ∑ i, y i ^ N = 0 := by
      simp [hy, Fin.sum_univ_four, smul_pow, hζ, hη]
    have hcone := h_step_15425 k L ζ η y h_step_28654 (by simp [auxDef_2049, hy])
    exact aux_lem_8707 (aux_sym_71 j) y hc hg.le h_step_28654 hsy _ hcone
  split_ifs at hC with h_step_21241
  · subst h_step_21241
    rcases hC with hC | ⟨j, δ', β', γ', aux_sym_5513, hβ', hγ', rfl⟩
    · exact h_step_39849 hC
    · obtain ⟨L', _, _, b', hc', hg', hm', hq', hs'⟩ := hQP k δ' β' γ' aux_sym_5513 hβ' hγ'
      exact aux_lem_8707 (aux_sym_71 j) b' hc' hg'.le hm' hs' _
        (h_step_34479 k L' δ' β' γ' b' aux_sym_5513 hβ' hγ' hm' hq')
  · exact h_step_39849 hC

end AuxNs3249

theorem AuxNs3249 : auxDef_6699 := by
  intro hP h_step_21241 h_step_51027 h_step_51424 h_step_15425 h_step_34479 hQP k _ _ _ N hN
  ext C
  constructor
  · rintro ⟨L, _, _, a, hc, hg, hm, hs, rfl⟩
    exact AuxNs3249.aux_sym_60 hP h_step_21241 h_step_51027 h_step_51424 h_step_15425 h_step_34479 hN a hc hg hm hs
  · exact AuxNs3249.aux_sym_9525 h_step_15425 h_step_34479 hQP

end aux_sym_5167.AuxNs2095
