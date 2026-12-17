module

public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Polynomial.PolyMatrixPrimeEq2
public import Proofs.Matrix.MatrixDetPrimeEq4

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial
open scoped ENNReal

variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_matrix_lem_197 (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.matrixEnnrealNnrealDef_2 ℓ P S' ≤ A.matrixEnnrealNnrealDef_2 ℓ P S := by
  classical
  have aux_sym_5181 : S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ P) ⊥ = ⊥ := by
    have hb : A.aux_sym_2528 ℓ (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ P) ⊥) = ⊥ := by
      rw [aux_sym_279.of_matrix_lem_71 ℓ P S]
      exact aux_sym_4249.AuxNs2181.eq_of_matrix_lem_573 A ℓ hP (A.fld_288 ℓ S).1.1
    have hlg : aux_sym_3844.aux_sym_6360 (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ P) ⊥) = 0 := by
      rw [← (A.fld_288 ℓ _).2, hb]
      exact ((A.pl ℓ).T.aux_lem_25738 (ι := ι)).2
    by_contra aux_sym_8036
    have hlt := aux_sym_3844.aux_sym_4351 (bot_lt_iff_ne_bot.mpr aux_sym_8036)
    rw [aux_sym_3844.aux_eq_zero_lem_1398, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, aux_sym_5181, sup_bot_eq]
  have key : (A.aux_sym_2528 ℓ S).map P ⊓ A.aux_sym_2528 ℓ (S'.map (aux_sym_9362 ℚ P)) = (A.aux_sym_2528 ℓ S').map P := by
    rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, ← A.aux_sym_4424 ℓ P S (S'.map (aux_sym_9362 ℚ P)), AuxStruct26.Sub.aux_eq_lem_126, hS]
  have hm : A.aux_sym_2528 ℓ (S'.map (aux_sym_9362 ℚ P)) ≤ A.aux_sym_2528 ℓ (S.map (aux_sym_9362 ℚ P)) :=
    (A.aux_sym_2528 ℓ).monotone (AuxStruct26.Sub.aux_lem_91 _ h)
  have hle := AuxStruct318.aux_le_lem_8682 _ (A.aux_sym_2528 ℓ (S.map (aux_sym_9362 ℚ P))) ((A.aux_sym_2528 ℓ S).map P)
    (A.aux_sym_2528 ℓ (S'.map (aux_sym_9362 ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem ennreal_coeff_of_poly_lem_2 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (aux_sym_5952 : (J.map (aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ J) ((A.aux_sym_2528 ℓ J).map (polyMatrixCoeffDef_3 f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * aux_sym_3844.aux_sym_6360 J) :=
  Loc.AuxNs1430.ennreal_coeff_of_poly_lem ℓ aux_sym_5952 hf

theorem aux_le_lem_2913 (T : aux_sym_223) {I J : T.Sub ι} (hI : I ∈ T.C ι) (aux_sym_5952 : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.aux_sym_9569 e J) ≤ e * T.rel J (I ⊔ T.aux_sym_9569 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.aux_eq_lem_845 aux_sym_5952, sup_eq_right.mpr h]
    exact T.aux_sym_7315 le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J ≤ I ⊔ T.aux_sym_9569 (n : ℝ) J :=
      sup_le_sup_left (T.aux_sym_9837 (by linarith) aux_sym_5952) I
    have h_step_45966 : I ⊔ T.aux_sym_9569 (n : ℝ) J ≤ J := sup_le h (T.aux_sym_2354 _ (Nat.cast_nonneg n) J aux_sym_5952)
    rw [T.rel_add hle h_step_45966]
    have e1 : T.rel (I ⊔ T.aux_sym_9569 (n : ℝ) J) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J) =
        T.rel (T.aux_sym_9569 (n : ℝ) J) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.aux_sym_9569 (n : ℝ) J) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J)
      rw [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have h_step_38512 : T.aux_sym_9569 (n : ℝ) (I ⊔ T.aux_sym_9569 1 J) ≤ I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J := by
      rw [T.aux_eq_lem_4766 _ hI (T.aux_sym_7336 1 J aux_sym_5952), ← T.aux_lem_19528 _ _ aux_sym_5952]
      exact sup_le_sup_right (T.aux_sym_2354 _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.aux_sym_9569 (n : ℝ) J) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.aux_sym_9569 1 J) := by
      rw [e1, ← T.aux_eq_lem_9031 (n : ℝ) aux_sym_5952 (Sublattice.sup_mem hI (T.aux_sym_7336 1 J aux_sym_5952))]
      calc T.rel (T.aux_sym_9569 (n : ℝ) J) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J)
          ≤ T.rel (T.aux_sym_9569 (n : ℝ) J) (T.aux_sym_9569 (n : ℝ) (I ⊔ T.aux_sym_9569 1 J)) +
            T.rel (T.aux_sym_9569 (n : ℝ) (I ⊔ T.aux_sym_9569 1 J)) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J) := AuxStruct318.aux_le_lem_7259 _ _ _ _
        _ = T.rel (T.aux_sym_9569 (n : ℝ) J) (T.aux_sym_9569 (n : ℝ) (I ⊔ T.aux_sym_9569 1 J)) := by rw [T.aux_sym_7315 h_step_38512, add_zero]
    calc T.rel J (I ⊔ T.aux_sym_9569 (n : ℝ) J) + T.rel (I ⊔ T.aux_sym_9569 (n : ℝ) J) (I ⊔ T.aux_sym_9569 ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.aux_sym_9569 1 J) + T.rel J (I ⊔ T.aux_sym_9569 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.aux_sym_9569 1 J) := by ring

theorem ennreal_eq_lem_14 (T : aux_sym_223) {I J : T.Sub ι} (hI : T.AuxNs94 I) (aux_sym_5952 : T.AuxNs94 J) (h : I ≤ J) :
    T.rel J (I ⊔ T.aux_sym_9569 1 J) = ENNReal.ofReal (T.aux_sym_332 J - T.aux_sym_332 I) := by
  classical
  have hJ1 := aux_sym_5952.aux_eq_lem_9031 (t := 1) zero_le_one
  have hI1 := hI.aux_eq_lem_9031 (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have aux_sym_1264 := T.rel_add (le_sup_right : T.aux_sym_9569 1 J ≤ I ⊔ T.aux_sym_9569 1 J) (sup_le h (T.aux_sym_2354 1 zero_le_one J aux_sym_5952.1))
  have e2 : T.rel (I ⊔ T.aux_sym_9569 1 J) (T.aux_sym_9569 1 J) = T.rel I (T.aux_sym_9569 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.aux_sym_9569 1 J)
    rw [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] at e0
    rw [e0, ← T.fld_2898 I (T.aux_sym_9569 1 J)]
    congr 1
    rw [← aux_sym_5952.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at aux_sym_1264
  have hrk : 0 ≤ T.aux_sym_332 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, aux_sym_1264, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem ennreal_eq_lem (T : aux_sym_223) {I J : T.Sub ι} (hI : I ∈ T.C ι) (aux_sym_5952 : T.AuxNs94 J) (h : I ≤ J) :
    T.rel J (I ⊔ T.aux_sym_9569 1 J) = ENNReal.ofReal (T.aux_sym_332 J - T.aux_sym_332 I) := by
  classical
  have hJ1 := aux_sym_5952.aux_eq_lem_9031 (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have aux_sym_1264 := T.rel_add (le_sup_right : T.aux_sym_9569 1 J ≤ I ⊔ T.aux_sym_9569 1 J) (sup_le h (T.aux_sym_2354 1 zero_le_one J aux_sym_5952.1))
  have e2 : T.rel (I ⊔ T.aux_sym_9569 1 J) (T.aux_sym_9569 1 J) = T.rel I (T.aux_sym_9569 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.aux_sym_9569 1 J)
    rw [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] at e0
    rw [e0, ← T.fld_2898 I (T.aux_sym_9569 1 J), ← T.fld_2898 I (T.aux_sym_9569 1 (T.o.pow ι))]
    congr 1
    rw [← aux_sym_5952.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at aux_sym_1264
  have aux_sym_8036 : T.rel I (T.aux_sym_9569 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (aux_sym_1264.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.aux_sym_332 I) = T.rel I (T.aux_sym_9569 1 (T.o.pow ι)) := ENNReal.ofReal_toReal aux_sym_8036
  have h_step_24036 : 0 ≤ T.aux_sym_332 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ h_step_24036, aux_sym_1264, hrk, ENNReal.add_sub_cancel_right aux_sym_8036]

theorem poly_coeff_eq_zero_lem_6 {σ : Type} [Fintype σ] (aux_sym_4684 : σ → ℤ) (hd : ∀ s, aux_sym_4684 s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (aux_sym_4684 s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, aux_sym_4684 s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (aux_sym_4684 s)) ^ n s) ∣ q (Polynomial.C (aux_sym_4684 s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (aux_sym_4684 s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (aux_sym_4684 s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (aux_sym_4684 s)) ^ n s) ∣
      q (Polynomial.C (∏ s, aux_sym_4684 s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (aux_sym_4684 s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, aux_sym_4684 s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem eq_of_matrix_lem_835 (T : aux_sym_223) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) (B ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) := by
  classical
  have hKA : A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥ ≤ A' := inf_le_left
  have aux_sym_3024 : A' ⊓ (B ⊔ AuxStruct26.Sub.aux_sym_254 r ⊥) = B ⊔ (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← AuxStruct26.Sub.of_matrix_lem_4, sup_eq_left.mpr h, AuxStruct26.Sub.aux_eq_lem_126] at e0
    rw [e0, ← T.fld_2898 A' (B ⊔ AuxStruct26.Sub.aux_sym_254 r ⊥), aux_sym_3024]
  have h2 : T.rel (B ⊔ (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥)) B =
      T.rel (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) (B ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) B
    rw [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450, sup_comm] at e0
    rw [e0, ← T.fld_2898 (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) B, ← T.fld_2898 (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ AuxStruct26.Sub.aux_sym_254 r ⊥)) (sup_le h hKA), h1, h2]

end aux_sym_10207.aux_sym_4778
