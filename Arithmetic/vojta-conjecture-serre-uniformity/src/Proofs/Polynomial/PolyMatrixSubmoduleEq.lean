module

public import Proofs.Measure.MeasureMatrixDetEq3
public import Proofs.Matrix.MatrixEnnrealNnrealLe

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_223 aux_sym_10033 aux_sym_279

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := aux_sym_8762 (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := polyMatrixCoeffDef_3 X n n

theorem aux_eq_lem_10329 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [aux_sym_8762]
theorem poly_eq_lem_78 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    polyMatrixCoeffDef_3 (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [polyMatrixCoeffDef_3, ← pow_succ', coeff_X_pow]
theorem aux_eq_lem_6986 (u : ℤ) (e : ℕ) : aux_sym_9362 ℚ (ev u e) = aux_sym_8762 ((u : ℚ), 1) e := by
  ext k i
  simp [aux_sym_8762]
theorem aux_eq_lem_5640 (n : ℕ) : aux_sym_9362 ℚ (shift n) = polyMatrixCoeffDef_3 X n n := by
  ext r i
  simp [poly_eq_lem_78]
theorem aux_eq_lem_13288 (n e : ℕ) : aux_sym_9362 ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem aux_lem_26017 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [aux_eq_lem_10329, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem sum_lem_117 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem aux_lem_23605 (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, aux_eq_lem_10329, trunc] using sum_lem_117 u n i
theorem matrix_lem_46 (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := sum_lem_117 u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, aux_eq_lem_10329, poly_eq_lem_78, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem finset_le_of_matrix_lem {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).aux_sym_254 (matrixDef_26 R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : aux_sym_47 M.W c x = ∑ j, aux_sym_47 M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [aux_sym_9294]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hx j hj), rfl⟩

theorem aux_le_lem_226 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (aux_sym_3244 fun j : Fin n => U (j + (i + 1))).map (polyMatrixCoeffDef_3 X n n) ≤ aux_sym_3244 fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun r => ?_
  have e : (fun _ : Unit => aux_sym_47 M.W (polyMatrixCoeffDef_3 (X : K[X]) n n) x r) =
      ∑ j, polyMatrixCoeffDef_3 (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [aux_sym_9294]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [poly_eq_lem_78]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (aux_iff_lem_857 _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : aux_sym_279} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem aux_eq_lem_13016 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem aux_le_lem_2621 (Γ : A.M.Sub (Fin e)) (hlg : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev u e) Γ) = aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ)) ((A.aux_sym_2528 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ))) ≤ n * A.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) Γ := by
  have hΓ := (A.fld_288 ℓ Γ).1
  refine (aux_le_lem_157 (A.fld_288 ℓ _).1.1 ((A.pl ℓ).T.matrix_fld_28 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [aux_eq_lem_14532 (A.fld_288 ℓ _).1 (A.fld_288 ℓ (aux_sym_4418 (ev 0 e) Γ)).1
    (by rw [(A.fld_288 ℓ _).2, (A.fld_288 ℓ _).2, hlg]) (A.aux_sym_6195 ℓ _ Γ) (A.aux_sym_6195 ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) hu (aux_lem_26017 u) hΓ.2.1) le_sup_right)
      (sup_le (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) hu (fun k i => dvd_sub_comm.1 (aux_lem_26017 u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.aux_le_lem_9646 _ le_sup_left

theorem aux_le_lem_1584 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (aux_sym_5952 : aux_sym_4418 (trunc ℤ n e) Γ ≤ H) :
    (A.aux_sym_2528 ℓ Γ).map (ev u e) ≤ (A.aux_sym_2528 ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← aux_eq_lem_13016]
  refine (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) (pow_ne_zero n hu) (aux_lem_23605 u n) (A.fld_288 ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.aux_eq_lem_195]
  exact aux_lem_91 _ ((A.aux_sym_6195 ℓ _ Γ).trans ((A.aux_sym_2528 ℓ).mono aux_sym_5952))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h_step_32601 : ∀ i : ℕ, (A.pl ℓ).T.aux_sym_9569 (i * padicValInt ℓ u) (A.aux_sym_2528 ℓ (U i)) ≤ 𝔫)
include mono top h_step_32601

theorem ennreal_le_lem_2 {H : A.M.Sub (Fin n)} (hN : aux_sym_4418 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 (M := A.M) (H ⊓ aux_sym_3244 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ aux_sym_3244 fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, aux_eq_lem_13467, inf_top_eq]
  have low : (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [aux_eq_lem_13016, ← aux_eq_lem_9487, ← top]
    exact h_step_32601 n
  have h := ennreal_le_lem_18 (H := fun i => A.aux_sym_2528 ℓ (F i)) (Z := 𝔫.aux_sym_254 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.fld_288 ℓ _).1)
    (fun i => (A.aux_sym_2528 ℓ).mono (inf_le_inf_left H (aux_le_lem_1151 fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.fld_288 ℓ _).2, (A.fld_288 ℓ _).2, last, ← AuxStruct318.eq_of_matrix_lem_12] at h
  ·
    refine ((A.aux_sym_2528 ℓ).mono inf_le_right).trans (iff_of_matrix_lem_7.1 ?_)
    rw [finset_lem_87]
    refine finset_le_of_matrix_lem _ _ fun j => ?_
    rw [aux_eq_lem_10329, A.aux_sym_3447 ℓ _ (A.fld_288 ℓ _).1.1 _ (pow_ne_zero _ hu), aux_eq_lem_13016]
    exact h_step_32601 j
  ·
    have pure := (A.fld_288 ℓ (F (i + 1))).1
    rw [← A.aux_sym_3447 ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (le_of_matrix_lem _ _ _).trans (sup_le_sup ((A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).mono ?_)) (iff_of_matrix_lem_7.1 ?_))
    · refine (le_of_matrix_lem_2 _ _ _).trans (inf_le_inf hN ?_)
      rw [aux_eq_lem_5640]
      exact aux_le_lem_226 U n i
    · rw [Sub.aux_eq_lem_195]
      refine (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) (pow_ne_zero n hu) (matrix_lem_46 u) pure.2.1).trans ?_
      rwa [matrix_eq_lem_244, bot_sup_eq]

theorem ennreal_le_lem_27 {Γ : A.M.Sub (Fin e)} (hlg : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev u e) Γ) = aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (aux_sym_5952 : aux_sym_4418 (trunc ℤ n e) Γ ≤ H) (hN : aux_sym_4418 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 (M := A.M) (H ⊓ aux_sym_3244 fun j : Fin n => U j)) ≤
      n * A.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 H) := by
  have low : (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← aux_eq_lem_9487, ← top]
    exact h_step_32601 n
  have pure := (A.fld_288 ℓ (aux_sym_4418 (ev u e) Γ)).1
  have mid : (A.aux_sym_2528 ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ)) ≤
      (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.aux_sym_2528 ℓ H).map (ev u n) :=
    sup_le ((aux_le_lem_1584 ℓ hu aux_sym_5952).trans_eq (sup_comm _ _))
      (((aux_sym_4375 _ pure.1 aux_mem_lem_2553).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.aux_le_lem_5168 mid 𝔫
  rw [AuxStruct318.aux_eq_lem_8750 _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.aux_le_lem_7259 _ _ 𝔫).trans (add_le_add (aux_le_lem_2621 ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (ennreal_le_lem_2 ℓ hu mono top h_step_32601 hN)

end aux_sym_4249.AuxNs4651
