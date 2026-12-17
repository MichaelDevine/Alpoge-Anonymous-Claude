module
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_223 aux_sym_10033 aux_sym_279

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := aux_sym_8762 (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := polyMatrixCoeffDef_3 X n n

theorem aux_eq_lem_10329 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [aux_sym_8762]
theorem poly_eq_lem_78 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    polyMatrixCoeffDef_3 (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [polyMatrixCoeffDef_3, ← pow_succ', coeff_X_pow]
theorem aux_eq_lem_6986 (u : ℤ) (e : ℕ) : aux_sym_9362 ℚ (ev u e) = aux_sym_8762 ((u : ℚ), 1) e := by
  ext k i
  simp [aux_sym_9362, aux_sym_8762]
theorem aux_eq_lem_5640 (n : ℕ) : aux_sym_9362 ℚ (shift n) = polyMatrixCoeffDef_3 X n n := by
  ext r i
  simp [aux_sym_9362, poly_eq_lem_78, apply_ite]
theorem aux_eq_lem_13288 (n e : ℕ) : aux_sym_9362 ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [aux_sym_9362, trunc, apply_ite]
private theorem sum_eq_lem_811 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem aux_lem_26017 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [aux_sym_8762] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem aux_lem_23605 (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert sum_eq_lem_811 u n i using 2
  · simp [aux_sym_8762]
  · simp [aux_sym_8762, Matrix.mul_apply, trunc]
theorem matrix_lem_46 (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert sum_eq_lem_811 u n (i + 1) using 1
  simp [aux_sym_8762, Matrix.mul_apply, poly_eq_lem_78, mul_sub, pow_succ, Matrix.intCast_apply]
theorem finset_le_of_matrix_lem {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).aux_sym_254 (matrixDef_26 R fun _ : Unit => j)).map c ≤ Z := by
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  have hsum : aux_sym_47 M.W c x = ∑ j, aux_sym_47 M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [aux_sym_9294, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => AuxStruct26.Sub.aux_iff_lem_16.1 (h j) (AuxStruct26.Sub.aux_sym_206.2
    ⟨_, AuxStruct26.Sub.aux_iff_lem_77.1 (AuxStruct26.Sub.iff_of_finset_lem_65.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem aux_le_lem_226 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (aux_sym_3244 fun j : Fin n => U (j + (i + 1))).map (polyMatrixCoeffDef_3 X n n) ≤
      aux_sym_3244 fun j : Fin n => U (j + i) := by
  rw [AuxStruct26.Sub.aux_iff_lem_969]
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_sym_10033.aux_iff_lem_857 _ _).2 fun j => ?_
  simp only [aux_sym_9294, poly_eq_lem_78, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (aux_sym_10033.aux_iff_lem_857 _ x).1 hx ⟨r, by omega⟩

variable {A : aux_sym_279} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem aux_eq_lem_13016 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem aux_le_lem_2621 (Γ : A.M.Sub (Fin e))
    (hlg : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev u e) Γ) = aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ)) ((A.aux_sym_2528 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ))) ≤
      n * A.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) Γ := by
  have hΓ := (A.fld_288 ℓ Γ).1
  have hI := A.fld_288 ℓ (aux_sym_4418 (ev u e) Γ)
  have h0 := A.fld_288 ℓ (aux_sym_4418 (ev 0 e) Γ)
  refine (aux_le_lem_157 hI.1.1 ((A.pl ℓ).T.matrix_fld_28 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [aux_eq_lem_14532 hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.aux_sym_6195 ℓ _ _) (A.aux_sym_6195 ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) hu (aux_lem_26017 u) hΓ.2.1) le_sup_right)
      (sup_le (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) hu (fun k i => dvd_sub_comm.1 (aux_lem_26017 u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact AuxStruct318.aux_le_lem_9646 _ _ le_sup_left
theorem aux_le_lem_1584 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (aux_sym_5952 : aux_sym_4418 (trunc ℤ n e) Γ ≤ H) :
    (A.aux_sym_2528 ℓ Γ).map (ev u e) ≤ (A.aux_sym_2528 ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) (pow_ne_zero n hu) (aux_lem_23605 u n)
    (A.fld_288 ℓ Γ).1.2.1
  rw [aux_eq_lem_13016, ← AuxStruct26.Sub.aux_eq_lem_195] at h
  exact h.trans (sup_le_sup_right (AuxStruct26.Sub.aux_lem_91 _
    ((A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone aux_sym_5952))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h_step_32601 : ∀ i : ℕ, (A.pl ℓ).T.aux_sym_9569 (i * padicValInt ℓ u) (A.aux_sym_2528 ℓ (U i)) ≤ 𝔫)
include mono top h_step_32601
theorem ennreal_le_lem_2 {H : A.M.Sub (Fin n)} (hN : aux_sym_4418 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 (M := A.M) (H ⊓ aux_sym_3244 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ aux_sym_3244 fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, aux_sym_10033.aux_eq_lem_13467]
  have h₀ : A.aux_sym_2528 ℓ (F 0) ≤ 𝔫.aux_sym_254 (ev u n) := by
    rw [← AuxStruct26.Sub.iff_of_matrix_lem_2]
    refine (AuxStruct26.Sub.aux_lem_91 _ ((A.aux_sym_2528 ℓ).monotone inf_le_right)).trans ?_
    rw [finset_lem_87]
    refine finset_le_of_matrix_lem _ _ fun j => ?_
    rw [aux_eq_lem_10329, A.aux_sym_3447 ℓ _ (A.fld_288 ℓ _).1.1 _ (pow_ne_zero _ hu), aux_eq_lem_13016]
    exact h_step_32601 j
  have aux_sym_5024 (i : ℕ) : (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ u) (A.aux_sym_2528 ℓ (F (i + 1))) ≤
      A.aux_sym_2528 ℓ (F i) ⊔ 𝔫.aux_sym_254 (ev u n) := by
    rw [← A.aux_sym_3447 ℓ _ (A.fld_288 ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (le_of_matrix_lem _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone ?_)
      rw [aux_eq_lem_5640]
      refine (AuxStruct26.Sub.le_of_matrix_lem_2 _ _ _).trans (inf_le_inf ?_ (aux_le_lem_226 U n i))
      simpa only [aux_sym_4418, aux_eq_lem_5640] using hN
    ·
      rw [← AuxStruct26.Sub.iff_of_matrix_lem_2, AuxStruct26.Sub.aux_eq_lem_195]
      refine (le_of_matrix_lem_61 (A.aux_lem_13515 ℓ) (pow_ne_zero n hu) (t' := 0)
        (matrix_lem_46 u) (A.fld_288 ℓ _).1.2.1).trans ?_
      rw [AuxStruct26.Sub.matrix_eq_lem_244, bot_sup_eq, aux_eq_lem_13016]
      simpa only [top, aux_sym_279.aux_eq_lem_9487] using h_step_32601 n
  have key := ennreal_le_lem_18 (H := fun i => A.aux_sym_2528 ℓ (F i)) (fun i => (A.fld_288 ℓ _).1)
    (fun i => (A.aux_sym_2528 ℓ).monotone (inf_le_inf_left H (aux_sym_10033.aux_le_lem_1151 fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) aux_sym_5024 n
  simp only [hFn, (A.fld_288 ℓ _).2] at key
  rwa [AuxStruct318.eq_of_matrix_lem_12]
theorem ennreal_le_lem_27 {Γ : A.M.Sub (Fin e)}
    (hlg : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev u e) Γ) = aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (aux_sym_5952 : aux_sym_4418 (trunc ℤ n e) Γ ≤ H) (hN : aux_sym_4418 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 (M := A.M) (H ⊓ aux_sym_3244 fun j : Fin n => U j)) ≤
      n * A.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 H) := by
  have hI := A.fld_288 ℓ (aux_sym_4418 (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ H).map (ev u n)) 𝔫 := by
    refine (AuxStruct318.aux_le_lem_5168 _ (sup_le ((aux_le_lem_1584 ℓ hu aux_sym_5952).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((aux_sym_223.aux_sym_4375 _ hI.1.1 aux_sym_223.aux_mem_lem_2553).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, AuxStruct318.aux_eq_lem_8750 _ (by simpa only [top, aux_sym_279.aux_eq_lem_9487] using h_step_32601 n)]
  refine le_trans ?_ (add_le_add (aux_le_lem_2621 ℓ hu Γ hlg n) (ennreal_le_lem_2 ℓ hu mono top h_step_32601 hN))
  rw [← add_assoc]
  gcongr
  exact (AuxStruct318.aux_le_lem_7259 _ _ _ _).trans (add_le_add le_rfl hrel)

end aux_sym_4249.AuxNs4651
