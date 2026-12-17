import Proofs.WittVector.WittMvpolySubmoduleMem18
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs4818
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem mvpoly_sum_le_of_finset_lem_5 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem mvpoly_le_lem_66 (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k :
      MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvpoly_le_lem_274 (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ
    K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;>
      simp

theorem mvpoly_aeval_le_lem_24 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous
    δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C
          M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1
            : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := AuxNs2845.mvpoly_eq_lem_134 h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have h_step_55918 : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂
          k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have aux_sym_6527 := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      h_step_55918] at aux_sym_6527
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * aux_sym_6527
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := mvpoly_le_lem_274 s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have aux_sym_7858 := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at aux_sym_7858
    have aux_sym_755 := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ
        K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_66 s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine mvpoly_sum_le_of_finset_lem_5 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_le_lem_66 s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G -
        1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem finset_sum_le_lem_102 (d aux_sym_6518 : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * aux_sym_6518 + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ auxDef_7034 d aux_sym_6518 G (n + 1) := by
  induction n with
  | zero => simp [auxDef_7034]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ auxDef_7034 d aux_sym_6518 G (n + 1) + aux_sym_6518 + (d - 1) * G (n + 2)
    omega

theorem aux_le_lem_6914 (d aux_sym_6518 : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    auxDef_7034 d aux_sym_6518 G (a + 1) ≤ auxDef_7034 d aux_sym_6518 G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ auxDef_7034 d aux_sym_6518 G (b + 1) + aux_sym_6518 + (d - 1) * G (b + 2)
    omega

theorem sum_le_lem_227 (d aux_sym_6518 : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (aux_sym_6518 + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ auxDef_7034 d aux_sym_6518 G (n +
        1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact finset_sum_le_lem_102 d aux_sym_6518 G n

section aux_sym_4531
variable {K : Type} [Field K] {d : ℕ}

def mvpolyAevalDef_34 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def mvpolyFinsetProdDef_11 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def mvpolyDef_193 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin
    d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then mvpolyAevalDef_34 h i else mvpolyFinsetProdDef_11 δ G i

def mvpolyProdDef_7 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, mvpolyDef_193 h δ G n i

theorem mvpoly_le_lem_43 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (mvpolyAevalDef_34 h i).totalDegree ≤ δ i := by
  have H : (mvpolyAevalDef_34 h i).IsHomogeneous (1 * δ i) := by
    unfold mvpolyAevalDef_34
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem mvpoly_prod_le_of_finset_lem_3 {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem mvpoly_le_lem_305 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (mvpolyFinsetProdDef_11 (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold mvpolyFinsetProdDef_11
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := mvpoly_prod_le_of_finset_lem_3 (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 :
        Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem mvpoly_le_lem_141 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ →
    ℕ) {aux_sym_6518 : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ aux_sym_6518) (n : ℕ) (i : Fin d) :
    (mvpolyDef_193 h δ G n i).totalDegree ≤ aux_sym_6518 + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) +
        2) else 0 := by
  unfold mvpolyDef_193
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (mvpoly_le_lem_43 h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (mvpoly_le_lem_305 δ G i).trans (by have := hδ i; omega)

theorem mvpoly_le_lem_289 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {aux_sym_6518
    : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ aux_sym_6518) {n : ℕ} (hn : n ≤ d) :
    (mvpolyProdDef_7 h δ G n).totalDegree ≤ auxDef_7034 d aux_sym_6518 G (n + 1) := by
  unfold mvpolyProdDef_7
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => mvpoly_le_lem_141 G hh hδ n i)).trans (sum_le_lem_227
        d aux_sym_6518 G hn)

theorem finset_prod_eq_of_mvpoly_lem_3 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j :
    ℕ} (hj : j < d) :
    mvpolyProdDef_7 h δ G j = mvpolyAevalDef_34 h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, mvpolyDef_193 h δ G j i ∧
    mvpolyProdDef_7 h δ G (j + 1) = mvpolyFinsetProdDef_11 δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, mvpolyDef_193 h δ G j i := by
  constructor
  · rw [mvpolyProdDef_7, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [mvpolyDef_193]
  · rw [mvpolyProdDef_7, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [mvpolyDef_193]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have aux_sym_8036 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [mvpolyDef_193]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def auxDef_2643 (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def mvpolyDef_352 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (auxDef_2643 a cc) (mvpolyProdDef_7 h δ G n)

theorem aeval_eq_of_mvpoly_lem_97 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (auxDef_2643 a cc) (mvpolyAevalDef_34 h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (auxDef_2643 a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [auxDef_2643]
  exact DFunLike.congr_fun this (h i)

theorem finset_prod_mem_lem_2 (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (auxDef_2643 a cc) (mvpolyFinsetProdDef_11 (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [mvpolyFinsetProdDef_11, auxDef_2643, map_prod]

theorem aeval_prod_eq_of_mvpoly_lem (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    mvpolyDef_352 a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold mvpolyDef_352 mvpolyProdDef_7
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
      rw [mvpolyDef_193, if_pos (Nat.zero_le _), aeval_eq_of_mvpoly_lem_97]

theorem prod_eq_of_mvpoly_lem (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, mvpolyDef_352 a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have aux_sym_3753 : P 1 := ⟨0, by simp⟩
  have aux_sym_5406 : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have aux_sym_8200 : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul aux_sym_3753 fun i _ => hX i
  show P (mvpolyDef_352 a cc h δ G d)
  unfold mvpolyDef_352 mvpolyProdDef_7
  rw [map_prod]
  refine Finset.prod_induction _ P hmul aux_sym_3753 fun i _ => ?_
  rw [mvpolyDef_193, if_neg (not_le.2 i.isLt), finset_prod_mem_lem_2]
  exact hmul _ _ (aux_sym_5406 _ _ (hX i)) (aux_sym_5406 _ _ (aux_sym_8200 _))

theorem mvpoly_prod_le_lem_4 (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G :
    ℕ → ℕ) (M : K)
    {aux_sym_6518 : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ aux_sym_6518) {j : ℕ} (hj : j < d) :
    ∃ A B aux_sym_2428 : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ auxDef_7034 d aux_sym_6518 G (j + 1) + (G (j + 2) + aux_sym_6518) ∧
      aux_sym_2428.totalDegree ≤ auxDef_7034 d aux_sym_6518 G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + aux_sym_6518) ∧
      C (M ^ G (j + 2)) * mvpolyDef_352 a cc h δ G (j + 1) = mvpolyDef_352 a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * aux_sym_2428 := by
  obtain ⟨hF, aux_sym_2568⟩ := finset_prod_eq_of_mvpoly_lem_3 h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with aux_sym_8999
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := mvpoly_aeval_le_lem_24 (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, mvpolyDef_193 h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j +
      2) with hC'
  have aux_sym_4071 : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j
      + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (auxDef_2643 a cc) (mvpolyFinsetProdDef_11 (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    finset_prod_mem_lem_2 a cc δ G i0
  have aux_sym_8526 : C (M ^ G (j + 2)) * mvpolyDef_352 a cc h δ G (j + 1) = mvpolyDef_352 a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (auxDef_2643 a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (auxDef_2643 a cc) R * C'
          * Q₃) := by
    unfold mvpolyDef_352
    rw [aux_sym_2568, hF, map_mul, map_mul, hM, aeval_eq_of_mvpoly_lem_97]
    linear_combination (rename (auxDef_2643 a cc) R * C') * hE + (rename (auxDef_2643 a cc) R *
        Q₂) * aux_sym_4071
  have h_step_29834 : R.totalDegree ≤ auxDef_7034 d aux_sym_6518 G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      mvpoly_le_lem_141 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (sum_le_lem_227 d aux_sym_6518 G
          hj.le)
  have h_step_43472 := (totalDegree_rename_le (auxDef_2643 a cc) R).trans h_step_29834
  have h_step_50987 : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := mvpoly_prod_le_of_finset_lem_3 (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (auxDef_2643 a cc) R * Q₂, rename (auxDef_2643 a cc) R * C' * Q₃, ?_,
      ?_, ?_, aux_sym_8526⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (auxDef_2643 a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (auxDef_2643 a cc) R) C'
    omega

end aux_sym_4531

theorem prod_mem_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype
    ι] [Fintype κ]
    [DecidableEq ι] {d m k aux_sym_2730 aux_sym_6518 kY : ℕ} {r : aux_sym_3628 p (κ × Fin d) (AuxStruct4 K fun _ : ι × Fin d => m + 1)}
    {aux_sym_734 : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : AuxStruct4 K fun _ : ι × Fin d => m + 1} {h_step_23110 : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d
        → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → aux_sym_734 j = cc ∧ g j = G (j + 1) ∧
      h_step_23110 + max (τ a) (τ cc) * auxDef_7034 d aux_sym_6518 G (j + 1) ≤ γ j)
    (h_step_3248 : kY + 4 * (auxDef_7034 d aux_sym_6518 G (d + 1) + G (d + 1) + aux_sym_6518 + 2) ≤ aux_sym_2730) (hk : 2 * aux_sym_2730 ≤ k)
    (hrel : ∀ i, aux_sym_2528 p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ aux_sym_8787 p K (m +
        1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ aux_sym_6518)
    (h_step_40752 : Y ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (h_step_34694 : Y ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) h_step_23110)
    (aux_sym_2568 : Y * aux_sym_2528 p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submodulePrimeProdDef_2 p K d m k r aux_sym_734 τ γ g 1 ⊔ aux_sym_8787 p K (m + 1) k r) * submoduleDef_45 p (fun _ : ι × Fin d => m +
          1) K 1 aux_sym_2730) :
    ∃ e : Fin d → ℕ, Y * aux_sym_2528 p _ K (∏ i, X (cc, i) ^ e i) ∈ submodulePrimeProdDef_2 p K d m k r aux_sym_734 τ γ g (d +
        1) := by
  obtain ⟨e, he⟩ := prod_eq_of_mvpoly_lem (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have h_step_54988 : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have h_step_55390 : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (auxDef_2643 a cc v) ≤ max (τ
      a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [auxDef_2643]
    · first | exact le_max_right _ _ | simp [auxDef_2643]
  have aux_sym_8921 : ∀ n, 1 ≤ n → n ≤ d →
      Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G n) ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G n) ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K (fun x => τ
          x.1) (γ n) := by
    intro n h1 hn
    have hdn := mvpoly_le_lem_289 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := aux_le_lem_6914 d aux_sym_6518 G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := mem_of_mvpoly_lem_97 (p := p) (m := m) (mvpolyDef_352 a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine aux_sym_3449 (aux_sym_3570 h_step_40752 hb) ?_
      exact_mod_cast (show kY + auxDef_7034 d aux_sym_6518 G (d + 1) ≤ k by omega)
    · have hb := mvpoly_mem_lem_38 (p := p) (m := m) (ω := fun x : ι × Fin d => τ
        x.1) h_step_54988 (auxDef_2643 a cc) h_step_55390 (mvpolyProdDef_7 h δ G n)
      refine aux_sym_3449 (aux_sym_3570 h_step_34694 hb) (le_trans ?_ hγ)
      have hc : ((mvpolyProdDef_7 h δ G n).totalDegree : ℝ) ≤ auxDef_7034 d aux_sym_6518 G (n + 1) := by
          exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc h_step_54988]
  refine mem_of_submodule_lem_62 (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K (X (aux_sym_734 j, i))) ^ g j)
    (aux_sym_2730 := aux_sym_2730) (fun n => Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G n)) hd hk ?_ ?_ aux_sym_8921
  · show Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G 0) ∈ _
    rw [aeval_prod_eq_of_mvpoly_lem]
    exact aux_sym_2568
  · intro j hj _
    obtain ⟨h_step_16521, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, aux_sym_2428, dA, h_step_10505, aux_sym_9486, aux_sym_8526⟩ := mvpoly_prod_le_lem_4 a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ auxDef_7034 d aux_sym_6518 G (j + 2) := by
      show _ ≤ auxDef_7034 d aux_sym_6518 G (j + 1) + aux_sym_6518 + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ auxDef_7034 d aux_sym_6518 G (d + 1) :=
      hA1.trans (aux_le_lem_6914 d aux_sym_6518 G (show j + 1 ≤ d by omega))
    have h_step_4186 : auxDef_7034 d aux_sym_6518 G (j + 1) ≤ auxDef_7034 d aux_sym_6518 G (d + 1) := aux_le_lem_6914 d aux_sym_6518 G hj.le
    have hG : G (j + 2) ≤ auxDef_7034 d aux_sym_6518 G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ aux_sym_2730 →
        aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K f ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K 1 (aux_sym_2730 : ℝ) :=
      fun f N hf hN => mem_of_mvpoly_lem_97 f (hf.trans hN)
    have h_step_5484 : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ aux_sym_2730 →
        Y * aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K f ∈ submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K 1 (aux_sym_2730 :
            ℝ) :=
      fun f N hf hN => aux_sym_3449 (aux_sym_3570 h_step_40752 (mem_of_mvpoly_lem_97 f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K (X (aux_sym_734 (j + 1), i))) ^ g (j +
            1)} ⊔ aux_sym_8787 p K (m + 1) k r ⊔
        Submodule.span K {Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G j)}) * submoduleDef_45 p (fun _ : ι × Fin d => m
            + 1) K 1 (aux_sym_2730 : ℝ)
    rw [h_step_16521, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have h_step_36098 := congrArg (aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K) aux_sym_8526
    simp only [map_add, map_mul, map_pow, map_prod, aux_lem_7092] at h_step_36098
    have key : (M₀ ^ G (j + 2)) • (Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G (j + 1))) =
        Y * aux_sym_2528 p _ K (mvpolyDef_352 a cc h δ G j) * aux_sym_2528 p _ K A +
        (∏ i, aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * aux_sym_2528 p _ K B) +
        aux_sym_2528 p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * aux_sym_2528 p _ K aux_sym_2428) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * h_step_36098
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (h_step_5484 B _ h_step_10505 (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (h_step_5484 aux_sym_2428 _ aux_sym_9486 (by omega))

end aux_sym_4781.AuxNs4098.AuxNs4818

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249

theorem aux_lem_15534 : mvpolyPrimeAevalDef_8 := by
  intro p _ ι κ _ _ _ d m k aux_sym_2730 aux_sym_6518 kY r aux_sym_734 τ γ g G a cc s₀ t₀ M₀ Y h_step_23110 h δ hd _ hM hτ hst h_step_3248 hk
      hrel hh h_step_40752 h_step_34694 aux_sym_2568
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  have hM' : ((M₀ : ℤ) : aux_sym_1256.aux_sym_7932 p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff
      (aux_sym_1256.aux_sym_7932 p) p M₀).1 e)
  exact AuxNs4818.prod_mem_of_mvpoly_prime_lem hd hM' hτ hst h_step_3248 hk hrel hh h_step_40752 h_step_34694 aux_sym_2568

end aux_sym_4781.AuxNs4098
