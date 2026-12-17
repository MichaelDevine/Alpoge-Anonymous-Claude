module
public import Proofs.Polynomial.PolyMatrixEnnreal2
public import Proofs.Polynomial.PolyEnnrealNnrealEq
public import Proofs.Measure.MeasurePolySubmoduleLe
public import Proofs.Polynomial.PolyMatrixSubmoduleLe2
public import Proofs.Polynomial.PolyMatrixFinset9

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_10033.AuxNs777 aux_sym_4249.aux_sym_10033.AuxNs1519

section Helpers

variable {K : Type} [Field K]

theorem aux_ne_zero_lem_759 {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • aux_sym_283 (aux_sym_177 x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [aux_sym_177, aux_sym_283]
  · refine ⟨x, hx, ?_⟩
    simp only [aux_sym_177, hx, ite_false, aux_sym_283, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem coeff_eval_eq_of_poly_lem_7 {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (aux_sym_8762 (aux_sym_283 s) e * aux_sym_3327 f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, aux_sym_8762, aux_sym_3327]
  induction s using OnePoint.rec with
  | infty =>
    simp only [aux_sym_283, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [aux_sym_283, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem aux_eq_lem_256 {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [aux_eq_lem_12521, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem eq_of_matrix_lem_270 {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : AuxStruct26.Sub.aux_sym_254 T (⊥ : M.Sub κ) = ⊥ := by
  have aux_sym_5181 : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) aux_sym_5181
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply AuxStruct26.Sub.ext
  intro x
  simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (aux_sym_47 M.W (LinearMap.toMatrix' g)) hx
    rwa [← aux_sym_10662, hL, aux_sym_324, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem poly_le_lem_161 (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * aux_sym_6382 F G + (n - 1 - i) * aux_sym_6382 F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem poly_le_lem_73 {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ aux_sym_6382 F G * (n - 1) := by
  refine (poly_le_lem_161 n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem eval_ne_zero_lem_3 (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem coeff_ne_zero_lem_2 (hδ : 1 ≤ aux_sym_6382 F G) : (F.coeff (aux_sym_6382 F G), G.coeff (aux_sym_6382 F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (aux_sym_6382 F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (aux_sym_6382 F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : aux_sym_6382 F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : aux_sym_6382 F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem coeff_eval_ne_zero_of_poly_lem (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (aux_sym_6382 F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (aux_sym_6382 F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      aux_sym_8762 (aux_sym_283 s) e * polyMatrixCoeffDef_3 u (aux_sym_6382 F G * (n - 1) + 1) e * polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n =
        c • aux_sym_8762 (aux_sym_283 (polyCoeffEvalDef_11 F G s)) n := by
  have hS : polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n =
      aux_sym_3327 (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (aux_sym_6382 F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, eq_of_poly_lem_270 u (fun i => Nat.lt_succ_of_le (poly_le_lem_73 i.2)) e]
  have aux_sym_8921 : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := poly_le_lem_73 (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, aux_sym_2202⟩ := aux_ne_zero_lem_759 (coeff_ne_zero_lem_2 hδ)
    refine ⟨u.coeff (e - (aux_sym_6382 F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : polyCoeffEvalDef_11 F G OnePoint.infty = aux_sym_177 (F.coeff (aux_sym_6382 F G)) (G.coeff (aux_sym_6382 F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have aux_sym_10077 := congrArg (fun p => aux_sym_8762 p n () i) aux_sym_2202
    simp only [aux_eq_lem_6647, Matrix.smul_apply, smul_eq_mul] at aux_sym_10077
    rw [coeff_eval_eq_of_poly_lem_7 _ aux_sym_8921, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * aux_sym_6382 F G + (n - 1 - i) * aux_sym_6382 F G = aux_sym_6382 F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (aux_sym_6382 F G * (n - 1) + 1)) + ((i : ℕ) * aux_sym_6382 F G + (n - 1 - i) * aux_sym_6382 F G) := by
      rw [hsum]
      omega
    have h_step_43943 : G.natDegree ≤ aux_sym_6382 F G := le_max_right _ _
    have h_step_55963 : F.natDegree ≤ aux_sym_6382 F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (poly_le_lem_161 n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ h_step_43943) (natDegree_pow_le_of_le _ h_step_55963),
      coeff_pow_of_natDegree_le h_step_43943, coeff_pow_of_natDegree_le h_step_55963]
    have h_step_39262 : G.coeff (aux_sym_6382 F G) ^ (i : ℕ) * F.coeff (aux_sym_6382 F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * aux_sym_8762 (aux_sym_283 (aux_sym_177 (F.coeff (aux_sym_6382 F G)) (G.coeff (aux_sym_6382 F G)))) n () i := aux_sym_10077
    rw [h_step_39262]
    ring
  | coe a =>
    obtain ⟨w, hw, aux_sym_2202⟩ := aux_ne_zero_lem_759 (eval_ne_zero_lem_3 hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : polyCoeffEvalDef_11 F G (a : OnePoint K) = aux_sym_177 (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have aux_sym_10077 := congrArg (fun p => aux_sym_8762 p n () i) aux_sym_2202
    simp only [aux_eq_lem_6647, Matrix.smul_apply, smul_eq_mul] at aux_sym_10077
    rw [coeff_eval_eq_of_poly_lem_7 _ aux_sym_8921, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have h_step_39262 : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * aux_sym_8762 (aux_sym_283 (aux_sym_177 (F.eval a) (G.eval a))) n () i := aux_sym_10077
    rw [eval_mul, eval_mul, eval_pow, eval_pow, h_step_39262]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {F G : K[X]}

theorem aux_le_lem_8791 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (𝔟 : AuxNs4727 M) (s : OnePoint K)
    (e : ℕ) : (polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b e).map (aux_sym_8762 (aux_sym_283 s) e) ≤ 𝔟.aux_sym_347 (aux_sym_283 (polyCoeffEvalDef_11 F G s)) := by
  unfold polyISupDef_2
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun n => ?_
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun u => ?_
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := coeff_eval_ne_zero_of_poly_lem hFG hδ s hu
  rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, AuxStruct26.Sub.matrix_eq_lem_244]
    exact bot_le
  · rw [aux_eq_lem_256 hc0]
    exact le_iSup (fun m => (𝔟.b m).map (aux_sym_8762 (aux_sym_283 (polyCoeffEvalDef_11 F G s)) m)) n

theorem aux_le_lem_3581 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (𝔟 : AuxNs4727 M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (aux_sym_8762 (aux_sym_283 (polyCoeffEvalDef_11 F G s)) n) ≤
      (polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b (aux_sym_6382 F G * (n - 1) + 1)).map
        (aux_sym_8762 (aux_sym_283 s) (aux_sym_6382 F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (aux_sym_6382 F G * (n - 1) + 1) ≤ aux_sym_6382 F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := coeff_eval_ne_zero_of_poly_lem hFG hδ s hu
  have h_step_39290 : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n)).map (polyMatrixCoeffDef_3 1 (aux_sym_6382 F G * (n - 1) + 1)
      (aux_sym_6382 F G * (n - 1) + 1)) ≤ polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b (aux_sym_6382 F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (AuxStruct26.Sub.aux_lem_91 _ hmem)
  rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, hc, aux_eq_lem_256 h_step_39290]

theorem eq_zero_of_matrix_lem_39 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) {n e : ℕ} (he : aux_sym_6382 F G * n ≤ e)
    (c : Fin n × Fin (aux_sym_6382 F G) → K)
    (hc : Matrix.mulVec (aux_sym_3327 (fun p : Fin n × Fin (aux_sym_6382 F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have aux_sym_8921 : ∀ p : Fin n × Fin (aux_sym_6382 F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := poly_le_lem_73 (F := F) (G := G) p.1.2
    have h2 : aux_sym_6382 F G * (n - 1) + aux_sym_6382 F G = aux_sym_6382 F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have aux_sym_8159 : ∑ r : Fin (aux_sym_6382 F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (aux_sym_6382 F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (aux_sym_6382 F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, aux_sym_3327] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := aux_sym_8921 p; omega), zero_mul]
  have h := eq_zero_of_poly_sum_lem_3 hFG hδ (fun r i => c (i, r)) aux_sym_8159
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem aux_le_lem_1710 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (b : AuxStruct302 M) {n e : ℕ}
    (he : aux_sym_6382 F G * n ≤ e) : (aux_sym_6382 F G : ℝ) * aux_sym_3844.aux_sym_6360 (b n) ≤ aux_sym_3844.aux_sym_6360 (polyISupDef_2 F G (aux_sym_6382 F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [aux_eq_zero_lem_495, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := aux_sym_3327 (fun p : Fin n × Fin (aux_sym_6382 F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (aux_sym_6382 F G), polyMatrixCoeffDef_3 (X ^ (r : ℕ)) (aux_sym_6382 F G * (n - 1) + 1) e * polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n =
      aux_sym_3327 (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    eq_of_poly_lem_270 _ (fun i => Nat.lt_succ_of_le (poly_le_lem_73 i.2)) e
  have hle : (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (aux_sym_6382 F G) => b n).map T ≤ polyISupDef_2 F G (aux_sym_6382 F G) b e := by
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    have hx' := AuxStruct26.Sub.aux_sym_46.1 hx
    have hsplit : aux_sym_47 M.W T x = ∑ r : Fin (aux_sym_6382 F G),
        aux_sym_47 M.W (polyMatrixCoeffDef_3 (X ^ (r : ℕ)) (aux_sym_6382 F G * (n - 1) + 1) e * polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, aux_sym_9294, Finset.sum_apply, aux_sym_3327, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have aux_sym_8921 : (X ^ (r : ℕ) : K[X]).natDegree + (aux_sym_6382 F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : aux_sym_6382 F G * (n - 1) + aux_sym_6382 F G = aux_sym_6382 F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n)).map (polyMatrixCoeffDef_3 (X ^ (r : ℕ)) (aux_sym_6382 F G * (n - 1) + 1) e) ≤
        polyISupDef_2 F G (aux_sym_6382 F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le aux_sym_8921 le_rfl))
    refine AuxStruct26.Sub.aux_iff_lem_16.1 hsub ?_
    rw [AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_sym_206.2 ⟨_, hx' r, rfl⟩
  have aux_sym_5181 : AuxStruct26.Sub.aux_sym_254 T (⊥ : M.Sub (Fin e)) = ⊥ :=
    eq_of_matrix_lem_270 fun c hc => eq_zero_of_matrix_lem_39 hFG hδ he c hc
  have hlg := aux_sym_3844.eq_of_matrix_lem_354 T (AuxStruct26.Sub.aux_decl_151 fun _ : Fin (aux_sym_6382 F G) => b n)
  rw [aux_sym_5181, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero, aux_sym_3844.sum_eq_lem_443] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact aux_sym_3844.aux_sym_4351.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {F G : K[X]} {𝔟 : AuxNs4727 M}

theorem aux_le_lem_9287 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) :
    (polyDef_86 F G (aux_sym_6382 F G) 𝔟).AuxNs586 ∧ (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_332 = 𝔟.aux_sym_332 ∧
      ∀ e, polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b e ≤ (polyDef_86 F G (aux_sym_6382 F G) 𝔟).b e := by
  have h_step_24036 : 0 ≤ 𝔟.aux_sym_332 := by
    rw [← 𝔟.aux_sym_5305 (aux_ne_zero_lem_515 (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have aux_sym_4448 : ∀ n : ℕ, (n : ℝ) * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b n) ≤ 𝔟.aux_sym_92 := fun n => le_ciSup h_step_1602 n
  have aux_sym_6035 : (0 : ℝ) ≤ aux_sym_6382 F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := AuxNs4727.aux_lem_20550 (of_poly_lem_220 F G (aux_sym_6382 F G) 𝔟.b) 𝔟.aux_sym_332
    (aux_sym_6382 F G * (𝔟.aux_sym_92 + 𝔟.aux_sym_332))
    (fun s e => (aux_sym_3844.aux_sym_4351.monotone (aux_le_lem_8791 hFG hδ 𝔟 s e)).trans
      (𝔟.aux_sym_5305 (aux_ne_zero_lem_515 _)).le)
    (fun e => by
      have hq := aux_le_lem_1710 hFG hδ 𝔟.b (Nat.mul_div_le e (aux_sym_6382 F G))
      have hd := aux_sym_4448 (e / aux_sym_6382 F G)
      have hlt : (e : ℝ) < aux_sym_6382 F G * ((e / aux_sym_6382 F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd aux_sym_6035, mul_le_mul_of_nonneg_right hlt.le h_step_24036])
  exact ⟨h1, h2, h4⟩

theorem aux_lem_9317 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) :
    (polyDef_86 F G (aux_sym_6382 F G) 𝔟).AuxNs586 :=
  (aux_le_lem_9287 hFG hδ h_step_1602).1

theorem aux_eq_lem_5962 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) :
    (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_332 = 𝔟.aux_sym_332 :=
  (aux_le_lem_9287 hFG hδ h_step_1602).2.1

theorem aux_eq_lem_2966 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) (s : OnePoint K) :
    (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_347 (aux_sym_283 s) = 𝔟.aux_sym_347 (aux_sym_283 (polyCoeffEvalDef_11 F G s)) := by
  obtain ⟨-, hrk, hle⟩ := aux_le_lem_9287 hFG hδ h_step_1602
  have aux_sym_1561 : 𝔟.aux_sym_347 (aux_sym_283 (polyCoeffEvalDef_11 F G s)) ≤ (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_347 (aux_sym_283 s) := by
    refine iSup_le fun n => (aux_le_lem_3581 hFG hδ 𝔟 s n).trans
      ((AuxStruct26.Sub.aux_lem_91 _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((polyDef_86 F G (aux_sym_6382 F G) 𝔟).b e).map (aux_sym_8762 (aux_sym_283 s) e)) _
  have heq : aux_sym_3844.aux_sym_6360 ((polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_347 (aux_sym_283 s)) = aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 (aux_sym_283 (polyCoeffEvalDef_11 F G s))) := by
    rw [AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 _), AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 _), hrk]
  by_contra aux_sym_8036
  exact (aux_sym_3844.aux_sym_4351 (lt_of_le_of_ne aux_sym_1561 (Ne.symm aux_sym_8036))).ne heq.symm

theorem aux_le_lem_8562 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (h_step_1602 : 𝔟.AuxNs586) :
    (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_92 ≤ aux_sym_6382 F G * 𝔟.aux_sym_92 := by
  obtain ⟨-, hrk, hle⟩ := aux_le_lem_9287 hFG hδ h_step_1602
  have aux_sym_6035 : (0 : ℝ) ≤ aux_sym_6382 F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_mono_lem_150 (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : aux_sym_3844.aux_sym_6360 (polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b (aux_sym_6382 F G * e)) ≤
      aux_sym_3844.aux_sym_6360 ((polyDef_86 F G (aux_sym_6382 F G) 𝔟).b (aux_sym_6382 F G * e)) := aux_sym_3844.aux_sym_4351.monotone (hle _)
  have h2 := aux_le_lem_1710 hFG hδ 𝔟.b (le_refl (aux_sym_6382 F G * e))
  have h3 : (e : ℝ) * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b e) ≤ 𝔟.aux_sym_92 := le_ciSup h_step_1602 e
  have h4 := mul_le_mul_of_nonneg_left h3 aux_sym_6035
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end aux_sym_10207.AuxNs1905
