module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Matrix
open scoped Nat

section MatrixLinearNs724
variable {R C : Type} [Fintype R] [Fintype C]

theorem abs_le_lem_1680 {ι : Type} [Fintype ι] (u v : ι → ℤ) {X Y : ℤ} (hu : ∀ i, |u i| ≤ X)
    (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ Y) : |u ⬝ᵥ v| ≤ card ι * (X * Y) := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * Y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hu i) (core_arithmetic_eq_lem_15176 i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
    _ = card ι * (X * Y) := by simp [Finset.card_univ]

theorem sum_exists_lem_290 (M : Matrix R C ℤ) (c : R → ℤ) {r n B : ℕ} (hr : card R ≤ r) (hn : card C ≤ n)
    (hM : ∀ i j, (M i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B)
    (h_exists_hyp_20 : ∃ v : C → ℚ, M.map (Int.castRingHom ℚ) *ᵥ v = Int.castRingHom ℚ ∘ c) :
    ∃ (N : ℕ) (w : C → ℤ), 0 < N ∧ N ≤ n ! * (r * B * B + 1) ^ n ∧
      (∀ j, (w j).natAbs ≤ n * (n * (n ! * (r * B * B + 1) ^ n * (r * B * B + 1)))) ∧
      M *ᵥ w = (N : ℤ) • c := by
  classical
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_exists_hyp_20
  set f := Int.castRingHom ℚ with hf
  let col : C → R → ℚ := fun j i => f (M i j)
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : card κ ≤ n := (Fintype.card_le_of_injective a ha).trans hn
  let Q : Matrix C κ ℤ := Matrix.of fun j s => if a s = j then 1 else 0
  let P : Matrix R κ ℤ := M * Q
  have hP : ∀ i s, P i s = M i (a s) := by
    intro i s; simp [P, Q, Matrix.mul_apply]
  let Γ : Matrix κ κ ℤ := Pᵀ * P
  have schemes_curves_eq_of_matrix_lem_28 : ∀ {X Y : Type} [Fintype Y] (A : Matrix X Y ℤ) (u : Y → ℤ),
      f ∘ (A *ᵥ u) = A.map f *ᵥ (f ∘ u) := fun A u => funext fun i => RingHom.map_mulVec f A u i
  have h_step_hyp_25376 : ∀ u : κ → ℚ, P.map f *ᵥ u = ∑ s, u s • col (a s) := by
    intro u; ext i; simp [mulVec, dotProduct, Finset.sum_apply, hP, col, mul_comm]
  have h_step_hyp_38942 : M.map f *ᵥ v = ∑ j, v j • col j := by
    ext i; simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  obtain ⟨y, hy⟩ : ∃ y : κ → ℚ, P.map f *ᵥ y = f ∘ c := by
    have hmem : f ∘ c ∈ Submodule.span ℚ (Set.range (col ∘ a)) := by
      rw [h_mem_hyp_2074, ← core_arithmetic_eq_lem_15176, h_step_hyp_38942]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    exact ⟨y, by rw [h_step_hyp_25376]; exact hy⟩
  have hΓ : Γ.map f = (P.map f)ᵀ * P.map f := by simp [Γ, Matrix.map_mul, Matrix.transpose_map]
  have h_step_hyp_1626 : (Γ.map f).det = f Γ.det := by rw [RingHom.map_det]; rfl
  have diff_det_eq_of_matrix_lem_6 : Γ.det ≠ 0 := by
    intro h0
    have h_deriv_hyp_28 : (Γ.map f).det = 0 := by rw [h_step_hyp_1626, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h_deriv_hyp_28
    have h_val_hyp_196 : P.map f *ᵥ u = 0 := by
      have h1 : (P.map f *ᵥ u) ⬝ᵥ (P.map f *ᵥ u) = 0 := by
        have h2 : u ⬝ᵥ (Γ.map f *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
        rwa [hΓ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h1
    rw [h_step_hyp_25376] at h_val_hyp_196
    exact hu0 (funext (Fintype.linearIndependent_iff.1 hli u h_val_hyp_196))
  let ws : κ → ℤ := Γ.adjugate *ᵥ (Pᵀ *ᵥ c)
  have hadj : Γ.adjugate.map f = (Γ.map f).adjugate := RingHom.map_adjugate f Γ
  have h_step_hyp_36958 : f ∘ ws = f Γ.det • y := by
    rw [schemes_curves_eq_of_matrix_lem_28, schemes_curves_eq_of_matrix_lem_28, hadj, Matrix.transpose_map, ← hy, mulVec_mulVec y (P.map f)ᵀ, ← hΓ, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec, h_step_hyp_1626]
  have hws : P *ᵥ ws = Γ.det • c := by
    have h1 : f ∘ (P *ᵥ ws) = f ∘ (Γ.det • c) := by
      rw [schemes_curves_eq_of_matrix_lem_28, h_step_hyp_36958, mulVec_smul, hy]
      ext i; simp
    funext i
    exact Int.cast_injective (congrFun h1 i)
  set E : ℕ := r * B * B + 1 with hE
  have habs : ∀ {x : ℤ} {b : ℕ}, x.natAbs ≤ b → |x| ≤ (b : ℤ) := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have log_height_abs_le_lem : ∀ {x : ℤ} {b : ℕ}, |x| ≤ (b : ℤ) → x.natAbs ≤ b := fun h => by
    rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have h_abs_le_hyp_234 : ∀ i s, |P i s| ≤ (B : ℤ) := fun i s => by rw [hP]; exact habs (hM _ _)
  have h_le_hyp_12402 : (card R : ℤ) * ((B : ℤ) * B) ≤ E := by
    have : (card R : ℤ) ≤ r := by exact_mod_cast hr
    push_cast [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) (Nat.cast_nonneg (α := ℤ) B)]
  have h_abs_le_hyp_156 : ∀ s t, |Γ s t| ≤ (E : ℤ) := fun s t => by
    change |(Pᵀ * P) s t| ≤ _
    rw [Matrix.mul_apply']
    exact (abs_le_lem_1680 _ _ (fun i => h_abs_le_hyp_234 i s) (fun i => h_abs_le_hyp_234 i t)).trans h_le_hyp_12402
  have h_abs_hyp_128 : ∀ s, |(Pᵀ *ᵥ c) s| ≤ (E : ℤ) := fun s =>
    (abs_le_lem_1680 (fun i => P i s) c (fun i => h_abs_le_hyp_234 i s) (fun i => habs (hc i))).trans h_le_hyp_12402
  have val_fld_2826 : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast Nat.le_add_left 1 _
  have h_step_hyp_27950 : ∀ X : Matrix κ κ ℤ, (∀ s t, |X s t| ≤ E) → |X.det| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro X hX
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hX).trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hκ) (pow_le_pow_right₀ val_fld_2826 hκ) (by positivity)
      (by positivity)
  have h_abs_le_hyp_34 : ∀ s t, |Γ.adjugate s t| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro s t
    rw [adjugate_apply]
    refine h_step_hyp_27950 _ fun i j => ?_
    rcases eq_or_ne i t with rfl | hi
    · rw [updateRow_self]
      rcases eq_or_ne j s with rfl | hj
      · simpa using val_fld_2826
      · simp [hj]
    · rw [updateRow_ne hi]; exact h_abs_le_hyp_156 i j
  have h_abs_le_hyp_176 : ∀ s, |ws s| ≤ ((n * (n ! * E ^ n * E) : ℕ) : ℤ) := fun s => by
    refine (abs_le_lem_1680 (fun t => Γ.adjugate s t) _ (h_abs_le_hyp_34 s) h_abs_hyp_128).trans ?_
    have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
    push_cast
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwb : ∀ j, |(Q *ᵥ ws) j| ≤ ((n * (n * (n ! * E ^ n * E)) : ℕ) : ℤ) := fun j => by
    refine (abs_le_lem_1680 (fun s => Q j s) ws (X := 1) (fun s => ?_) h_abs_le_hyp_176).trans ?_
    · simp only [Q, of_apply]; split_ifs <;> simp
    · have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
      push_cast
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨Γ.det.natAbs, Γ.det.sign • (Q *ᵥ ws), Int.natAbs_pos.2 diff_det_eq_of_matrix_lem_6, log_height_abs_le_lem (h_step_hyp_27950 Γ h_abs_le_hyp_156), fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero diff_det_eq_of_matrix_lem_6, one_mul]
    exact log_height_abs_le_lem (hwb j)
  · rw [mulVec_smul, mulVec_mulVec, hws, smul_smul, Int.sign_mul_self_eq_natAbs]
end MatrixLinearNs724

theorem supp_le_lem_44 {σ : Type} (d : σ →₀ ℕ) (i : σ) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section h_step_hyp_46348
variable {σ : Type} [Fintype σ]

open Classical in
def degDef (σ : Type) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => k)).filter fun d => (d.sum fun _ e => e) ≤ k

theorem polynomial_rings_iff_lem_362 {k : ℕ} {d : σ →₀ ℕ} : d ∈ degDef σ k ↔ (d.sum fun _ e => e) ≤ k := by
  simp only [degDef, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  rw [Finsupp.le_def]
  intro i
  simpa using (supp_le_lem_44 d i).trans h

theorem card_supp_le_lem (k : ℕ) : (degDef σ k).card ≤ (k + 1) ^ card σ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  calc _ ≤ (k + 1) ^ (Finsupp.equivFunOnFinite.symm fun _ : σ => k).support.card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => by simp
    _ ≤ (k + 1) ^ card σ := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)

variable {R : Type} [CommRing R] {μ ι : Type}

def matrixMvpolyPolyDef (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    Matrix (μ × degDef σ E) (ι × degDef σ D) R :=
  Matrix.of fun p q => if (q.2 : σ →₀ ℕ) ≤ p.2 then (A p.1 q.1).coeff (p.2 - q.2) else 0

def mvpolyPolyDef_886 (D : ℕ) (w : ι × degDef σ D → R) : ι → MvPolynomial σ R :=
  fun i => ∑ d : degDef σ D, monomial (d : σ →₀ ℕ) (w (i, d))

theorem matrix_linear_mem_of_coeff_lem_4 (D : ℕ) (w : ι × degDef σ D → R) (i : ι) (d : σ →₀ ℕ) :
    (mvpolyPolyDef_886 D w i).coeff d = if h : d ∈ degDef σ D then w (i, ⟨d, h⟩) else 0 := by
  classical
  simp only [mvpolyPolyDef_886, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨d, h⟩]
    · simp
    · intro d' hd'
      have : (d' : σ →₀ ℕ) ≠ d := fun e => hd' (Subtype.ext e)
      simp [this]
  · refine Finset.sum_eq_zero fun d' _ => ?_
    have : (d' : σ →₀ ℕ) ≠ d := fun e => h (e ▸ d'.2)
    simp [this]

theorem tot_deg_le_lem_180 (D : ℕ) (w : ι × degDef σ D → R) (i : ι) :
    (mvpolyPolyDef_886 D w i).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (polynomial_rings_iff_lem_362.1 d.2)

theorem coeff_eq_of_mvpoly_poly_lem_348 (D : ℕ) (x : ι → MvPolynomial σ R) (hx : ∀ i, (x i).totalDegree ≤ D) :
    mvpolyPolyDef_886 D (fun q => (x q.1).coeff q.2) = x := by
  funext i
  ext d
  rw [matrix_linear_mem_of_coeff_lem_4]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_totalDegree_lt ((hx i).trans_lt ?_)).symm
    rw [polynomial_rings_iff_lem_362, not_le] at h
    exact h

theorem coeff_eq_of_mvpoly_poly_lem_202 [Fintype ι] (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) (w : ι × degDef σ D → R)
    (m : μ) (e : degDef σ E) : ((A *ᵥ mvpolyPolyDef_886 D w) m).coeff e = (matrixMvpolyPolyDef A D E *ᵥ w) (m, e) := by
  simp [mulVec, dotProduct, mvpolyPolyDef_886, Finset.mul_sum, coeff_mul_monomial', matrixMvpolyPolyDef,
    Fintype.sum_prod_type]

theorem matrix_linear_eq_of_mvpoly_poly_lem_470 {S : Type} [CommRing S] (f : R →+* S) (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    matrixMvpolyPolyDef (A.map (map f)) D E = (matrixMvpolyPolyDef A D E).map f := by
  ext p q
  simp only [matrixMvpolyPolyDef, of_apply, map_apply, coeff_map]
  split_ifs <;> simp

end h_step_hyp_46348

theorem coeff_le_of_mvpoly_poly_lem_60 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 g p) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ 2 ^ g := by
  classical
  by_cases ha : a ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
  · simp [notMem_support_iff.1 ha]

theorem artin_galois_le_lem_2796 {G G' : ℕ → ℕ} (hL : Lift G G') {g β D P Q E : ℕ} (hβ : β ≤ G g) (hD : D = g + β)
    (hP : P = (D + g + 1) ^ g) (hQ : Q = g * P) (hE : E = Q * 2 ^ g * 2 ^ g + 1) :
    D ≤ G' g ∧ Q ! * E ^ Q ≤ G' g ∧ P * (Q * (Q * (Q ! * E ^ Q * E))) ≤ G' g := by
  subst hD hP hQ hE
  have h := hL.1
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : β ≤ G^[1] g := by simpa using hβ
  have val_fld_5152 : g + β ≤ G^[2] g := h.log_le_lem_14 (h.up h0 (by norm_num)) h1
  have matrix_linear_le_lem_796 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)
  have h_eq_hyp_986 : g + β + g ≤ G^[3] g := h.log_le_lem_14 val_fld_5152 (h.up h0 (by norm_num))
  have h_le_hyp_4446 : g + β + g + 1 ≤ G^[4] g := h.log_le_lem_14 h_eq_hyp_986 (h.up matrix_linear_le_lem_796 (by norm_num))
  have h_step_hyp_29356 : (g + β + g + 1) ^ g ≤ G^[5] g := h.artin_galois_le_of_nat_deg_lem h_le_hyp_4446 (h.up h0 (by norm_num))
  have h_step_hyp_38076 : g * (g + β + g + 1) ^ g ≤ G^[6] g := h.tensor_liouville_le_lem_8 (h.up h0 (by norm_num)) h_step_hyp_29356
  have hB : 2 ^ g ≤ G^[1] g := h.core_arithmetic_le_lem_770 h0
  have h7 := h.tensor_liouville_le_lem_8 h_step_hyp_38076 (h.up hB (by norm_num))
  have h_dvd_hyp_98 := h.tensor_liouville_le_lem_8 h7 (h.up hB (by norm_num))
  have h_eq_hyp_9408 := h.log_le_lem_14 h_dvd_hyp_98 (h.up matrix_linear_le_lem_796 (by norm_num))
  have hF := h.core_arithmetic_le_lem_62 h_step_hyp_38076
  have h_le_hyp_1350 := h.artin_galois_le_of_nat_deg_lem h_eq_hyp_9408 (h.up h_step_hyp_38076 (by norm_num))
  have hN := h.tensor_liouville_le_lem_8 (h.up hF (by norm_num)) h_le_hyp_1350
  have h12 := h.tensor_liouville_le_lem_8 hN (h.up h_eq_hyp_9408 (by norm_num))
  have h13 := h.tensor_liouville_le_lem_8 (h.up h_step_hyp_38076 (by norm_num)) h12
  have h_step_hyp_27294 := h.tensor_liouville_le_lem_8 (h.up h_step_hyp_38076 (by norm_num)) h13
  have h_norm_lt_hyp_10 := h.tensor_liouville_le_lem_8 (h.up h_step_hyp_29356 (by norm_num)) h_step_hyp_27294
  exact ⟨hL.le val_fld_5152 (by norm_num), hL.le hN (by norm_num), hL.le h_norm_lt_hyp_10 (by norm_num)⟩

theorem matrix_linear_eq_lem_10772 : IsMatrixLinearEqPred1786 := by
  intro hH G G' hL h_step_hyp_31798 g σ μ ι _ _ _ A b hA hb h_exists_hyp_20
  classical
  obtain ⟨hcard, h_log_hyp_526⟩ := hA
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p : MvPolynomial σ ℤ, (mvpolyPolyIdealDef_42 ℚ p).totalDegree ≤ p.totalDegree := fun p =>
    Finset.sup_mono (support_map_subset (Int.castRingHom ℚ) p)
  have hβ : degreeBound (card σ) g ≤ G g := h_step_hyp_31798 _ _ (by omega)
  obtain ⟨x, hx⟩ := h_exists_hyp_20
  obtain ⟨x', h_step_hyp_2490, h_step_hyp_26714⟩ := (hH g ℚ σ μ ι (A.map (mvpolyPolyIdealDef_42 ℚ)) (by omega)
    (fun m i => (mvpoly_poly_coeff_eq_lem_106 _).trans (h_log_hyp_526 m i).1)).2 x g fun m => by
      rw [hx]; exact (mvpoly_poly_coeff_eq_lem_106 _).trans (hb m).1
  obtain ⟨D, hD⟩ : ∃ D, D = g + degreeBound (card σ) g := ⟨_, rfl⟩
  rw [← hD] at h_step_hyp_26714
  obtain ⟨P, hP⟩ : ∃ P, P = (D + g + 1) ^ g := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * 2 ^ g * 2 ^ g + 1 := ⟨_, rfl⟩
  obtain ⟨h_prod_le_hyp_10, h_abs_le_hyp_192, h_le_hyp_13786⟩ := artin_galois_le_lem_2796 hL hβ hD hP hQ hE
  have h_le_hyp_9248 : ∀ k ≤ D + g, card (degDef σ k) ≤ P := fun k hk => by
    rw [Fintype.card_coe, hP]
    exact (card_supp_le_lem k).trans ((Nat.pow_le_pow_left (show k + 1 ≤ D + g + 1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let c : μ × degDef σ (D + g) → ℤ := fun p => (b p.1).coeff p.2
  obtain ⟨N, w, val_fld_4070, hN, hw, h_eq_hyp_8578⟩ := sum_exists_lem_290 (matrixMvpolyPolyDef A D (D + g)) c (r := Q) (n := Q)
    (B := 2 ^ g) (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (h_le_hyp_9248 _ le_rfl))
    (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (h_le_hyp_9248 _ (by omega)))
    (fun p q => by
      simp only [matrixMvpolyPolyDef, of_apply]
      split_ifs
      · exact coeff_le_of_mvpoly_poly_lem_60 (h_log_hyp_526 _ _) _
      · simp)
    (fun p => coeff_le_of_mvpoly_poly_lem_60 (hb _) _)
    ⟨fun q => (x' q.1).coeff q.2, by
      ext ⟨m, e⟩
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_470, ← coeff_eq_of_mvpoly_poly_lem_202, coeff_eq_of_mvpoly_poly_lem_348 D x' h_step_hyp_26714, h_step_hyp_2490, hx]
      simp [c, coeff_map]⟩
  simp only [← hE] at hN hw
  refine ⟨N, mvpolyPolyDef_886 D w, val_fld_4070, h_abs_le_hyp_192.trans' hN, fun i => ⟨(tot_deg_le_lem_180 D w i).trans h_prod_le_hyp_10, ?_⟩, ?_⟩
  · have hsub : (mvpolyPolyDef_886 D w i).support ⊆ degDef σ D := fun d hd => by
      rw [mem_support_iff, matrix_linear_mem_of_coeff_lem_4] at hd
      by_contra h
      exact hd (by simp [h])
    calc ∑ a ∈ (mvpolyPolyDef_886 D w i).support, ((mvpolyPolyDef_886 D w i).coeff a).natAbs
        ≤ ∑ a ∈ degDef σ D, ((mvpolyPolyDef_886 D w i).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ _a ∈ degDef σ D, Q * (Q * (Q ! * E ^ Q * E)) :=
          Finset.sum_le_sum fun a ha => by simp only [matrix_linear_mem_of_coeff_lem_4, ha, ↓reduceDIte]; exact hw _
      _ ≤ P * (Q * (Q * (Q ! * E ^ Q * E))) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using h_le_hyp_9248 D (by omega))
      _ ≤ G' g := h_le_hyp_13786
      _ ≤ 2 ^ G' g := (G' g).lt_two_pow_self.le
  · funext m
    ext e
    by_cases he : e ∈ degDef σ (D + g)
    · rw [coeff_eq_of_mvpoly_poly_lem_202 A D (D + g) w m ⟨e, he⟩, h_eq_hyp_8578]
      rw [Pi.smul_apply, Pi.smul_apply, coeff_smul]
      simp [c]
    · have hlt : D + g < ∑ i ∈ e.support, e i := by
        rw [polynomial_rings_iff_lem_362, not_le] at he
        exact he
      have hAx : ((A *ᵥ mvpolyPolyDef_886 D w) m).totalDegree ≤ D + g :=
        totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
          have := (h_log_hyp_526 m i).1
          have := tot_deg_le_lem_180 D w i
          beta_reduce
          omega)
      rw [coeff_eq_zero_of_totalDegree_lt (hAx.trans_lt hlt), Pi.smul_apply, coeff_smul,
        coeff_eq_zero_of_totalDegree_lt (((hb m).1.trans (by omega)).trans_lt hlt), smul_zero]

end Arithmetic2.ArtinGaloisNs1256
