module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly52

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

private def matrixDef_285 {R : Type*} [CommRing R] {m : ℕ}
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → R) :
    Matrix (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) R :=
  Matrix.of fun r j => (if j.1 = r.1 then T j.2 r.2.1 r.2.2 else 0) +
    (if j.1 = r.2.1 then T r.1 j.2 r.2.2 else 0) - (if j.2 = r.2.2 then T r.1 r.2.1 j.1 else 0)

private lemma matrix_alg_hom_lem_5 {L K : Type*} [Field L] [Field K] [Algebra L K] {m : ℕ}
    (ω : Fin (m + 1) → K) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → L)
    (hmul : ∀ l l', ω l * ω l' = ∑ a, algebraMap L K (T l l' a) * ω a)
    (y : Fin (m + 1) × Fin (m + 1) → L) (v : Fin (m + 1) → K)
    (aux_sym_6589 : ∀ l, v l = ∑ b, algebraMap L K (y (l, b)) * ω b) (l l' : Fin (m + 1)) :
    v l * ω l' + ω l * v l' - ∑ c, algebraMap L K (T l l' c) * v c =
      ∑ a, algebraMap L K (Matrix.mulVec (matrixDef_285 T) y (l, l', a)) * ω a := by
  have h1 : v l * ω l' = ∑ a, ∑ b, algebraMap L K (T b l' a) * algebraMap L K (y (l, b)) * ω a := by
    rw [aux_sym_6589, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ω l * v l' = ∑ a, ∑ b, algebraMap L K (T l b a) * algebraMap L K (y (l', b)) * ω a := by
    rw [aux_sym_6589, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ c, algebraMap L K (T l l' c) * v c =
      ∑ a, ∑ c, algebraMap L K (T l l' c) * algebraMap L K (y (c, a)) * ω a := by
    simp only [aux_sym_6589, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, matrixDef_285, Matrix.of_apply, Fintype.sum_prod_type,
    add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_sum, map_add, map_sub,
    map_mul, Finset.sum_mul]
  simp only [apply_ite (algebraMap L K), map_mul, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i =>
        if x = l then algebraMap L K (T i l' a) * algebraMap L K (y (x, i)) * ω a else 0),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i =>
        if x = l' then algebraMap L K (T l i a) * algebraMap L K (y (x, i)) * ω a else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma det_ne_zero_lem_39 {L ρ ι : Type*} [Field L] [Fintype ι]
    [DecidableEq ι] (M : Matrix ρ ι L) (h : ∀ y, Matrix.mulVec M y = 0 → y = 0) :
    ∃ σ : ι → ρ, (M.submatrix σ id).det ≠ 0 := by
  have h_step_26873 : Submodule.span L (Set.range fun r => M r) = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨f, aux_sym_706, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 aux_sym_8036)
    set y : ι → L := fun j => f fun j' => if j = j' then 1 else 0 with hy
    have h_step_54427 : Matrix.mulVec M y = 0 := by
      funext r
      have hr : f (M r) = 0 := hle (Submodule.subset_span ⟨r, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at hr
      simpa [Matrix.mulVec, dotProduct, hy, smul_eq_mul] using hr
    have hy0 := h y h_step_54427
    apply aux_sym_706
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    have : ∀ j, f (fun j' => if j = j' then (1 : L) else 0) = 0 := fun j => congrFun hy0 j
    simp [this]
  obtain ⟨b, h_step_45919, h_step_47815, h_step_8315⟩ := exists_linearIndependent L (Set.range fun r => M r)
  let B := Basis.mk h_step_8315 (by rw [Subtype.range_coe, h_step_47815, h_step_26873])
  let e0 := B.indexEquiv (Pi.basisFun L ι)
  have hmem : ∀ j, ((e0.symm j : b) : ι → L) ∈ Set.range fun r => M r :=
    fun j => h_step_45919 (e0.symm j).2
  choose σ hσ using hmem
  refine ⟨σ, ?_⟩
  have hli : LinearIndependent L fun j => (M.submatrix σ id) j := by
    have heq : (fun j => (M.submatrix σ id) j) = (fun x : b => (x : ι → L)) ∘ e0.symm := by
      funext j k
      simp [Matrix.submatrix_apply, hσ j]
    rw [heq]
    exact h_step_8315.comp _ e0.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

private lemma aux_sym_5522 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma aux_eq_lem_10952 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private lemma log_le_lem_111 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_8248 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [aux_sym_8248] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma log_le_lem_612 : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma card_sum_le_of_finset_lem_8 {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_5522]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have := log_le_lem_111 (f a) (∑ x ∈ s, f x)
    have := log_le_lem_612
    push_cast
    linarith

private lemma coeff_le_of_poly_lem_22 (p : F[X]) {e : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ e)
    (hph : ∀ j, ht (p.coeff j) ≤ H) (k : ℕ) : ht ((derivative p).coeff k) ≤ e * (H + 1) := by
  by_cases hk : k + 1 ≤ e
  · rw [coeff_derivative]
    have hsum : p.coeff (k + 1) * ((k : F) + 1) = ∑ _i ∈ Finset.range (k + 1), p.coeff (k + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    refine (card_sum_le_of_finset_lem_8 _ _ H fun _ _ => hph _).trans ?_
    rw [Finset.card_range]
    have : ((k + 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast hk
    nlinarith
  · rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, aux_sym_5522]
    positivity

end AuxNs1028

section Bounds
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private lemma poly_le_lem_89 (𝓑 : AuxNs143 F K) {n : ℕ} (hd : ∀ l, 𝓑.d l ≤ n)
    (l l' a : Fin (𝓑.m + 1)) :
    (𝓑.table l l' a).natDegree ≤ 2 * n := by
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  · have := 𝓑.poly_fld_10 l l' a h
    have := hd l
    have := hd l'
    omega

omit [NumberField F] in
private lemma poly_le_lem_103 (𝓑 : AuxNs143 F K) {n : ℕ} (hd : ∀ l, 𝓑.d l ≤ n) (r j) :
    (matrixDef_285 𝓑.table r j).natDegree ≤ 2 * n := by
  have h0 : ∀ (P : Prop) [Decidable P] (p : F[X]), p.natDegree ≤ 2 * n →
      (if P then p else 0).natDegree ≤ 2 * n := fun P _ p hp => by
    split_ifs
    · exact hp
    · simp
  simp only [matrixDef_285, Matrix.of_apply]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) <;>
    exact h0 _ _ (poly_le_lem_89 𝓑 hd _ _ _)

private lemma coeff_le_lem_41 (𝓑 : AuxNs143 F K) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hT : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) (r j k) :
    ht ((matrixDef_285 𝓑.table r j).coeff k) ≤ (2 * n + 3) * (1 + H) := by
  have h0 : ∀ (P : Prop) [Decidable P] (l l' a : Fin (𝓑.m + 1)),
      ht ((if P then 𝓑.table l l' a else 0).coeff k) ≤ H := fun P _ l l' a => by
    split_ifs
    · exact hT _ _ _ _
    · simpa [aux_sym_5522] using hH
  simp only [matrixDef_285, Matrix.of_apply, sub_eq_add_neg, coeff_add, coeff_neg]
  refine (log_le_lem_111 _ _).trans ?_
  rw [aux_eq_lem_10952]
  have h2 := log_le_lem_111 ((if j.1 = r.1 then 𝓑.table j.2 r.2.1 r.2.2 else 0).coeff k)
    ((if j.1 = r.2.1 then 𝓑.table r.1 j.2 r.2.2 else 0).coeff k)
  have h3 := h0 (j.1 = r.1) j.2 r.2.1 r.2.2
  have h4 := h0 (j.1 = r.2.1) r.1 j.2 r.2.2
  have h5 := h0 (j.2 = r.2.2) r.1 r.2.1 j.1
  have := log_le_lem_612
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma aux_le_lem_6095 {m n : ℕ} (hm : m ≤ n) :
    (m + 1) * (m + 1) * (2 * n) ≤ auxDef_3440 n := by
  unfold auxDef_3440
  have h1 : m + 1 ≤ n + 2 := by omega
  have h2 : 2 * n ≤ (n + 2) * (n + 2) := by nlinarith
  calc (m + 1) * (m + 1) * (2 * n) ≤ (n + 2) * (n + 2) * ((n + 2) * (n + 2)) := by gcongr
    _ = (n + 2) ^ 4 := by ring
    _ ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma aux_le_lem_3742 {m n : ℕ} (hm : m ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    ((((m + 1) * (m + 1) : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) + 2) ^ 4 * (1 + (2 * n + 3) * (1 + H)) ≤
      (auxDef_3440 n : ℝ) * (1 + H) := by
  unfold auxDef_3440
  push_cast
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((m : ℝ) + 1) * (m + 1) + 2 * n + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have h2 : 1 + (2 * (n : ℝ) + 3) * (1 + H) ≤ ((n : ℝ) + 2) ^ 2 * (1 + H) := by
    have h4 : 1 ≤ ((n : ℝ) + 1) ^ 2 * (1 + H) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    nlinarith
  have h3 : 0 ≤ ((m : ℝ) + 1) * (m + 1) + 2 * n + 2 := by positivity
  calc ((m + 1 : ℝ) * (m + 1) + 2 * n + 2) ^ 4 * (1 + (2 * n + 3) * (1 + H))
      ≤ (((n : ℝ) + 2) ^ 2) ^ 4 * (((n : ℝ) + 2) ^ 2 * (1 + H)) := by gcongr
    _ = ((n : ℝ) + 2) ^ 10 * (1 + H) := by ring
    _ ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
      gcongr
      · linarith
      · norm_num

end Bounds

theorem aux_lem_2638 : auxDef_3923 := by
  intro h_step_55471 h_step_24698 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨ψ, hψ⟩ : ∃ ψ : F[X] →+* F⟮𝓑.t⟯, ∀ p, algebraMap F⟮𝓑.t⟯ K (ψ p) = aeval 𝓑.t p :=
    ⟨(aeval (AdjoinSimple.gen F 𝓑.t)).toRingHom, fun p => by
      change algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]⟩
  set M := matrixDef_285 𝓑.table with hM
  have h_step_4164 : ∀ l l', 𝓑.ω l * 𝓑.ω l' =
      ∑ a, algebraMap F⟮𝓑.t⟯ K (ψ (𝓑.table l l' a)) * 𝓑.ω a := by
    intro l l'
    simp only [hψ]
    exact 𝓑.mul_eq l l'
  have h_step_34826 : M.map ψ = matrixDef_285 fun l l' a => ψ (𝓑.table l l' a) := by
    ext r j
    simp [hM, matrixDef_285, apply_ite ψ]
  have h_step_40667 : ∀ c : Fin (𝓑.m + 1) → F⟮𝓑.t⟯,
      ∑ b, algebraMap F⟮𝓑.t⟯ K (c b) * 𝓑.ω b = 0 → c = 0 := by
    intro c hc
    have := Fintype.linearIndependent_iff.1 𝓑.ω.linearIndependent c
      (by simpa [Algebra.smul_def] using hc)
    exact funext this
  have hinj : ∀ y, Matrix.mulVec (M.map ψ) y = 0 → y = 0 := by
    intro y hy
    have aux_sym_10642 := h_step_55471 F K 𝓑 (fun l => ∑ b, algebraMap F⟮𝓑.t⟯ K (y (l, b)) * 𝓑.ω b) fun l l' => by
      have hk := matrix_alg_hom_lem_5 (fun l => 𝓑.ω l) _ h_step_4164 y _ (fun _ => rfl) l l'
      rw [← h_step_34826, hy] at hk
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_eq_zero] at hk
      rw [hk]
      simp [hψ]
    funext ⟨l, b⟩
    exact congrFun (h_step_40667 _ (congrFun aux_sym_10642 l)) b
  obtain ⟨σ, hσ⟩ := det_ne_zero_lem_39 (M.map ψ) hinj
  let e : Fin ((𝓑.m + 1) * (𝓑.m + 1)) ≃ Fin (𝓑.m + 1) × Fin (𝓑.m + 1) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let A : Matrix (Fin ((𝓑.m + 1) * (𝓑.m + 1))) (Fin ((𝓑.m + 1) * (𝓑.m + 1))) F[X] :=
    Matrix.of fun i j => M (σ (e i)) (e j)
  let rhs : Fin ((𝓑.m + 1) * (𝓑.m + 1)) → F[X] := fun i =>
    derivative (𝓑.table (σ (e i)).1 (σ (e i)).2.1 (σ (e i)).2.2)
  have h_step_51040 : ∀ B : Matrix (Fin ((𝓑.m + 1) * (𝓑.m + 1))) (Fin ((𝓑.m + 1) * (𝓑.m + 1))) F[X],
      ψ B.det = (B.map ψ).det := fun B => by
    rw [RingHom.map_det]
    rfl
  have hq : A.det ≠ 0 := by
    intro h0
    apply hσ
    have : A.map ψ = ((M.map ψ).submatrix σ id).submatrix e e := by
      ext i j
      simp [A]
    rw [← Matrix.det_submatrix_equiv_self e, ← this, ← h_step_51040, h0, map_zero]
  let y : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun j => 𝓑.ω.repr (𝓑.D (𝓑.ω j.1)) j.2
  have h_step_52838 : ∀ l, 𝓑.D (𝓑.ω l) = ∑ b, algebraMap F⟮𝓑.t⟯ K (y (l, b)) * 𝓑.ω b := fun l => by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.D (𝓑.ω l))]
    simp [y, Algebra.smul_def]
  have h_step_17762 : ∀ aux_sym_6612, Matrix.mulVec (M.map ψ) y aux_sym_6612 = ψ (derivative (𝓑.table aux_sym_6612.1 aux_sym_6612.2.1 aux_sym_6612.2.2)) := by
    rintro ⟨l, l', a⟩
    have hk := matrix_alg_hom_lem_5 (fun l => 𝓑.ω l) _ h_step_4164 y _ h_step_52838 l l'
    have hD : 𝓑.D (𝓑.ω l) * 𝓑.ω l' + 𝓑.ω l * 𝓑.D (𝓑.ω l') -
        ∑ c, algebraMap F⟮𝓑.t⟯ K (ψ (𝓑.table l l' c)) * 𝓑.D (𝓑.ω c) =
        ∑ a, algebraMap F⟮𝓑.t⟯ K (ψ (derivative (𝓑.table l l' a))) * 𝓑.ω a := by
      have h0 := congrArg 𝓑.D (𝓑.mul_eq l l')
      have h1 : ∀ a, 𝓑.D (aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a) =
          aeval 𝓑.t (𝓑.table l l' a) * 𝓑.D (𝓑.ω a) +
            aeval 𝓑.t (derivative (𝓑.table l l' a)) * 𝓑.ω a := fun a => by
        rw [Derivation.leibniz, Derivation.map_aeval, 𝓑.fld_969, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          mul_one]
        ring
      rw [Derivation.leibniz, map_sum, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib,
        smul_eq_mul, smul_eq_mul] at h0
      simp only [hψ]
      linear_combination h0
    rw [← h_step_34826, hD] at hk
    have := h_step_40667 (fun a => Matrix.mulVec (M.map ψ) y (l, l', a) - ψ (derivative (𝓑.table l l' a)))
      (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hk, sub_self])
    exact sub_eq_zero.1 (congrFun this a)
  let Y : Fin ((𝓑.m + 1) * (𝓑.m + 1)) → F⟮𝓑.t⟯ := fun i => y (e i)
  have h_step_44914 : Matrix.mulVec (A.map ψ) Y = fun i => ψ (rhs i) := by
    funext i
    rw [← h_step_17762 (σ (e i))]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Y]
    exact e.sum_comp (fun j => ψ (M (σ (e i)) j) * y j)
  have h_step_36781 : (A.map ψ).det • Y = (A.map ψ).cramer (fun i => ψ (rhs i)) := by
    rw [← h_step_44914, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  let c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X] := fun l b => (A.updateCol (e.symm (l, b)) rhs).det
  have hc : ∀ l b, ψ A.det * y (l, b) = ψ (c l b) := by
    intro l b
    have h := congrFun h_step_36781 (e.symm (l, b))
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Y, Equiv.apply_symm_apply] at h
    rw [h_step_51040, h, h_step_51040, Matrix.map_updateCol]
    rfl
  have h_step_47210 : 0 ≤ (2 * n + 3 : ℝ) * (1 + H) := by positivity
  have h_step_4488 : ∀ i j, (A i j).natDegree ≤ 2 * n := fun i j => poly_le_lem_103 𝓑 hd _ _
  have h_step_8615 : ∀ i j k, ht ((A i j).coeff k) ≤ (2 * n + 3) * (1 + H) :=
    fun i j k => coeff_le_lem_41 𝓑 n hH hT _ _ _
  have h_step_26478 : ∀ i, (rhs i).natDegree ≤ 2 * n := fun i =>
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (poly_le_lem_89 𝓑 hd _ _ _))
  have h_step_31432 : ∀ i k, ht ((rhs i).coeff k) ≤ (2 * n + 3) * (1 + H) := fun i k => by
    refine (coeff_le_of_poly_lem_22 _ hH (poly_le_lem_89 𝓑 hd _ _ _) (hT _ _ _) k).trans ?_
    push_cast
    nlinarith
  have h_step_20146 : ∀ i0 i j, ((A.updateCol i0 rhs) i j).natDegree ≤ 2 * n := fun i0 i j => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact h_step_26478 i
    · exact h_step_4488 i j
  have h_step_40024 : ∀ i0 i j k, ht (((A.updateCol i0 rhs) i j).coeff k) ≤ (2 * n + 3) * (1 + H) :=
    fun i0 i j k => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact h_step_31432 i k
      · exact h_step_8615 i j k
  have h_step_22057 := aux_le_lem_6095 hm
  have h_step_32121 := aux_le_lem_3742 hm hH
  obtain ⟨h_step_8192, h_step_19629, -⟩ := h_step_24698 F _ (2 * n) A _ h_step_47210 h_step_4488 h_step_8615
  have hcb : ∀ l b, (c l b).natDegree ≤ auxDef_3440 n ∧
      ∀ j, ht ((c l b).coeff j) ≤ auxDef_3440 n * (1 + H) := fun l b => by
    obtain ⟨aux_sym_1538, h_step_23650, -⟩ := h_step_24698 F _ (2 * n) (A.updateCol (e.symm (l, b)) rhs) _ h_step_47210 (h_step_20146 _)
      (h_step_40024 _)
    exact ⟨aux_sym_1538.trans h_step_22057, fun j => (h_step_23650 j).trans h_step_32121⟩
  refine ⟨A.det, c, hq, h_step_8192.trans h_step_22057, fun j => (h_step_19629 j).trans h_step_32121, hcb, fun l => ?_⟩
  rw [h_step_52838, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hψ, ← hψ, ← mul_assoc, ← map_mul, hc]

end AuxNs3019.AuxNs6255
