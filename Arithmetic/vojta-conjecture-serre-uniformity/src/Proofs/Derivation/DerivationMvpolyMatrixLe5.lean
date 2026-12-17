module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open Fintype (card)

namespace AuxNs2316

theorem aux_le_lem_9428 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem aux_le_lem_3500 (a : ℕ) : 2 * aux_sym_4185 a 2 + 2 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 3 := by
  unfold aux_sym_4185
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem aux_le_lem_131 (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem aux_le_lem_1571 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem aux_lem_30828 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : aux_sym_270 X b P) :
    aux_sym_270 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem of_mvpoly_lem_454 {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : mvpolyCoeffSumDef_18 P ≤ N) : aux_sym_270 X (size N) P := by
  obtain ⟨h2, hN⟩ := aux_le_lem_131 N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem mvpoly_le_lem_327 {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ mvpolyCoeffSumDef_18 (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc mvpolyCoeffSumDef_18 (X i * X j : MvPolynomial σ ℤ) ≤ mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) * mvpolyCoeffSumDef_18 (X j : MvPolynomial σ ℤ) :=
          aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.le_of_mvpoly_lem_131 _ _
      _ = 1 := by simp [X, aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem aux_lem_20275 {a X L k L' k' : ℕ} (h : 𝒢.AuxNs1374 a X L k) (ha : a ≤ L') (hL : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H h_step_8519 hS => hH H h_step_8519 (aux_lem_30828 (by omega) (aux_sym_7553 hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_12 (x : z.A) : z.val x = z.φ x := by
  simp [AuxStruct13.val]

theorem aux_sym_290 : z.val 0 = 0 := by
  simpa using aux_sym_12 z 0

theorem aux_lem_319 : z.val 1 = 1 := by
  simpa using aux_sym_12 z 1

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := aux_sym_12 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [aux_sym_12 z ⟨x, hx⟩, aux_sym_12 z ⟨y, hy⟩] using this

theorem aux_sym_63 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := aux_lem_585 z hx hx'
  rw [mul_inv_cancel₀ h0, aux_lem_319] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem eq_of_matrix_lem_308 {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have aux_sym_6589 : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact aux_sym_12 z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, aux_sym_6589, aux_sym_6589, aux_sym_6589, Matrix.map_mul]

end

theorem sum_eq_lem_245 {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end AuxNs2316

open AuxNs2316 in
theorem aux_sym_9198 : AuxNs2316 := by
  intro hR h_step_8352 F _ _ 𝒢 a X L κ _ _ t v h_step_52087 hU h_step_41498 aux_sym_5952
  obtain ⟨hs, h_step_4123, hX, -⟩ := id h_step_52087
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := aux_le_lem_3500 a
  have h_step_32226 := aux_le_lem_9428 a (show 2 ≤ 3 by omega)
  have h_step_10347 := aux_le_lem_9428 a (show 0 ≤ 3 by omega)
  have h_step_19645 : 1 ≤ aux_sym_4185 a 2 := Nat.one_le_pow _ _ (by positivity)
  have h_step_12983 : 𝒢.AuxNs1374 a X L 2 := aux_lem_20275 𝒢 h_step_52087 h_step_4123 (by omega)
  have h_step_14626 : 𝒢.AuxNs1374 a X L 0 := aux_lem_20275 𝒢 h_step_52087 h_step_4123 (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.aux_sym_8954 X L₀ f → 𝒢.aux_sym_8954 X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have aux_sym_9449 : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, aux_sym_290])
  have h_step_7440 : ∀ k, 𝒢.aux_sym_8954 X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) h_step_14626 (ht k).1).2
  have hvt : ∀ b k, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) h_step_12983 (ht k).1 (fun i => h_step_41498.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with h_step_20107
  have h_step_865 : ∀ b k, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2 + aux_sym_4185 a 1) (M b k) := by
    intro b k
    have aux_sym_4153 : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + aux_sym_4185 a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos aux_sym_4153 : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (h_step_7440 k)])
      (of_mvpoly_lem_454 hX (mvpoly_le_lem_327 0 1).1 ((mvpoly_le_lem_327 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have h_step_49990 : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 2 + aux_sym_4185 a 1) 2 := aux_lem_20275 𝒢 h_step_52087 (by omega) (by omega)
  obtain ⟨-, h_step_14958, h_step_4562⟩ := (h_step_8352 F 𝒢 a X _ h_step_49990).2.1 κ M hcard h_step_865
  have h_step_33273 : IsUnit M.det := isUnit_iff_ne_zero.mpr aux_sym_5952
  have h_step_32373 : M.map 𝒢.z.val = matrixDef_211 (𝒢.z.val ∘ t) (𝒢.aux_sym_6674 v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, matrixDef_211, Germ.aux_sym_6674, Function.comp, id, div_eq_mul_inv]
    rw [aux_lem_585 _ (hvt b k).1 (h_step_7440 k).1, aux_sym_63 _ (ht k).1.1 (h_step_7440 k).1 (aux_sym_9449 k)]
  have aux_sym_3753 : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← eq_of_matrix_lem_308 _ _ _ (fun i j => (h_step_865 i j).1) (fun i j => (h_step_14958 i j).1), Matrix.mul_nonsing_inv _ h_step_33273]
    exact Matrix.map_one _ (aux_sym_290 _) (aux_lem_319 _)
  have h_step_31150 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det aux_sym_3753
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have h_step_35907 : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have h_step_12914 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (aux_sym_9449 k)]
    rw [hv', sum_eq_lem_245]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [h_step_12914 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ h_step_33273, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (h_step_14958 i b), by rw [h_step_4562, h_step_32373], by rwa [← h_step_32373], ⟨?_, fun i j => ?_⟩,
    h_step_35907, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [sum_eq_lem_245, h_step_35907, Derivation.zero_apply] at h
    simpa [aux_sym_9449 k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : aux_sym_270 X (size (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2)) Q := by
      refine of_mvpoly_lem_454 hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (mvpoly_le_lem_327 _ _).1))
        ((aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.sum_le_of_mvpoly_finset_lem_16 _ _).trans
          ((Finset.sum_le_sum fun b _ => (mvpoly_le_lem_327 _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := aux_le_lem_1571 a; omega)
      (by rintro (b | b); exacts [h_step_14958 i b, mono (by omega) (h_step_41498.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have h_step_12634 : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, h_step_35907 k j, h_step_35907 i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, h_step_35907]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := h_step_12634 j
      rw [← hc, sum_eq_lem_245] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h_step_33273, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end aux_sym_5167.V.AuxNs1303
