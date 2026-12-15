import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearAppendNs

open Arithmetic2.V.SchemeSetting

section CoreArithmeticNs3032

variable {F : Type} [Field F]

theorem det_eq_of_matrix_sum_lem_6 {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem sum_prod_mem_lem_94 (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (core_arithmetic_eq_lem_15176 : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => core_arithmetic_eq_lem_15176 _)]
    simp only [smul_eq_mul]
    field_simp [core_arithmetic_eq_lem_15176 0]
    ring

theorem prod_eq_lem_184 {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (core_arithmetic_eq_lem_15176 : ∀ k, v k ≠ 0) :
    mvpolyPolyMvpolyDef D (Fin.cons (g / ∏ k, v k) v) = mvpolyPolyMvpolyDef D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => core_arithmetic_eq_lem_15176 k
  unfold mvpolyPolyMvpolyDef
  refine Eq.trans (det_eq_of_matrix_sum_lem_6 _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, sum_prod_mem_lem_94 _ v core_arithmetic_eq_lem_15176]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem matrix_linear_eq_lem_2302 {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    mvpolyPolyMvpolyDef E (Fin.cons π u) = mvpolyPolyMvpolyDef (fun r : Fin q => E r.succ) u := by
  unfold mvpolyPolyMvpolyDef
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem matrix_linear_eq_lem_1426 {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    mvpolyPolyMvpolyDef E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * mvpolyPolyMvpolyDef (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold mvpolyPolyMvpolyDef
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end CoreArithmeticNs3032


section PolynomialRingsNs1928

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem matrix_linear_eq_lem_6814 (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem val_iff_lem_136 (w : O) : ev O φ w = φ w := matrix_linear_eq_lem_6814 O φ _ w.2

theorem witt_subspace_eq_lem_1190 : ev O φ 1 = 1 := by
  rw [matrix_linear_eq_lem_6814 O φ 1 O.one_mem]
  exact map_one φ

theorem matrix_linear_eq_lem_3936 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [matrix_linear_eq_lem_6814 O φ _ hx, matrix_linear_eq_lem_6814 O φ _ hy, matrix_linear_eq_lem_6814 O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem matrix_linear_prop_lem_644 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [matrix_linear_eq_lem_6814 O φ _ hx, matrix_linear_eq_lem_6814 O φ _ hy, matrix_linear_eq_lem_6814 O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem witt_subspace_eq_lem_1142 {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [matrix_linear_eq_lem_6814 O φ _ hx, matrix_linear_eq_lem_6814 O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem sum_eq_lem_2100 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, val_iff_lem_136, map_sum]
  exact Finset.sum_congr rfl fun a _ => (matrix_linear_eq_lem_6814 O φ _ (h a)).symm

theorem prod_eq_lem_182 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, val_iff_lem_136, map_prod]
  exact Finset.prod_congr rfl fun a _ => (matrix_linear_eq_lem_6814 O φ _ (h a)).symm

theorem matrix_det_mem_lem_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let artinGaloisDef_192 : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val artinGaloisDef_192.det := by
    rw [show Subtype.val artinGaloisDef_192.det = O.toSubring.subtype artinGaloisDef_192.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact artinGaloisDef_192.det.2, ?_⟩
  rw [e, val_iff_lem_136, RingHom.map_det]
  congr 1
  ext r j
  simp [artinGaloisDef_192, matrix_linear_eq_lem_6814 O φ _ (h r j)]

variable {O φ}

theorem matrix_linear_ne_zero_of_val_lem (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have h_mem_hyp_922 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have coeff_ne_zero_of_val_lem : ev O φ u ≠ 0 := by
    rw [matrix_linear_eq_lem_6814 O φ _ h_mem_hyp_922]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨h_mem_hyp_922, coeff_ne_zero_of_val_lem, hxu, eq_div_of_mul_eq coeff_ne_zero_of_val_lem ?_⟩
  rw [← matrix_linear_prop_lem_644 O φ hxu h_mem_hyp_922, div_mul_cancel₀ x hu0]

theorem artin_galois_iff_lem_356 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [matrix_linear_eq_lem_6814 O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [matrix_linear_prop_lem_644 O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [witt_subspace_eq_lem_1190]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [matrix_linear_eq_lem_3936 O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [matrix_linear_eq_lem_6814 O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [witt_subspace_eq_lem_1142 O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have core_arithmetic_eq_lem_15176 : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((artin_galois_iff_lem_356 hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at core_arithmetic_eq_lem_15176
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, core_arithmetic_eq_lem_15176, inv_one]
        have h_step_hyp_54252 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← matrix_linear_prop_lem_644 O φ h_step_hyp_54252 hx, inv_mul_cancel₀ hx0, witt_subspace_eq_lem_1190]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨h_step_hyp_54252, he ▸ h⟩
    · right
      have h_step_hyp_54252 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨h_step_hyp_54252, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 h_step_hyp_54252
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(artin_galois_iff_lem_356 hφ h_step_hyp_54252).2 hlt]
      exact V.zero_mem

theorem polynomial_rings_iff_lem_332 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end PolynomialRingsNs1928

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem matrix_linear_eq_lem_10828 {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    sum_eq_lem_32 L (Fin.append c c') (Fin.append y y') = sum_eq_lem_32 L c y + sum_eq_lem_32 L c' y' := by
  simp [sum_eq_lem_32, Fin.sum_univ_add]

theorem matrix_linear_eq_lem_5512 {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * mvpolyPolyMvpolyDef Δ (Fin.append y y' a) =
      ∑ a, c a * mvpolyPolyMvpolyDef Δ (y a) + ∑ a, c' a * mvpolyPolyMvpolyDef Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem matrix_linear_eq_lem_11484 {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    combinatorics_graph_lt_lem_2 D (Fin.append c c') (Fin.append y y') = combinatorics_graph_lt_lem_2 D c y + combinatorics_graph_lt_lem_2 D c' y' := by
  simp [combinatorics_graph_lt_lem_2, Fin.sum_univ_add]

end Append

section CoreArithmeticNs1386

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem polynomial_rings_eq_zero_of_val_lem {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem val_prod_ne_zero_lem {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem val_prod_eq_lem {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem matrix_linear_mem_lem_1536 {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure ConvexMeasureNs30 (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  nat_deg_lt_fld_2 : π ≠ 0
  val_fld_6744 : π ∈ O
  prop_fld_54 : O.valuation π < 1
  prop_fld_2140 : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem matrix_linear_mem_lem_1872 {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : mvpolyPolyMvpolyDef E u ∈ O := by
  let artinGaloisDef_192 : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : mvpolyPolyMvpolyDef E u = Subtype.val artinGaloisDef_192.det := by
    unfold mvpolyPolyMvpolyDef
    rw [show Subtype.val artinGaloisDef_192.det = O.toSubring.subtype artinGaloisDef_192.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact artinGaloisDef_192.det.2

theorem matrix_linear_eq_lem_8210 (S : ConvexMeasureNs30 O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (mvpolyPolyMvpolyDef (fun r => D (i.succAbove (E r))) u) =
      mvpolyPolyMvpolyDef (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (matrix_det_mem_lem_2 O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.prop_fld_2140 _ _ (hu k)).2
  unfold mvpolyPolyMvpolyDef
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem matrix_linear_prop_of_val_prod_lem (S : ConvexMeasureNs30 O φ D D' π i) (h_step_hyp_38680 : MvpolyPolyStruct206) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : sum_eq_lem_32 ℂ c y = sum_eq_lem_32 ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      sum_eq_lem_32 ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * mvpolyPolyMvpolyDef (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * mvpolyPolyMvpolyDef (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (matrix_linear_eq_lem_10828 _ _ _ _).symm
  have zmodDef_48 := ((h_step_hyp_38680 ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [zmodDef_48, matrix_linear_eq_lem_5512, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * mvpolyPolyMvpolyDef Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * mvpolyPolyMvpolyDef (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [matrix_linear_eq_lem_2302 Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.nat_deg_lt_fld_2]
    rfl
  simp only [hα]
  have h_mem_hyp_922 : ∀ a k, u a k ∈ O := fun a k => polynomial_rings_eq_zero_of_val_lem ((hg a).2 k)
  have h_mem_hyp_3784 : ∀ a k, u' a k ∈ O := fun a k => polynomial_rings_eq_zero_of_val_lem ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := matrix_linear_ne_zero_of_val_lem S.hφ (hg a).1 (val_prod_eq_lem _ (hg a).2)
    exact ⟨h1, by rw [h2, (prod_eq_lem_182 O φ _ (h_mem_hyp_922 a)).2]⟩
  have h_eq_hyp_1476 : ∀ a, mvpolyPolyMvpolyDef (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    matrix_linear_mem_lem_1872 _ (fun r => S.prop_fld_2140 _) _ (h_mem_hyp_922 a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (matrix_linear_ne_zero_of_val_lem S.hφ (hg' b).1 (val_prod_eq_lem _ (hg' b).2)).2.2.1
  have h_log_le_hyp_288 : ∀ b, mvpolyPolyMvpolyDef Δ (u' b) ∈ O := fun b => matrix_linear_mem_lem_1872 _ (fun r => S.prop_fld_2140 _) _ (h_mem_hyp_3784 b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * mvpolyPolyMvpolyDef Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * mvpolyPolyMvpolyDef Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (h_log_le_hyp_288 b)
    refine ⟨mul_mem S.val_fld_6744 h1, ?_⟩
    rw [matrix_linear_prop_lem_644 O φ S.val_fld_6744 h1, (artin_galois_iff_lem_356 S.hφ S.val_fld_6744).2 S.prop_fld_54, zero_mul]
  have h_eq_hyp_6706 : ∀ a, g a / (∏ k, u a k) * mvpolyPolyMvpolyDef (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (h_eq_hyp_1476 a)
  rw [matrix_linear_eq_lem_3936 O φ (sum_eq_lem_2100 O φ _ h_eq_hyp_6706).1 (sum_eq_lem_2100 O φ _ fun b => (hβ b).1).1, (sum_eq_lem_2100 O φ _ h_eq_hyp_6706).2,
    (sum_eq_lem_2100 O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrix_linear_prop_lem_644 O φ (hA a).1 (h_eq_hyp_1476 a), (hA a).2, matrix_linear_eq_lem_8210 S J (u a) (h_mem_hyp_922 a)]

end CoreArithmeticNs1386

end MatrixLinearAppendNs

theorem MatrixLinearAppendNs : IsMatrixLinearEqPred518 := by
  intro h_step_hyp_53560 h_step_hyp_38680 h_step_hyp_13458 h_step_hyp_56834 h_eq_hyp_244 h_step_hyp_53930 K _ _ X p t O D z c y i h_step_hyp_20934 matrix_linear_mem_lem_1702 h_step_hyp_56208 hD h_mem_hyp_2126 prop_fld_2140
    hu diff_on_diff_exists_lem_8
  obtain ⟨val_fld_5022, h_eq_hyp_8246, nat_deg_lt_fld_2⟩ := h_step_hyp_53560 ℂ K X O h_step_hyp_56208
  have prop_fld_54 : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : IsValExistsPred2 O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := nat_deg_lt_fld_2.2 a ha
    have h1 : O.valuation h_eq_hyp_8246 < 1 := (nat_deg_lt_fld_2.1.2 h_eq_hyp_8246).2 le_rfl
    have e : O.valuation h_eq_hyp_8246 = O.valuation (z i) :=
      le_antisymm ((hu.2 h_eq_hyp_8246).1 h1) ((nat_deg_lt_fld_2.1.2 (z i)).1 prop_fld_54)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, h_step_hyp_47476, h_step_hyp_54146, h_step_hyp_14318, h_step_hyp_21312, hD'⟩ :=
    h_step_hyp_53930 ℂ K X (p + 1) O D (fun l => ⟨z l, h_mem_hyp_2126 l⟩) i prop_fld_2140 matrix_linear_mem_lem_1702 h_step_hyp_56208 hD hu
  have S : MatrixLinearAppendNs.ConvexMeasureNs30 O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      nat_deg_lt_fld_2 := hu.1
      val_fld_6744 := h_mem_hyp_2126 i
      prop_fld_54 := prop_fld_54
      prop_fld_2140 := prop_fld_2140
      hD' := fun a w hw => by
        rw [MatrixLinearAppendNs.matrix_linear_eq_lem_6814 O φ _ hw, MatrixLinearAppendNs.matrix_linear_eq_lem_6814 O φ _ (prop_fld_2140 _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, matrix_linear_exists_lem_712, h_step_hyp_11454, hg1, h_step_hyp_16280, h_eq_hyp_6882⟩ :=
    h_eq_hyp_244 ℂ K p O O (z i) (sum_eq_lem_32 ℂ c y) hdisc (diff_on_diff_exists_lem_8 O val_fld_5022)
  have h_mem_hyp_922 : ∀ a k, u1 a k ∈ O := fun a k => MatrixLinearAppendNs.polynomial_rings_eq_zero_of_val_lem ((hg1 a).2 k)
  have h_log_hyp_390 : CoreArithmeticNs2582 (sum_eq_lem_32 ℂ (fun a => MatrixLinearAppendNs.ev O φ (g1 a) /
      ∏ k, MatrixLinearAppendNs.ev O φ (u1 a k)) (fun a k => MatrixLinearAppendNs.ev O φ (u1 a k))) := by
    intro V hV
    have zmodDef_324 : ∀ a : ℂ, algebraMap ℂ K a ∈ MatrixLinearAppendNs.comp O φ hφ V := fun a =>
      ⟨val_fld_5022 a, by rw [MatrixLinearAppendNs.matrix_linear_eq_lem_6814 O φ _ (val_fld_5022 a), h_step_hyp_47476]; exact hV a⟩
    obtain ⟨s2, s2', g2, core_arithmetic_eq_lem_20322, h_eq_hyp_9582, h_le_hyp_5392, hg2, h_step_hyp_56412, h_step_hyp_19594⟩ :=
      h_eq_hyp_244 ℂ K p O (MatrixLinearAppendNs.comp O φ hφ V) (z i) (sum_eq_lem_32 ℂ c y) hdisc
        (diff_on_diff_exists_lem_8 _ zmodDef_324)
    have h_val_mem_hyp : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (core_arithmetic_eq_lem_20322 a k) = 1 := fun a =>
      ⟨((MatrixLinearAppendNs.polynomial_rings_iff_lem_332 O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have h_val_mem_hyp_6 : ∀ a, h_eq_hyp_9582 a ∈ O ∧ ∀ k, O.valuation (h_le_hyp_5392 a k) = 1 := fun a =>
      ⟨((MatrixLinearAppendNs.polynomial_rings_iff_lem_332 O φ hφ V _).1 (h_step_hyp_56412 a).1).1, (h_step_hyp_56412 a).2⟩
    have heq : sum_eq_lem_32 ℂ (fun a => MatrixLinearAppendNs.ev O φ (g1 a) /
        ∏ k, MatrixLinearAppendNs.ev O φ (u1 a k)) (fun a k => MatrixLinearAppendNs.ev O φ (u1 a k)) =
        sum_eq_lem_32 ℂ (fun a => MatrixLinearAppendNs.ev O φ (g2 a) / ∏ k, MatrixLinearAppendNs.ev O φ (core_arithmetic_eq_lem_20322 a k))
          (fun a k => MatrixLinearAppendNs.ev O φ (core_arithmetic_eq_lem_20322 a k)) := by
      refine ((h_step_hyp_38680 ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), h_mem_hyp_2126 _⟩) h_step_hyp_21312 (fun J _ => ?_)
      exact (MatrixLinearAppendNs.matrix_linear_prop_of_val_prod_lem S h_step_hyp_38680 c y g1 u1 matrix_linear_exists_lem_712 h_step_hyp_11454 hg1 h_step_hyp_16280 h_eq_hyp_6882 J).symm.trans
        (MatrixLinearAppendNs.matrix_linear_prop_of_val_prod_lem S h_step_hyp_38680 c y g2 core_arithmetic_eq_lem_20322 h_eq_hyp_9582 h_le_hyp_5392 h_val_mem_hyp h_val_mem_hyp_6 h_step_hyp_19594 J)
    rw [heq]
    exact ⟨s2, fun a => MatrixLinearAppendNs.ev O φ (g2 a), fun a k => MatrixLinearAppendNs.ev O φ (core_arithmetic_eq_lem_20322 a k),
      fun a => ((MatrixLinearAppendNs.polynomial_rings_iff_lem_332 O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have h_eq_hyp_5166 := h_step_hyp_20934 κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), h_mem_hyp_2126 _⟩) h_step_hyp_54146 h_step_hyp_14318 h_log_hyp_390
    h_step_hyp_21312
  have happ := h_eq_hyp_6882.trans (MatrixLinearAppendNs.matrix_linear_eq_lem_10828 _ _ _ _).symm
  have hsrc : combinatorics_graph_lt_lem_2 D c y = combinatorics_graph_lt_lem_2 D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => matrix_linear_exists_lem_712 a / ∏ k, h_step_hyp_11454 a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) h_step_hyp_11454) := by
    rw [← h_step_hyp_56834 ℂ K (p + 1) t D z c y hD, ← h_step_hyp_56834 ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(h_step_hyp_13458 ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, MatrixLinearAppendNs.matrix_linear_eq_lem_11484]
  refine add_mem ?_ ?_
  · show ∑ a, mvpolyPolyMvpolyDef D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have h_abs_hyp_36 : ∀ a, mvpolyPolyMvpolyDef D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (mvpolyPolyMvpolyDef (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have core_arithmetic_eq_lem_15176 : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using MatrixLinearAppendNs.val_prod_ne_zero_lem ((hg1 a).2 k)
      have h := MatrixLinearAppendNs.prod_eq_lem_184 D (g1 a) _ core_arithmetic_eq_lem_15176
      rw [Fin.prod_cons] at h
      rw [h, MatrixLinearAppendNs.matrix_linear_eq_lem_1426 D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [h_abs_hyp_36]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => MatrixLinearAppendNs.matrix_linear_mem_lem_1536 (hg1 a).1 (h_mem_hyp_922 a)
    have h_le_hyp_3340 : ∀ a, mvpolyPolyMvpolyDef (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        MatrixLinearAppendNs.ev O φ (mvpolyPolyMvpolyDef (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        mvpolyPolyMvpolyDef D' (Fin.cons (MatrixLinearAppendNs.ev O φ (g1 a)) fun k => MatrixLinearAppendNs.ev O φ (u1 a k)) /
          ∏ k, MatrixLinearAppendNs.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := MatrixLinearAppendNs.matrix_linear_ne_zero_of_val_lem hφ
        (MatrixLinearAppendNs.matrix_linear_mem_lem_1872 _ (fun r => prop_fld_2140 _) _ (hcons a))
        (MatrixLinearAppendNs.val_prod_eq_lem _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := MatrixLinearAppendNs.matrix_linear_eq_lem_8210 S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (MatrixLinearAppendNs.prod_eq_lem_182 O φ _ (h_mem_hyp_922 a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := MatrixLinearAppendNs.sum_eq_lem_2100 O φ _ fun a => (h_le_hyp_3340 a).1
    have witt_subspace_eq_zero_lem_174 : MatrixLinearAppendNs.ev O φ (∑ a, mvpolyPolyMvpolyDef (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← h_eq_hyp_5166]
      unfold combinatorics_graph_lt_lem_2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(h_le_hyp_3340 a).2]
      have coeff_ne_zero_of_val_lem : ∀ k, MatrixLinearAppendNs.ev O φ (u1 a k) ≠ 0 := fun k =>
        (MatrixLinearAppendNs.matrix_linear_ne_zero_of_val_lem hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (MatrixLinearAppendNs.prod_eq_lem_184 D' _ _ coeff_ne_zero_of_val_lem).symm
    have hlt := (MatrixLinearAppendNs.artin_galois_iff_lem_356 hφ hsum.1).1 witt_subspace_eq_zero_lem_174
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, mvpolyPolyMvpolyDef D (Fin.cons (matrix_linear_exists_lem_712 b / ∏ k, h_step_hyp_11454 b k) (h_step_hyp_11454 b)) ∈ O
    refine sum_mem fun b _ => ?_
    have core_arithmetic_eq_lem_15176 : ∀ k, h_step_hyp_11454 b k ≠ 0 := fun k => MatrixLinearAppendNs.val_prod_ne_zero_lem ((h_step_hyp_16280 b).2 k)
    rw [MatrixLinearAppendNs.prod_eq_lem_184 D (matrix_linear_exists_lem_712 b) (h_step_hyp_11454 b) core_arithmetic_eq_lem_15176]
    exact (MatrixLinearAppendNs.matrix_linear_ne_zero_of_val_lem hφ (MatrixLinearAppendNs.matrix_linear_mem_lem_1872 D prop_fld_2140 _
      (MatrixLinearAppendNs.matrix_linear_mem_lem_1536 (h_step_hyp_16280 b).1 fun k => MatrixLinearAppendNs.polynomial_rings_eq_zero_of_val_lem ((h_step_hyp_16280 b).2 k)))
      (MatrixLinearAppendNs.val_prod_eq_lem _ (h_step_hyp_16280 b).2)).2.2.1


end Arithmetic2.PolynomialRingsNs1682
