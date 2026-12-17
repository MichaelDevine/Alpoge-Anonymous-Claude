module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

namespace AuxNs6893

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem aux_le_lem_8671 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem aux_le_lem_8078 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_1198 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (aux_sym_5016 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem aux_le_lem_9459 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (aux_le_lem_8078 hG (G^[i] b))

theorem aux_le_lem_7166 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (aux_le_lem_5421 hL.1 hi le_rfl).trans (hL.2 b)

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : aux_sym_6190 e t) :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx


theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem mvpoly_lem_307 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) := by
  refine ⟨(aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_sym_6705 P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.mvpoly_le_lem_128 P i
  change aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P ≤ 2 ^ g := hP.2
  calc aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (pderiv i P) ≤ P.totalDegree * aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_6400 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold aux_sym_5167.V.AuxStruct13.val
  simp [h]

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem z.A)]
  exact map_zero z.φ

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem sum_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [aux_sym_6400 z hm]
  simp_rw [aux_sym_6400 z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem aux_sym_10227 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let h_step_20475 : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval h_step_20475 P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [aux_sym_6400 z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval h_step_20475 P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, aux_sym_6400 z (hw i)]

theorem det_eq_of_matrix_lem_29 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let aux_sym_10643 : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((aux_sym_10643.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [aux_sym_6400 z hm]
  have : (⟨M.det, hm⟩ : z.A) = aux_sym_10643.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [aux_sym_10643, aux_sym_6400 z (hM i j)]

theorem aux_sym_63 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← aux_lem_585 z hy hy', mul_inv_cancel₀ h0, aux_lem_319]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem aeval_eq_of_derivation_lem_3 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem le_of_number_field_lem_70 {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem finrank_eq_lem_51 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem log_le_of_number_field_lem_36 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def aux_sym_268 {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem aux_injective_lem_351 {n : ℕ} {ν : Type} (p : ν) : Function.Injective (aux_sym_268 (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [aux_sym_268]

theorem mvpoly_eq_zero_of_option_lem_4 {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (aux_sym_268 p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [aux_sym_268]

theorem of_derivation_mvpoly_lem_3 {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (aux_sym_1508 : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (h_step_35907 : ∀ s t, aux_sym_1508 s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : aux_sym_5167.V.AuxStruct13 K F) (hξ : ∀ l, ξ l ∈ z.A) (aux_sym_2511 : ∀ s l, aux_sym_1508 s (ξ l) ∈ z.A)
    (h_step_4656 : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    AuxNs332 ρ (fun l => z.val (ξ l)) fun s l => z.val (aux_sym_1508 s (ξ l)) := by
  refine ⟨fun i => ?_, h_step_4656, fun s t => ?_, fun s i => ?_⟩
  · rw [← (aux_sym_10227 z ξ hξ (ρ i)).2, hρ i, aux_sym_290]
  · show z.val (aux_sym_1508 s (ξ (Sum.inl t))) = _
    rw [h_step_35907 s t]
    by_cases h : s = t
    · subst h; simp [aux_lem_319]
    · simp [Ne.symm h, h, aux_sym_290]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (aux_sym_10227 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * aux_sym_1508 s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (aux_sym_2511 s l)
    have key := sum_lem_4 z Finset.univ _ hm
    rw [← aeval_eq_of_derivation_lem_3, hρ i, map_zero, aux_sym_290] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_lem_585 z (hp l) (aux_sym_2511 s l), (aux_sym_10227 z ξ hξ _).2, mul_comm]

theorem aux_sym_2085 {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : aux_sym_5167.V.AuxStruct13 K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (aux_sym_268 i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (aux_sym_268 i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = aux_sym_268 i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (aux_injective_lem_351 i), aeval_rename,
        (aux_sym_10227 z (ξ ∘ aux_sym_268 i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, mvpoly_eq_zero_of_option_lem_4 (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem aux_le_lem_802 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_12252 {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (aux_sym_1508 : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : aux_sym_5167.V.AuxStruct13 K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (aux_sym_2511 : ∀ s t, aux_sym_1508 s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => aux_sym_1508 j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (aux_sym_1508 s (ξ l))) I =
        z.val (Matrix.of fun i j => aux_sym_1508 j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => aux_sym_1508 j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (aux_sym_2511 j i) (hinv i)
  refine ⟨(det_eq_of_matrix_lem_29 z _ hM).1, ?_⟩
  rw [(det_eq_of_matrix_lem_29 z _ hM).2, matrixDetDef_2, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [aux_lem_585 z (aux_sym_2511 t s) (hinv s), (aux_sym_63 z (hA s) (hinv s) (h0 s)).2]

theorem sum_le_lem_283 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (h_step_54353 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (le_of_number_field_lem_70 X h_step_54353 m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [finrank_eq_lem_51]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end AuxNs6893

open AuxNs6893 in
theorem aux_lem_8044 : AuxNs5156 := by
  intro G G' h_step_35702 hL hR hF g P T B _ u h_step_55255 h_step_13557 hB hu aux_sym_5952
  classical
  obtain ⟨h_step_22263, h_step_27887, -, -, -, -, h_step_49297, h_step_3627, -⟩ := hL
  have hG : aux_sym_8606 G := h_step_35702.1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_step_55255.2.1 }
  have hx : ∀ b, aux_sym_9536 g E.y (P.x b) := h_step_55255.2.2.1
  have hT : Function.Injective T := h_step_55255.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := h_step_55255.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := h_step_55255.1; omega
  have hg2 : g + 2 ≤ G g := aux_le_lem_8671 hG g
  have h_step_28395 : G g + 2 ≤ G (G g) := aux_le_lem_8671 hG (G g)
  have h_step_25071 : G (G g) + 2 ≤ G (G (G g)) := aux_le_lem_8671 hG (G (G g))
  have h_step_20240 : G (G (G g)) + 2 ≤ G (G (G (G g))) := aux_le_lem_8671 hG (G (G (G g)))
  have h_step_35209 : ∀ β i, aux_sym_9536 (G g) E.y (u β i) := fun β i =>
    (h_step_27887 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    aux_sym_5952 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_step_17208 h_step_8187 using fun p : B × Fin P.n => h_step_49297 E (G g) (u p.1 p.2) (h_step_35209 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have h_step_50772 : ∀ p, ξ ∘ aux_sym_268 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (aux_sym_268 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, h_step_50772]
    exact h_step_17208 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := aux_le_lem_802 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_step_7438 : ∀ l, aux_sym_9536 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact aux_sym_10705 (aux_sym_5016 hG g) (hx (T t))
    · exact h_step_35209 p.1 p.2
  obtain ⟨h_step_46772, h_step_36191, h_step_43670⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => aux_sym_10705 (aux_sym_5016 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_step_7438 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.intermediate_field_fld_3]
      exact IntermediateField.mem_top)

  have aux_sym_7299 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → aux_sym_9536 (G^[k] g) E.y f → aux_sym_9536 (G' g) E.y f :=
    fun hk hf => aux_sym_10705 (aux_le_lem_7166 h_step_35702 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, aux_sym_9536 k E.y f → aux_sym_9536 (G k) E.y f⁻¹ :=
    fun hf => (h_step_22263 E _ _ _ hf hf).2.2.2.1
  have h_step_10585 : ∀ s (p : B × Fin P.n), aux_sym_9536 (G (G (G g))) E.y (P.aux_sym_1508 s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → aux_sym_9536 (G (G g)) E.y (m : P.K) := fun m hm =>
      (h_step_22263 E _ _ _ (h_step_35209 p.1 p.2) (h_step_35209 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine h_step_3627 E (G (G g)) (P.aux_sym_1508 s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (aux_sym_10705 (aux_sym_5016 hG _) (h_step_35209 p.1 p.2))
    show aux_sym_9536 (G (G g)) E.y (P.aux_sym_1508 s (P.x (T l)))
    rw [h_step_13557 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_step_42791 : ∀ β, aux_sym_9536 (G^[6] g) E.y (P.aux_sym_10671 (u β))⁻¹ := by
    intro β
    have h_step_1308 : ∀ i j, aux_sym_9536 (G (G (G (G g)))) E.y (P.aux_sym_1508 j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (h_step_22263 E _ _ _ (h_step_10585 j (β, i))
        (aux_sym_10705 (aux_sym_5016 hG _) (hInv (h_step_35209 β i)))).2.1
    have aux_sym_6395 := (h_step_27887 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.aux_sym_1508 j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_step_1308
    exact hInv aux_sym_6395
  have h_step_22712 : ∀ p : B × Fin P.n, aux_sym_9536 (G^[5] g) E.y (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((h_step_27887 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ aux_sym_268 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, aux_sym_6714 (aux_le_lem_8078 hG _) (mvpoly_lem_307 (hQb p) none),
        aux_sym_413 _, by simp, by simp⟩)
    rw [h_step_50772]
    cases o with
    | none => exact aux_sym_10705 ((aux_sym_5016 hG _).trans (aux_sym_5016 hG _)) (h_step_35209 p.1 p.2)
    | some t => exact aux_sym_10705 (aux_le_lem_5421 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let aux_sym_2639 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let aux_sym_6929 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.aux_sym_1508 q.1 (u q.2.1 q.2.2)
  let aux_sym_3065 := Finset.univ.image fun β => (P.aux_sym_10671 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p)))⁻¹
  refine ⟨h_step_46772 ∪ Finset.univ.image ξ ∪ aux_sym_2639 ∪ aux_sym_6929 ∪ aux_sym_3065 ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_step_36191.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have aux_sym_10146 : aux_sym_2639.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have aux_sym_10046 : aux_sym_6929.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact aux_le_lem_802 hG (by omega) (by omega))
    have aux_sym_4544 : aux_sym_3065.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have aux_sym_6327 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_step_46772 ∪ Finset.univ.image ξ ∪ aux_sym_2639 ∪ aux_sym_6929 ∪ aux_sym_3065 ∪ E6).card ≤
        h_step_46772.card + (Finset.univ.image ξ).card + aux_sym_2639.card + aux_sym_6929.card + aux_sym_3065.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have aux_sym_10106 : 6 * G (G g) ≤ G (G (G g)) := aux_le_lem_802 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := aux_le_lem_7166 h_step_35702 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, aux_sym_2639, aux_sym_6929, aux_sym_3065, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact aux_sym_7299 (k := 2) (by norm_num) (h_step_36191.2 f hf)
    · exact aux_sym_7299 (k := 1) (by norm_num) (h_step_7438 l)
    · exact aux_sym_7299 (k := 2) (by norm_num) (hInv (h_step_35209 p.1 p.2))
    · exact aux_sym_7299 (k := 3) (by norm_num) (h_step_10585 q.1 q.2)
    · exact aux_sym_7299 (by norm_num) (h_step_42791 β)
    · exact aux_sym_7299 (by norm_num) (h_step_22712 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_step_46772 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ aux_sym_2639 ∨ f ∈ aux_sym_6929 ∨ f ∈ aux_sym_3065 ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_step_50307 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_step_55331 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_step_54880 : ∀ s l, P.aux_sym_1508 s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.aux_sym_1508 s (P.x (T t)) ∈ z.A
      rw [h_step_13557 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_step_14430 : ∀ β, (P.aux_sym_10671 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_step_31429 : ∀ p, (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_step_40344 : ∀ p, z.val (aeval (ξ ∘ aux_sym_268 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (aux_sym_63 z (aux_sym_10227 z (ξ ∘ aux_sym_268 p) (fun o => h_step_50307 _) _).1 (h_step_31429 p) (by rw [h_step_50772]; exact h_step_8187 p)).1
  have htan := of_derivation_mvpoly_lem_3 (fun s => P.aux_sym_1508 s) ξ ρ hρ (fun s t => h_step_13557 t s) z h_step_50307 h_step_54880
    (aux_sym_2085 ξ Q z h_step_50307 h_step_40344)
  have aux_sym_7917 : ∀ p, aux_sym_388 (G (G (G g))) (ρ p) := fun p =>
    aux_sym_10023 (aux_injective_lem_351 p) (aux_sym_6714 (aux_sym_5016 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) aux_sym_7917 F _ _ htan with hex | hineq
  · exact Or.inl (aux_lem_7501 (aux_le_lem_7166 h_step_35702 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.aux_sym_10671 (u β)) ∈ z.A ∧ matrixDetDef_2 (fun l => z.val (ξ l))
      (fun s l => z.val (P.aux_sym_1508 s (ξ l))) (I β) = z.val (P.aux_sym_10671 (u β)) := fun β =>
    aux_lem_12252 (fun s => P.aux_sym_1508 s) ξ z (I β) (fun t => hu0 β t) (fun t => h_step_50307 _) (fun t => h_step_55331 (β, t))
      (fun s t => h_step_54880 s _)
  have aux_sym_8036 : ∀ β, matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (P.aux_sym_1508 s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (aux_sym_63 z (hfr β).1 (h_step_14430 β) (aux_sym_5952 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => aux_sym_8036 (a w)) (fun w => aux_sym_8036 (b w))
  have heq : aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b =
      aux_sym_5267 (matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (P.aux_sym_1508 s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.aux_sym_10671 (u β))) =
        fun β => matrixDetDef_2 (fun l => z.val (ξ l)) (fun s l => z.val (P.aux_sym_1508 s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (aux_le_lem_1198 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := sum_le_lem_283 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, aux_lem_319]) (G (G g)) g (G (G (G g)))
    (fun l => h_step_43670 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have h_step_10543 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := aux_le_lem_5421 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := aux_le_lem_5421 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (aux_le_lem_9459 hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := aux_le_lem_5421 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (aux_le_lem_9459 hG h4 h3).trans (aux_le_lem_7166 h_step_35702 (by norm_num) _)
  have h_step_38769 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast h_step_10543
  have aux_sym_9303 := log_le_of_number_field_lem_36 F
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [auxDef_4561]
  nlinarith

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
