module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.WittSubspaceNs1084WittSubspaceExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs1084 Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190

namespace WittSubspaceNs774

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 g p) (hg : g ≤ g') :
    Bounded2 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  simp [support_one, Nat.one_le_two_pow]

theorem witt_subspace_le_of_mvpoly_poly_lem_30 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) {F : Type} [Field F]
    [NumberField F] (w : InfinitePlace F) (ξ : σ → F) (hξ : ∀ j, w (ξ j) ≤ 1) : w (aeval ξ p) ≤ (2 ^ g : ℕ) := by
  have h_abs_hyp_36 : ∀ v, w (aeval ξ (monomial v (p.coeff v))) ≤ ((p.coeff v).natAbs : ℝ) := by
    intro v
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, inf_place_abs_eq_lem_2]
    have h1 : w (v.prod fun n e => ξ n ^ e) ≤ 1 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun n _ => by
        rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ n)
    calc |((p.coeff v : ℤ) : ℝ)| * w (v.prod fun n e => ξ n ^ e) ≤ |((p.coeff v : ℤ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = ((p.coeff v).natAbs : ℝ) := by rw [mul_one, Nat.cast_natAbs, Int.cast_abs]
  calc w (aeval ξ p) = w (∑ v ∈ p.support, aeval ξ (monomial v (p.coeff v))) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
    _ ≤ ∑ v ∈ p.support, w (aeval ξ (monomial v (p.coeff v))) := w.1.sum_le _ _
    _ ≤ ∑ v ∈ p.support, ((p.coeff v).natAbs : ℝ) := Finset.sum_le_sum fun v _ => h_abs_hyp_36 v
    _ ≤ (2 ^ g : ℕ) := by rw [← Nat.cast_sum]; exact_mod_cast hp.2

abbrev artinGaloisDef_576 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : ArtinGaloisNs758 :=
  { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h }

theorem witt_subspace_exists_of_mvpoly_poly_lem_4 (P : Pair) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : mvpolyPolyDef_1186 P 0 p = aeval P.x p := by
  simp only [mvpolyPolyDef_1186, P.x_zero, div_one]

theorem sum_exists_lem_156 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f) :
    ∃ t, C.artin_galois_eq_lem_7100 t = 0 ∧ aeval P.x (C.s t) ≠ 0 := by
  by_contra h
  push Not at h
  have hp := C.partition 0
  rw [Finset.sum_eq_zero] at hp
  · exact (Nat.cast_ne_zero.2 C.den_pos.ne') hp.symm
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [witt_subspace_exists_of_mvpoly_poly_lem_4, map_mul, h t ht.2, mul_zero]

theorem sum_prod_eq_lem_14 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f) {t : Fin C.convexMeasureDef_460}
    (ht : C.artin_galois_eq_lem_7100 t = 0) (hs : aeval P.x (C.s t) ≠ 0) (i : Fin N) :
    f i = (aeval P.x (C.s t))⁻¹ * ∑ a, aeval P.x (C.c t i a) * ∏ l, P.matrixDetDef_90 (C.u t a l) := by
  have he := C.expand t i
  simp only [ht, witt_subspace_exists_of_mvpoly_poly_lem_4, P.x_zero, one_pow, div_one] at he
  rw [← he, inv_mul_cancel_left₀ hs]

theorem matrix_det_sum_eq_lem_8 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) :
    ∑ a, v a = (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K)).det + -1 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem core_arithmetic_eq_lem_5406 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) (a b : ι) :
    (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K) : Matrix ι ι K) a b =
      ((if a = b then 1 else 0 : ℤ) : K) + v a := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
  split_ifs <;> simp

theorem matrix_det_prod_eq_lem_66 {μ K : Type} [Fintype μ] [DecidableEq μ] [Field K] (c : K) (J : μ → K) :
    c * ∏ l, J l = (Matrix.diagonal fun o : Option μ => o.elim c J).det := by
  rw [Matrix.det_diagonal, Fintype.prod_option]
  rfl


theorem card_le_of_matrix_lem_2 {M N p t m n g B : ℕ} (hM : M ≤ g) (hN : N ≤ g) (hp : p ≤ g) (ht : t ≤ g) (hm : m ≤ g)
    (hn : n ≤ g + 1) (hB : g + 2 ≤ B) (val_fld_3474 : 4 ≤ B) :
    M + 1 + (M + 1) + (N + 2 + (p * (t * m) + p * (t * m) + (p * (t * (m * n)) + p * (t * (m * n))))) ≤
      B ^ 6 := by
  have h1 : p * (t * m) ≤ B * B * B := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : p * (t * (m * n)) ≤ B * B * B * B := by
    rw [show p * (t * (m * n)) = p * (t * m) * n by ring]; exact Nat.mul_le_mul h1 (by omega)
  have h3 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : B ≤ B * B * B * B := by nlinarith
  have h5 : 8 * (B * B * B * B) ≤ B ^ 6 := by
    have : 8 ≤ B * B := by nlinarith
    calc 8 * (B * B * B * B) ≤ B * B * (B * B * B * B) := Nat.mul_le_mul_right _ this
      _ = B ^ 6 := by ring
  omega

theorem matrix_linear_prop_of_poly_inj_lem {x d p t g B : ℕ} (hx : x ≤ B * B * B) (hd : d ≤ B) (hp : p ≤ B) (ht : t ≤ B) (hg : 2 ^ g ≤ B)
    (val_fld_3474 : 4 ≤ B) : x + d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B ^ 6 := by
  have h1 : p * t * 2 ^ g * 2 ^ g ≤ B * B * B * B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp ht) hg) hg
  have h2 : d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B * (B * B * B * B + 1) := Nat.mul_le_mul hd (by omega)
  have e : B ^ 6 = B * (B * B * B * B * B) := by ring
  have h3 : B * B * B ≤ B * B * B * B * B :=
    calc B * B * B = B * B * B * 1 := (mul_one _).symm
      _ ≤ B * B * B * (B * B) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = B * B * B * B * B := by ring
  have h4 : B ≤ B * B * B * B * B := by nlinarith
  have h5 : 4 * (B * B * B * B * B) ≤ B * (B * B * B * B * B) := Nat.mul_le_mul_right _ val_fld_3474
  have core_arithmetic_eq_lem_23628 : B * (B * B * B * B + 1) = B * B * B * B * B + B := by ring
  rw [e]
  omega

theorem core_arithmetic_le_lem_5868 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {B : ℕ} (val_fld_3474 : 4 ≤ B) : B ^ 6 ≤ G B :=
  calc B ^ 6 ≤ B ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ G B := hG.2 B

end WittSubspaceNs774

open WittSubspaceNs774 in
theorem witt_subspace_eq_lem_1942 : IsWittSubspaceEqPred1298 := by
  classical
  intro G G' hL hS g P T m k N f C hf hP hD hC
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩ := hS
  obtain ⟨h_step_hyp_55074, hGG'⟩ := hL
  have hle : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h_step_hyp_55074.2 b)
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij =>
    Monotone.monotone_iterate_of_le_map h_step_hyp_55074.1 (hle g) hij
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hB : (g + 2) ^ (g + 2) ≤ G g := h_step_hyp_55074.2 g
  have val_fld_2436 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans hB
  have val_fld_3474 : 4 ≤ G g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hBg : 2 ^ g ≤ G g :=
    ((Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) g).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hB
  have hg2 : ∀ {i}, 1 ≤ i → g + 2 ≤ G^[i] g := fun hi => val_fld_2436.trans (hmono hi)
  have htop : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99)).trans (hGG' g)
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := artinGaloisDef_576 P T hind
  have hx : ∀ b, AlgOfSize g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a → i ≤ j → AlgOfSize (G^[j] g) (P.x ∘ T) a :=
    fun h hij => artin_galois_prop_lem_3028 h (hmono hij)
  have hx0 : ∀ i, AlgOfSize (G^[i] g) (P.x ∘ T) (P.x 0) := fun i => up (i := 0) (hx 0) (Nat.zero_le i)
  have add : ∀ {i} {a b : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a → AlgOfSize (G^[i] g) (P.x ∘ T) b →
      AlgOfSize (G^[i + 1] g) (P.x ∘ T) (a + b) := fun ha hb => by rw [← hs]; exact (h_mem_hyp_2498 E _ _ _ ha hb).1
  have mul : ∀ {i} {a b : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a → AlgOfSize (G^[i] g) (P.x ∘ T) b →
      AlgOfSize (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by rw [← hs]; exact (h_mem_hyp_2498 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, AlgOfSize (G^[i] g) (P.x ∘ T) a → AlgOfSize (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (h_mem_hyp_2498 E _ _ _ ha ha).2.2.2.1
  have IsAbelianHeightsLePred24 : ∀ i (c : ℤ), c.natAbs ≤ 1 → AlgOfSize (G^[i + 1] g) (P.x ∘ T) (c : P.K) := fun i c hc => by
    rw [← hs]; exact (h_mem_hyp_2498 E _ _ _ (hx0 i) (hx0 i)).2.2.2.2.2 c (hc.trans Nat.one_le_two_pow)
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K), Fintype.card ι ≤ G^[i] g →
      (∀ a b, AlgOfSize (G^[i] g) (P.x ∘ T) (A a b)) → AlgOfSize (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (h_step_hyp_56674 E _ _).2 A hc hA
  have poly : ∀ p : MvPolynomial (Fin (P.M + 1)) ℤ, Bounded2 g p → AlgOfSize (G^[1] g) (P.x ∘ T) (aeval P.x p) :=
    fun p hp => by
      rw [Function.iterate_one]
      exact (h_step_hyp_56674 E g _).1 P.x _ hx ⟨p, 1, hp, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  have h_mem_hyp_1704 := hC.1
  have hu : ∀ t a l i, AlgOfSize (G^[1] g) (P.x ∘ T) (C.u t a l i) := fun t a l i => by
    rw [Function.iterate_one]; exact (h_step_hyp_56674 E g _).1 P.x _ hx (hC.2.2.2 t a l i)
  have hdy : ∀ j i, AlgOfSize (G^[1] g) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j (P.x (T i))) := fun j i => by
    rw [hD i j]
    split_ifs
    · simpa using IsAbelianHeightsLePred24 0 1 (by norm_num)
    · simpa using IsAbelianHeightsLePred24 0 0 (by norm_num)
  have diff_deriv_eq_lem_12 : ∀ j {a : P.K}, AlgOfSize (G^[1] g) (P.x ∘ T) a → AlgOfSize (G^[2] g) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j a) := fun j a ha => by
    rw [← hs]
    have h1 := hg2 (i := 1) le_rfl
    exact h_step_hyp_12012 E _ (P.deriv_sum_eq_of_coeff_lem j) a ⟨(Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g),
      (Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g), hdy j⟩ ha
  have matrix_eq_zero_lem_168 : ∀ t a l, AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 (C.u t a l)) := fun t a l => by
    unfold Pair.matrixDetDef_90
    have h1 := hg2 (i := 3) (by norm_num)
    refine det _ (by rw [Fintype.card_fin]; omega) fun i j => ?_
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul (diff_deriv_eq_lem_12 j (hu t a l i)) (inv (hu t a l i))
  obtain ⟨t₀, ht₀, hs₀⟩ := sum_exists_lem_156 C
  have h_abs_hyp_36 : ∀ i a, AlgOfSize (G^[5] g) (P.x ∘ T) (aeval P.x (C.c t₀ i a) * ∏ l, P.matrixDetDef_90 (C.u t₀ a l)) :=
    fun i a => by
      rw [matrix_det_prod_eq_lem_66]
      have h1 := hg2 (i := 4) (by norm_num)
      refine det _ (by rw [Fintype.card_option, Fintype.card_fin]; omega) fun o o' => ?_
      rw [Matrix.diagonal_apply]
      split_ifs
      · rcases o with _ | l
        · exact up (poly _ (hC.2.2.1 t₀ i a)) (by norm_num)
        · exact matrix_eq_zero_lem_168 t₀ a l
      · simpa using IsAbelianHeightsLePred24 3 0 (by norm_num)
  have hsum : ∀ i, AlgOfSize (G^[8] g) (P.x ∘ T)
      (∑ a, aeval P.x (C.c t₀ i a) * ∏ l, P.matrixDetDef_90 (C.u t₀ a l)) := fun i => by
    rw [matrix_det_sum_eq_lem_8]
    have h1 := hg2 (i := 6) (by norm_num)
    refine add (det _ (by rw [Fintype.card_fin]; omega) fun a b => ?_) (by simpa using IsAbelianHeightsLePred24 6 (-1) (by norm_num))
    rw [core_arithmetic_eq_lem_5406]
    exact add (IsAbelianHeightsLePred24 4 _ (by split_ifs <;> norm_num)) (h_abs_hyp_36 i a)
  have matrix_eq_lem_1888 : ∀ i, AlgOfSize (G^[9] g) (P.x ∘ T) (f i) := fun i => by
    rw [sum_prod_eq_lem_14 C ht₀ hs₀ i]
    exact mul (up (inv (poly _ (hC.2.1 t₀).1)) (by norm_num)) (hsum i)
  obtain ⟨j₀, prop_fld_236⟩ := P.proper
  let e := (Fintype.equivFin
    {q : Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m // P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m) ⊕ (Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m)) ⊕
      ((Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m × Fin P.n) ⊕ (Fin C.convexMeasureDef_460 × Fin C.sum_eq_lem_2612 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.matrixDetDef_90 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  have hgen : ∀ q, AlgOfSize (G^[10] g) (P.x ∘ T) (gen q) := by
    rintro ((b | b) | (i | c) | (q | q) | (q | q))
    · exact up (i := 0) (hx b) (by norm_num)
    · exact up (inv (i := 0) (hx b)) (by norm_num)
    · exact up (matrix_eq_lem_1888 i) (by norm_num)
    · cases c
      · exact up (inv (poly _ (hP.2.2.2 j₀))) (by norm_num)
      · exact inv (matrix_eq_lem_1888 i₀)
    · exact up (matrix_eq_zero_lem_168 _ _ _) (by norm_num)
    · exact up (inv (matrix_eq_zero_lem_168 _ _ _)) (by norm_num)
    · exact up (hu _ _ _ _) (by norm_num)
    · exact up (inv (hu _ _ _ _)) (by norm_num)
  refine ⟨_, C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, ?_, ⟨?_, ?_⟩, fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  · refine le_trans ?_ ((core_arithmetic_le_lem_5868 h_step_hyp_55074 val_fld_3474).trans htop)
    refine matrix_linear_prop_of_poly_inj_lem ?_ (by omega : C.den ≤ G g) (by omega : C.convexMeasureDef_460 ≤ G g) (by omega : C.sum_eq_lem_2612 ≤ G g) hBg val_fld_3474
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : C.convexMeasureDef_460 ≤ G g) (by omega : C.sum_eq_lem_2612 ≤ G g))
      (by omega : m ≤ G g)
  · refine (Finset.card_image_le.trans ?_).trans ((core_arithmetic_le_lem_5868 h_step_hyp_55074 val_fld_3474).trans htop)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hM := hP.1
    exact card_le_of_matrix_lem_2 (by omega : P.M ≤ g) (by omega : N ≤ g) (by omega : C.convexMeasureDef_460 ≤ g) (by omega : C.sum_eq_lem_2612 ≤ g)
      (by omega : m ≤ g) hn val_fld_2436 val_fld_3474
  · rintro _ hq
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
    exact artin_galois_prop_lem_3028 (hgen q) ((hmono (by norm_num : 10 ≤ 99)).trans (hGG' g))
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have matrix_eq_zero_lem_168 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.matrixDetDef_90 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (abs_ne_zero_lem z (hf i₀) hfi hi₀).2
  choose artinGaloisDef_74 polynomial_rings_le_lem_80 constantH hbF huF using fun w : FinitePlace F =>
    prod_exists_of_fin_place_lem P C z hx hxi hf matrix_eq_zero_lem_168 hu hui hy (R := C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1))
      (Dvd.intro _ rfl) w
  choose core_arithmetic_eq_lem_5630 aI h_exists_hyp_126 h_eq_hyp_5670 using fun w : InfinitePlace F =>
    witt_subspace_exists_of_inf_place_lem P C z hx hxi hf matrix_eq_zero_lem_168 hy (R := C.den * (C.convexMeasureDef_460 * C.sum_eq_lem_2612 * 2 ^ g * 2 ^ g + 1)) w
      (fun t ξ hξ => witt_subspace_le_of_mvpoly_poly_lem_30 (hC.2.1 t).2 w ξ hξ)
      (fun t i a ξ hξ => witt_subspace_le_of_mvpoly_poly_lem_30 (hC.2.2.1 t i a) w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (abs_ne_zero_lem z (matrix_eq_zero_lem_168 _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (abs_ne_zero_lem z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(core_arithmetic_eq_lem_5630 w, aI w, l), h_exists_hyp_126 w l⟩, fun l w => e.symm ⟨(artinGaloisDef_74 w, polynomial_rings_le_lem_80 w, l), constantH w l⟩, ?_, ?_, ?_⟩
  · rw [← (mvpoly_poly_mem_lem_304 z P.x hx (P.g j₀)).2]
    exact (abs_ne_zero_lem z (mvpoly_poly_mem_lem_304 z P.x hx (P.g j₀)).1 hgi prop_fld_236).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using h_eq_hyp_5670 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
