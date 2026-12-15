import Proofs.MatrixLinear.MatrixLinearNs68FinrankLe280

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1042
open MvPolynomial MatrixLinearNs68
open MatrixLinearNs2372.F

variable {A ι : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z Z' : Set A} {V : Set (A → ℂ)} {m m' w w₀ k a b : ℕ} {f s : A → ℂ}
theorem polynomial_rings_ne_zero_lem_320 [Fintype ι] (g : ι → A → ℂ) (h : ∀ i, g i ∈ V) (l : ∀ c : ι → ℂ, (∀ y ∈ Z, ∑ i, c i * g i y = 0) → c = 0)
    (e : m ≤ Fintype.card ι) : IsSumExistsPred28 V Z m := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin m).trans_le e)
  refine ⟨g ∘ j, fun _ => h _, fun c z => funext fun i => ?_⟩
  have := l (Function.extend j c 0) fun y hy => .trans ?_ (z y hy)
  · simpa [j.injective.extend_apply] using congrFun this (j i)
  · refine (Fintype.sum_of_injective j j.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hi]; simp
    · rw [j.injective.extend_apply]; rfl
theorem sum_mem_lem_1812 (h : IsSumExistsPred28 V Z m) (e : m' ≤ m) : IsSumExistsPred28 V Z m' :=
  let ⟨g, a, b⟩ := h; polynomial_rings_ne_zero_lem_320 g a b (by rwa [Fintype.card_fin])
theorem matrix_linear_eq_lem_4472 (h : IsSumExistsPred28 V Z' m) (e : Z' ⊆ Z) : IsSumExistsPred28 V Z m := let ⟨g, a, b⟩ := h; ⟨g, a, fun c z => b c fun y m => z y (e m)⟩
theorem val_iff_lem : finrank_card_le_of_norm_lem V Z m ↔ ¬ IsSumExistsPred28 V Z (m + 1) := by
  refine ⟨fun h h' => absurd (matrix_linear_le_lem_1134 h' h) (by omega), fun h g a => by_contra fun c => h ⟨g, a, fun x z => ?_⟩⟩
  exact by_contra fun n => c ⟨x, n, z⟩
theorem polynomial_rings_prop_lem_1776 (h : finrank_card_le_of_norm_lem V Z m) (e : m ≤ m') (e' : Z' ⊆ Z) : finrank_card_le_of_norm_lem V Z' m' :=
  val_iff_lem.2 fun c => absurd (matrix_linear_le_lem_1134 (matrix_linear_eq_lem_4472 c e') h) (by omega)
theorem matrix_linear_eq_lem_12404 : IsSumExistsPred28 V Z 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩
def ArtinGaloisMemNs (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (f : A → ℂ) : Prop := ∀ k, ∀ g ∈ 𝓕 k, (∀ y ∈ Z, f y * g y = 0) → ∀ y ∈ Z, g y = 0
section
variable (G : PolynomialRingsNs712 𝓕)
include G
theorem polynomial_rings_mem_lem_2 [Fintype ι] {g : ι → A → ℂ} (h : ∀ i, g i ∈ 𝓕 k) (c : ι → ℂ) : (fun y => ∑ i, c i * g i y) ∈ 𝓕 k := by
  have := (core_arithmetic_prop_lem_12 G k).sum_mem (t := Finset.univ) fun i _ => (core_arithmetic_prop_lem_12 G k).smul_mem (c i) (h i)
  exact (funext fun y => by simp : ∑ i, c i • g i = fun y => ∑ i, c i * g i y) ▸ this
theorem matrix_linear_eq_lem_192 (hf : f ∈ 𝓕 w) (n : ArtinGaloisMemNs 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (h : IsSumExistsPred28 (𝓕 k) Z a) (h' : IsSumExistsPred28 (𝓕 (w + k)) Z' b) :
    IsSumExistsPred28 (𝓕 (w + k)) Z (a + b) := by
  obtain ⟨g, g1, g2⟩ := h
  obtain ⟨t, t1, t2⟩ := h'
  refine polynomial_rings_ne_zero_lem_320 (Sum.elim (fun i => f * g i) t) (by rintro (i | i); exacts [G.mul _ _ _ hf _ (g1 i), t1 i]) (fun c l => ?_) (by simp)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply] at l
  have r : (fun i => c (.inr i)) = 0 := t2 _ fun y m => by simpa [z y m] using l y (e m)
  have q : (fun i => c (.inl i)) = 0 := g2 _ (n k _ (polynomial_rings_mem_lem_2 G g1 _) fun y m => by
    have := l y m
    simp only [show ∀ i, c (.inr i) = 0 from congrFun r, zero_mul, Finset.sum_const_zero, add_zero] at this
    rw [Finset.mul_sum, ← this]; exact Finset.sum_congr rfl fun _ _ => by ring)
  funext i; rcases i with i | i
  exacts [congrFun q i, congrFun r i]
theorem up (hf : f ∈ 𝓕 w) (n : ArtinGaloisMemNs 𝓕 Z f) (h : IsSumExistsPred28 (𝓕 k) Z a) (i : ℕ) : IsSumExistsPred28 (𝓕 (i * w + k)) Z a := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [show (i + 1) * w + k = w + (i * w + k) by ring]; exact matrix_linear_eq_lem_192 G hf n (Set.empty_subset _) (by simp) ih matrix_linear_eq_lem_12404
theorem log_card_sum_le_lem (hf : f ∈ 𝓕 w) (n : ArtinGaloisMemNs 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (p : 0 < w₀) (i : ℕ)
    (h : ∀ j ≤ i, IsSumExistsPred28 (𝓕 (j * w * w₀ + k)) Z' b) : IsSumExistsPred28 (𝓕 (i * w * w₀ + k)) Z (i * b) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  induction i with
  | zero => simpa using matrix_linear_eq_lem_12404
  | succ i ih =>
    have q : (i + 1) * w * v.succ + k = w + (v * w + (i * w * v.succ + k)) := by rw [Nat.succ_eq_add_one]; ring
    have := h _ le_rfl
    rw [q] at this ⊢
    rw [add_one_mul]
    exact matrix_linear_eq_lem_192 G hf n e z (up G hf n (ih fun j hj => h j (by omega)) v) this
end

theorem core_arithmetic_prop_lem_2 : PolynomialRingsNs1500 := by
  intro A 𝓕 Z Z' f s w w₀ e δ G l p p₀ hf hs z n
  have c := fun k b (h : IsSumExistsPred28 (𝓕 k) Z' b) i => log_card_sum_le_lem G hf (fun k g m => (n k g m).1) l z p₀ i
    fun j _ => up G hs (fun k g m => (n k g m).2) h (j * w)
  refine ⟨fun d k => val_iff_lem.2 fun h => absurd (matrix_linear_le_lem_1134 (c _ _ h (k + 1)) (d _)) (not_le.2 ?_), fun d => ?_⟩
  · rw [show (k + 1) * w * w₀ + k + 1 = (w * w₀ + 1) * (k + 1) by ring, mul_pow, pow_succ (k + 1)]
    nlinarith
  · refine Set.eq_empty_of_forall_notMem fun y m => absurd (matrix_linear_le_lem_1134 (c 0 1 ⟨fun _ _ => 1, fun _ => G.IsAbelianHeightsLePred24 1, fun a q => ?_⟩ (δ + 1))
      (d _)) (by simp)
    funext i; simpa [Subsingleton.elim i 0] using q y m

theorem MatrixLinearNs1920.nz (h : MatrixLinearNs1920 𝓕 Z) (hf : f ∈ 𝓕 w) (n : ∃ y ∈ Z, f y ≠ 0) : ArtinGaloisMemNs 𝓕 Z f := fun k g m z =>
  (h.2 _ _ _ hf _ m z).resolve_left fun c => let ⟨y, a, b⟩ := n; b (c y a)
theorem matrix_linear_exists_of_deriv_nat_deg_lem : IsMvpolyPolyExistsPred278 := by
  refine fun e => ⟨e.factorial + 3 * e + 4, fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_⟩
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using MatrixLinearNs1920.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := matrix_linear_le_lem_1134 (log_card_sum_le_lem (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (MatrixLinearNs1920.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine sum_mem_lem_1812 (matrix_linear_prop_of_mvpoly_poly_lem_448 G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.IsAbelianHeightsLePred24 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)

theorem IsIntegralExistsPred (U : Submodule ℂ (A → ℂ)) {𝒞 : Set (Set A)} (h : 𝒞.Finite) (n : ∀ C ∈ 𝒞, ∃ t ∈ U, ∃ y ∈ C, t y ≠ 0) :
    ∃ t ∈ U, ∀ C ∈ 𝒞, ∃ y ∈ C, t y ≠ 0 := by
  haveI := h.to_subtype
  choose t a y b c using fun C : 𝒞 => n C C.2
  obtain ⟨x, m, q⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U (fun C => LinearMap.proj (y C)) fun C => ⟨t C, a C, c C⟩
  exact ⟨x, m, fun C hC => ⟨_, b ⟨C, hC⟩, q ⟨C, hC⟩⟩⟩
variable {κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {k₀ : ℕ}
theorem mvpoly_poly_iff_lem_122 (h : Closed2 X V W) : W ⊆ X := by obtain ⟨T, -, rfl⟩ := h; exact Set.sep_subset _ _
section
variable (M : MvpolyPolyStruct204 X θ 𝒯 𝓕 k₀)
include M
theorem deriv_coeff_abs_mem_lem (hf : f ∈ 𝓕 w) : ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous w ∧ ∀ y ∈ X, f y = 0 ↔ eval (θ y) P = 0 := by
  obtain ⟨P, a, b⟩ := M.full w _ (mul_comm w k₀ ▸ tensorPower M.matrixLinearDef_1292 hf k₀)
  exact ⟨P, a, fun y m => by rw [← b y m, Pi.pow_apply, pow_eq_zero_iff M.finrankDef_12.2.1.ne']⟩
theorem IsAbsPropPred2 (hf : f ∈ 𝓕 w) : Closed2 X (polynomial_rings_iff_lem_218 θ) {y ∈ X | f y = 0} := by
  obtain ⟨P, a, b⟩ := deriv_coeff_abs_mem_lem M hf
  exact ⟨{fun y => eval (θ y) P}, by rintro _ rfl; exact ⟨w, P, a, fun _ => trivial, rfl⟩,
    Set.ext fun y => and_congr_right fun m => by simp [b y m]⟩
theorem matrix_linear_exists_lem_1158 (h : Subvariety X (polynomial_rings_iff_lem_218 θ) W) : MatrixLinearNs1920 𝓕 W := ⟨h.2.1, fun _ _ _ a _ b z =>
  (h.2.2 _ _ (IsAbsPropPred2 M a) (IsAbsPropPred2 M b) fun y m => (mul_eq_zero.1 (z y m)).imp (⟨mvpoly_poly_iff_lem_122 h.1 m, ·⟩) (⟨mvpoly_poly_iff_lem_122 h.1 m, ·⟩)).imp
    (fun c _ m => (c m).2) fun c _ m => (c m).2⟩
theorem matrix_linear_exists_lem_824 (hf : f ∈ polynomial_rings_iff_lem_218 θ) : ∃ d, f ∈ 𝓕 (k₀ * d) := by
  obtain ⟨d, P, a, -, rfl⟩ := hf
  exact ⟨d, funext (ev (fun i y => θ y i) P) ▸ convex_measure_mem_lem_12 M.matrixLinearDef_1292 M.finrankDef_12.2.2 a⟩
theorem artin_galois_eq_lem_9530 {𝒞 : Set (Set A)} (h : ∀ C ∈ 𝒞, Subvariety X (polynomial_rings_iff_lem_218 θ) C) (hf : f ∈ 𝓕 w) (n : ∀ C ∈ 𝒞, ∃ y ∈ C, f y ≠ 0) :
    ArtinGaloisMemNs 𝓕 (⋃₀ 𝒞) f := fun k g m z _ ⟨C, a, b⟩ => MatrixLinearNs1920.nz (matrix_linear_exists_lem_1158 M (h C a)) hf (n C a) k g m (fun y c => z y ⟨C, a, c⟩) _ b
theorem polynomial_rings_eq_lem_7060 {Y : Set A} (hY : Closed2 X (polynomial_rings_iff_lem_218 θ) Y) (l : W ⊆ X) (n : ¬ W ⊆ Y) :
    ∃ d, ∀ d' ≥ d, ∃ χ ∈ 𝓕 (k₀ * d'), (∀ y ∈ Y, χ y = 0) ∧ ∃ y ∈ W, χ y ≠ 0 := by
  obtain ⟨T, a, rfl⟩ := hY
  obtain ⟨y, m, q⟩ := Set.not_subset.1 n
  obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨l m, by simpa using c⟩
  obtain ⟨d, hd⟩ := matrix_linear_exists_lem_824 M (a g1)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.finrankDef_12.1.ne y (l m))
  refine ⟨d, fun d' e => ⟨g * (θ · c) ^ (d' - d), ?_, fun x hx => by simp [hx.2 g g1], y, m, mul_ne_zero g2 (pow_ne_zero _ hc)⟩⟩
  rw [show k₀ * d' = k₀ * d + k₀ * (d' - d) by rw [← mul_add, Nat.add_sub_cancel' e]]
  exact M.matrixLinearDef_1292.mul _ _ _ hd _ (tensorPower M.matrixLinearDef_1292 (M.finrankDef_12.2.2 c) _)
end

theorem add (n1 : WittSubspaceWeightNs10) (tensorKronecker : ArtinGaloisStruct496) : IsSumExistsPred106 := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M N W hW inj
  have c := fun i => (n1 _ _ _ (tensorKronecker _ _ _ _ _ M.finrankDef_12.1).1).2.2.1 (W '' {j | j ≠ i}) (Set.toFinite _) (by rintro _ ⟨j, -, rfl⟩; exact (hW j).1)
  choose d hd using fun i => polynomial_rings_eq_lem_7060 M (c i).1 (mvpoly_poly_iff_lem_122 (hW i).1) fun l => by
    obtain ⟨_, ⟨j, a, rfl⟩, b⟩ := (c i).2 _ (hW i) l
    exact a (inj _ _ b).symm
  choose χ x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 using fun i => hd i _ (Finset.le_sup (f := d) (Finset.mem_univ i))
  refine ⟨k₀ * Finset.univ.sup d, fun k m h => ?_⟩
  choose g g1 g2 using h
  refine polynomial_rings_ne_zero_lem_320 (fun p : Σ i, Fin (m i) => g p.1 p.2 * χ p.1) (fun p => M.matrixLinearDef_1292.mul _ _ _ (g1 _ _) _ (x1 _)) (fun a z => ?_) (by simp)
  funext ⟨i, t⟩
  refine congrFun (g2 i (fun t => a ⟨i, t⟩) (MatrixLinearNs1920.nz (matrix_linear_exists_lem_1158 M (hW i)) (x1 i) (core_arithmetic_le_lem_5916 i) _ _ (polynomial_rings_mem_lem_2 M.matrixLinearDef_1292 (g1 i) _) fun y q => ?_)) t
  rw [← z y (Set.mem_iUnion.2 ⟨i, q⟩), Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ n => ?_) (by simp), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring
  · simp [core_arithmetic_le_lem_5742 j y ⟨_, ⟨i, n.symm, rfl⟩, q⟩]

theorem matrix_linear_le_of_abs_lem_4 [Fintype κ] (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (tensorKronecker : ArtinGaloisStruct496) (det_eq_lem_170 : MvpolyPolyIdealStruct100) (M : MvpolyPolyStruct204 X θ 𝒯 𝓕 k₀) {C : Set A} (hC : Subvariety X (polynomial_rings_iff_lem_218 θ) C) (hf : f ∈ 𝓕 w)
    (h : Maximal (fun W => Subvariety X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ {y ∈ C | f y = 0}) W) : dim X (polynomial_rings_iff_lem_218 θ) C ≤ dim X (polynomial_rings_iff_lem_218 θ) W + 1 := by
  obtain ⟨P, p1, p2⟩ := deriv_coeff_abs_mem_lem M hf
  obtain ⟨y, m⟩ := h.1.1.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.finrankDef_12.1.ne y (mvpoly_poly_iff_lem_122 h.1.1.1 m))
  obtain ⟨a, b⟩ := (linear_recurrence_eq_lem_500 _ _ _ _ _ M.finrankDef_12.1).2 c
  obtain ⟨a1, a2, -⟩ := a C hC ⟨y, (h.1.2 m).1, hc⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, T, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := a W h.1.1 ⟨y, m, hc⟩
  have matrix_linear_eq_lem_6810 : ∀ {Y Y' : Set A}, Y ⊆ Y' → mvpolyPolyIdealDef_66 θ c Y' ≤ mvpolyPolyIdealDef_66 θ c Y := fun l =>
    vanishingIdeal_anti_mono (Set.image_mono fun _ q => ⟨l q.1, q.2⟩)
  have hn : ∀ {I J : Ideal _}, I ≤ J → IsAbsMvpolyPolyEqZeroPred X θ J ⊆ IsAbsMvpolyPolyEqZeroPred X θ I := fun l _ q => ⟨q.1, fun R r => q.2 R (l r)⟩
  have le : mvpolyPolyIdealDef_66 θ c C ⊔ Ideal.span {P} ≤ mvpolyPolyIdealDef_66 θ c W := sup_le (matrix_linear_eq_lem_6810 fun _ q => (h.1.2 q).1) (by
    rw [Ideal.span_singleton_le_iff_mem]
    rintro _ ⟨x, ⟨q, -⟩, rfl⟩
    have := matrix_linear_le_lem_2338 p1 (θ x) (θ x c)⁻¹
    rw [show aeval (θ x) P = 0 from (p2 x (mvpoly_poly_iff_lem_122 h.1.1.1 q)).1 (h.1.2 q).2, zero_mul] at this
    exact this)
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Ideal.exists_minimalPrimes_le le
  have l1 := le_sup_left.trans witt_subspace_eq_lem_336.1.2
  obtain ⟨s1, s2⟩ := (b Q ((matrix_linear_eq_lem_6810 (mvpoly_poly_iff_lem_122 hC.1)).trans l1)).2 witt_subspace_eq_lem_336.1.1 ⟨T, polynomial_rings_eq_lem_3516, fun r => polynomial_rings_exists_lem_690 (core_arithmetic_exists_lem_182 r)⟩
  have e := h.eq_of_le ⟨s1, fun x r => ⟨a2 ▸ hn l1 r, (p2 x r.1).2
    (r.2 P (witt_subspace_eq_lem_336.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))) _ p1)⟩⟩ (polynomial_rings_eq_lem_4406 ▸ hn core_arithmetic_exists_lem_182)
  rw [(tensorKronecker _ _ _ _ _ M.finrankDef_12.1).2 C c hC ⟨y, (h.1.2 m).1, hc⟩, (tensorKronecker _ _ _ _ _ M.finrankDef_12.1).2 W c h.1.1 ⟨y, m, hc⟩, e, s2]
  exact det_eq_lem_170 _ _ _ _ a1 witt_subspace_eq_lem_336

theorem ncard_eq_lem_16 (n1 : WittSubspaceWeightNs10) (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (tensorKronecker : ArtinGaloisStruct496) (det_eq_lem_170 : MvpolyPolyIdealStruct100) : NcardStruct4 := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M Z T w w₀ δ e IsConvexMeasureExistsPred82 d hT p p₀ bp
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, -⟩ := n1 _ _ _ (tensorKronecker _ _ _ _ _ M.finrankDef_12.1).1
  generalize hr : dim X (polynomial_rings_iff_lem_218 θ) Z = r at d
  have key : ∀ j e, e + j = r → ∃ Y, Closed2 X (polynomial_rings_iff_lem_218 θ) Y ∧ PolynomialRingsNs64 𝓕 Y e (δ * (w * w₀ + 1) ^ (r * j)) ∧
      (∀ C, Maximal (fun W => Subvariety X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ Y) C → e ≤ dim X (polynomial_rings_iff_lem_218 θ) C) ∧ Y ⊆ Z ∧ ∀ W, dim X (polynomial_rings_iff_lem_218 θ) W ≤ e →
        Maximal (fun W => Subvariety X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0}) W → W ⊆ Y := by
    intro j
    induction j with
    | zero =>
      rintro e rfl
      exact ⟨Z, IsConvexMeasureExistsPred82.1, by simpa using d, fun C h => by rw [h.eq_of_le ⟨IsConvexMeasureExistsPred82, subset_rfl⟩ h.1.2]; exact hr.ge, subset_rfl,
        fun W _ h y m => (h.1.2 m).1⟩
    | succ j ih =>
      intro e he
      obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := ih (e + 1) (by omega)
      obtain ⟨𝒞, hc⟩ : ∃ 𝒞 : Set (Set A), ∀ C, C ∈ 𝒞 ↔ Maximal (fun W => Subvariety X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ Y) C ∧
        ¬ C ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0} := ⟨{C | _}, fun _ => Iff.rfl⟩
      have artin_galois_mem_lem_526 : 𝒞.Finite := (core_arithmetic_le_lem_2850 Y core_arithmetic_le_lem_1694).1.subset fun C h => ((hc C).1 h).1
      have schemesCurvesDef_666 : ∀ C ∈ 𝒞, Subvariety X (polynomial_rings_iff_lem_218 θ) C := fun C h => ((hc C).1 h).1.1.1
      have ul : ⋃₀ 𝒞 ⊆ Y := fun y ⟨C, a, b⟩ => ((hc C).1 a).1.1.2 b
      obtain ⟨f, f1, f2⟩ := IsIntegralExistsPred (Submodule.span ℂ T) artin_galois_mem_lem_526 fun C h => by
        obtain ⟨y, m, q⟩ := Set.not_subset.1 ((hc C).1 h).2
        obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨IsWittSubspaceLtPred50 (ul ⟨C, h, m⟩), by simpa using c⟩
        exact ⟨g, Submodule.subset_span g1, y, m, g2⟩
      have hf : f ∈ 𝓕 w := (Submodule.span_le (p := core_arithmetic_prop_lem_12 M.matrixLinearDef_1292 w)).2 hT f1
      obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := core_arithmetic_le_lem_3670 𝒞 artin_galois_mem_lem_526 fun C h => (schemesCurvesDef_666 C h).1
      have c' := core_arithmetic_le_lem_4728 _ _ u1 (IsAbsPropPred2 M hf)
      obtain ⟨s, s1, s2⟩ := IsIntegralExistsPred (core_arithmetic_prop_lem_12 M.matrixLinearDef_1292 w₀) (core_arithmetic_le_lem_2850 _ c').1 fun C h => by
        obtain ⟨y, m⟩ := h.1.1.2.1
        obtain ⟨s, a, b⟩ := bp y (mvpoly_poly_iff_lem_122 h.1.1.1 m)
        exact ⟨s, a, y, m, b⟩
      have deriv_norm_integral_le_lem := artin_galois_eq_lem_9530 M (fun C h => h.1.1) s1 s2
      rw [← (core_arithmetic_le_lem_2850 _ c').2] at deriv_norm_integral_le_lem
      refine ⟨_, c', fun k => polynomial_rings_prop_lem_1776 ((core_arithmetic_prop_lem_2 _ _ _ _ f s w w₀ e _ M.matrixLinearDef_1292 Set.inter_subset_left p p₀ hf s1 (fun _ m => m.2.2)
        fun k g m => ⟨artin_galois_eq_lem_9530 M schemesCurvesDef_666 hf f2 k g m, deriv_norm_integral_le_lem k g m⟩).1 (fun k => polynomial_rings_prop_lem_1776 (y2 k) le_rfl ul) k) ?_ subset_rfl, fun W h => ?_,
        fun _ m => IsWittSubspaceLtPred50 (ul m.1), fun W l h y m => ⟨?_, mvpoly_poly_iff_lem_122 h.1.1.1 m, ?_⟩⟩
      · rw [mul_assoc δ, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by rw [mul_add]; omega)))
      · obtain ⟨C, a, b⟩ := core_arithmetic_eq_lem_20322 W h.1.1 fun _ m => (h.1.2 m).1
        have := matrix_linear_le_of_abs_lem_4 linear_recurrence_eq_lem_500 tensorKronecker det_eq_lem_170 M (schemesCurvesDef_666 C a) hf ⟨⟨h.1.1, fun _ m => ⟨b m, (h.1.2 m).2.2⟩⟩, fun W' q l =>
          h.2 ⟨q.1, fun _ m => ⟨⟨C, a, (q.2 m).1⟩, mvpoly_poly_iff_lem_122 q.1.1 m, (q.2 m).2⟩⟩ l⟩
        have := h_val_hyp_172 C ((hc C).1 a).1
        omega
      · obtain ⟨C, a, b⟩ := (core_arithmetic_le_lem_3670 _ (core_arithmetic_le_lem_2850 Y core_arithmetic_le_lem_1694).1 fun C h => h.1.1.1).2 W h.1.1 ((core_arithmetic_le_lem_2850 Y core_arithmetic_le_lem_1694).2 ▸ h_eventually_hyp_96 W (by omega) h)
        refine ⟨C, (hc C).2 ⟨a, fun q => ?_⟩, b m⟩
        have := h_val_hyp_172 C a
        rw [← h.eq_of_le ⟨a.1.1, q⟩ b] at this
        omega
      · exact (Submodule.span_le (p := LinearMap.ker (LinearMap.proj y : (A → ℂ) →ₗ[ℂ] ℂ))).2 (fun g q => (h.1.2 m).2 g q) f1
  by_cases l : e ≤ r
  · obtain ⟨Y, -, y2, -, -, h_eventually_hyp_96⟩ := key (r - e) e (by omega)
    refine fun k => polynomial_rings_prop_lem_1776 (y2 k) ?_ fun y ⟨W, a, b⟩ => h_eventually_hyp_96 W a.1.le a.2 b
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))))
  · refine fun k g _ => ⟨1, one_ne_zero, fun y ⟨W, a, _⟩ => (l ?_).elim⟩
    exact a.1 ▸ hr ▸ core_arithmetic_le_lem_3792 _ _ fun _ m => (a.2.1.2 m).1

end PureShimura.PolynomialRingsNs606.MatrixLinearNs1042
