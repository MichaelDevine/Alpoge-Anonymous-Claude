import Proofs.ArtinGalois.EffectiveFormTensorLiouville22

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1556

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_ne_lem_114 (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem convex_measure_eq_lem_3452 (h : IsMatrixLinearEqPred566) [MatrixLinearNs232 k K] (X : Frame k K) : mvpolyPolyDef_1002 k X.x = deg_ne_lem X :=
  ((h k K).rank X.x (artin_galois_ne_lem_114 X)).1

theorem combinatorics_graph_iff_lem_488 (X : Frame k K) (s w L : ℕ) : ConvexMeasureNs1206 X s w L ↔ ∃ d ≤ L, deg_ne_lem X ≤ d ∧ s * w * d + s + d ≤ L := by
  unfold ConvexMeasureNs1206
  refine ⟨fun h => ⟨deg_ne_lem X, by omega, le_rfl, h⟩, fun ⟨d, _, h1, h2⟩ => ?_⟩
  have := Nat.mul_le_mul_left (s * w) h1
  omega

theorem exp_le_lem_82 {n₀ n₁ w : ℕ} (h : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) : w ≤ 2 * n₀ + n₁ + 2 := by
  simp only [convex_measure_le_of_zmod_lem, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem artin_galois_eq_of_inj_sum_lem [Infinite k] {s : ℕ} {b r r' : Fin s → k} (hb : Function.Injective b)
    (h : ∀ c ∉ Set.range b, ∑ i, r i / (c - b i) = ∑ i, r' i / (c - b i)) : r = r' := by
  have ev : ∀ (r : Fin s → k) c, (Val.mvpoly_poly_exists_lem_126 b r).eval c = ∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j) := by
    intro r c
    simp [Val.mvpoly_poly_exists_lem_126, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have off : ∀ (r : Fin s → k), ∀ c ∉ Set.range b, (Val.mvpoly_poly_exists_lem_126 b r).eval c = (∑ i, r i / (c - b i)) * ∏ j, (c - b j) := by
    intro r c hc
    rw [ev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : c - b i ≠ 0 := sub_ne_zero.2 fun e => hc ⟨i, e.symm⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    field_simp
  have on : ∀ (r : Fin s → k) i, (Val.mvpoly_poly_exists_lem_126 b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
    intro r i
    rw [ev]
    refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (sub_self _), mul_zero]
  have e : Val.mvpoly_poly_exists_lem_126 b r = Val.mvpoly_poly_exists_lem_126 b r' := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_range b).infinite_compl.mono fun c hc => ?_)
    show _ = _
    rw [off r c hc, off r' c hc, h c hc]
  funext i
  have := on r i
  rw [e, on] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun e => (Finset.mem_erase.1 hj).1 (hb e).symm) this).symm

theorem sum_eq_lem_2 (h : Val.CoreArithmeticNs134) [MatrixLinearNs232 k K] [Infinite k] {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : MatrixLinearNs118 X b)
    {φ : K} (hφ : φ ∈ X.R 2 0) (u : Fin s → k) (a : k) : a = mvpoly_poly_eq_lem_28 X b u φ ↔ ∃ r : Fin s → k,
      (∀ c, c ∉ Set.range b → (artin_galois_lt_of_sum_lem X c fun y => y.val φ) = ∑ i, r i / (c - b i)) ∧ a = ∑ i, u i * r i := by
  have h1 := (h.val_fld_4132 k K X s b hb φ hφ).2
  rw [(h.traceForm k K X s b hb φ hφ).2.2.2 u]
  refine ⟨fun e => ⟨_, h1, e⟩, fun ⟨r, h2, e⟩ => ?_⟩
  rw [e, artin_galois_eq_of_inj_sum_lem hb.inj fun c hc => (h2 c hc).symm.trans (h1 c hc)]

theorem artin_galois_eq_lem_3754 (X : Frame k K) (z : Fin 2 → K) {s r : ℕ} (b : Fin s → k) (f : Fin r → K) (N : ℕ) :
    (∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      ∀ i j, core_arithmetic_iff_lem_726 X z (J j) (f i) = if i = j then 1 else 0) ↔
    ∀ j, ∃ t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1), ((t.1 : ℕ) : k) ∉ Set.range b ∧
      ∀ i, core_arithmetic_iff_lem_726 X z (t.1, t.2.1, t.2.2) (f i) = ((if i = j then 1 else 0 : ℕ) : k) := by
  constructor
  · rintro ⟨J, h1, h2⟩ j
    obtain ⟨⟨a, a', a''⟩, c⟩ := h1 j
    exact ⟨(⟨_, Nat.lt_succ_of_le a⟩, ⟨_, Nat.lt_succ_of_le a'⟩, ⟨_, Nat.lt_succ_of_le a''⟩), c, fun i => by
      simpa using h2 i j⟩
  · intro h
    choose t h1 h2 using h
    exact ⟨fun j => ((t j).1, (t j).2.1, (t j).2.2), fun j => ⟨⟨Nat.le_of_lt_succ (t j).1.2,
      Nat.le_of_lt_succ (t j).2.1.2, Nat.le_of_lt_succ (t j).2.2.2⟩, h1 j⟩, fun i j => by simpa using h2 j i⟩

def artinGaloisDef_14 {g n₀ n₁ : ℕ} (f : ArtinGaloisNs2320 g n₀ n₁ → K) (w : ℕ) (i : Fin (dim g w)) : K :=
  if h : w ∈ convex_measure_le_of_zmod_lem n₀ n₁ then f ⟨⟨w, h⟩, i⟩ else 0

theorem artin_galois_eq_lem_4472 {g n₀ n₁ : ℕ} (f : ArtinGaloisNs2320 g n₀ n₁ → K) (j : ArtinGaloisNs2320 g n₀ n₁) : artinGaloisDef_14 f j.1 j.2 = f j :=
  dite_eq_left j.1.2

theorem artin_galois_eq_lem_6534 {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k}
    {e : ∀ w, Fin (dim g w) → K} (h : ArtinGaloisNs22 g n₀ n₁ N L z X b e) :
    ArtinGaloisNs22 g n₀ n₁ N L z X b (artinGaloisDef_14 fun j : ArtinGaloisNs2320 g n₀ n₁ => e j.1 j.2) := by
  refine ⟨h.low, h.genus, h.x, h.branch, h.ne, h.coreArithmeticDef_826, fun w hw => ?_⟩
  have : artinGaloisDef_14 (fun j : ArtinGaloisNs2320 g n₀ n₁ => e j.1 j.2) w = e w := funext fun i => dite_eq_left hw
  rw [this]
  exact h.basis w hw

theorem artin_galois_le_lem_2200 (h : IsMatrixLinearEqPred566) (hf : IsMatrixLinearEqPred118) [MatrixLinearNs232 k K] {g n₀ n₁ N s : ℕ} {z : Fin 2 → K} {X : Frame k K}
    {b : Fin s → k} {f : ArtinGaloisNs2320 g n₀ n₁ → K} (F : ArtinGaloisNs22 g n₀ n₁ N N z X b (artinGaloisDef_14 f)) (j : ArtinGaloisNs2320 g n₀ n₁) :
    mvpolyPolyDef_1002 k (f j) ≤ (2 * n₀ + n₁ + 2) * (2 * g + 2 * N) := by
  have m : f j ∈ X.R (j.1 : ℕ) 0 := by
    rw [← (F.basis j.1 j.1.2).1.2, ← artin_galois_eq_lem_4472 f j]
    exact Submodule.subset_span ⟨j.2, rfl⟩
  refine ((hf k K).form X j.1 _ m).trans (Nat.mul_le_mul (exp_le_lem_82 j.1.2) ?_)
  have := F.card
  rw [F.genus, convex_measure_eq_lem_3452 h]
  omega

open MvPolynomial in
theorem deriv_le_of_mvpoly_poly_lem_2 {σ : Type} (p : MvPolynomial σ ℤ) (i : σ) {a : ℕ} (h : linear_recurrence_exists_of_abs_lem p ≤ a) :
    linear_recurrence_exists_of_abs_lem (pderiv i p) ≤ a + a * a := by
  unfold linear_recurrence_exists_of_abs_lem at h ⊢
  have mem : ∀ m ∈ (pderiv i p).support, m + Finsupp.single i 1 ∈ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have le : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ a := fun m hm => by
    have := le_totalDegree (mem m hm)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
    omega
  refine Nat.add_le_add (Finset.sup_le fun m hm => Nat.le_of_succ_le (le m hm)) ?_
  calc _ ≤ ∑ m ∈ (pderiv i p).support, (p.coeff (m + Finsupp.single i 1)).natAbs * a :=
        Finset.sum_le_sum fun m hm => by
          rw [coeff_pderiv, Int.natAbs_mul]
          refine Nat.mul_le_mul_left _ (le_trans ?_ (le m hm))
          have : m i ≤ m.sum fun _ e => e := Finsupp.le_degree i m
          omega
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine Nat.mul_le_mul_right _ (le_trans ?_ ((Nat.le_add_left _ _).trans h))
      rw [← Finset.sum_image (f := fun m => (p.coeff m).natAbs) (g := fun m => m + Finsupp.single i 1)
        fun _ _ _ _ e => add_right_cancel e]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 mem)

end Arithmetic2.EffectiveForm.ArtinGaloisNs1556
