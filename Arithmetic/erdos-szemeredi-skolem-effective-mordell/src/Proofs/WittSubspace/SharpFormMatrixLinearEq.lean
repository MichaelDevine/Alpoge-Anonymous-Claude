module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

section MatrixLinearNs1410
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem matrix_linear_eq_lem_10 (y : z.A) : z.val y = z.φ y := by simp [CoreArithmeticNs62.val, y.2]

private theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  have h := matrix_linear_eq_lem_10 z (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [map_add] at h
  exact h.trans (congrArg₂ _ (matrix_linear_eq_lem_10 z ⟨a, ha⟩).symm (matrix_linear_eq_lem_10 z ⟨b, hb⟩).symm)

private theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have h := matrix_linear_eq_lem_10 z (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul] at h
  exact h.trans (congrArg₂ _ (matrix_linear_eq_lem_10 z ⟨a, ha⟩).symm (matrix_linear_eq_lem_10 z ⟨b, hb⟩).symm)

private theorem artin_galois_eq_lem_28 (n : ℤ) : z.val (n : K) = n := by
  have h := matrix_linear_eq_lem_10 z (n : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem artin_galois_eq_zero_lem_6 : z.val (0 : K) = 0 := by
  simpa using artin_galois_eq_lem_28 z 0

private theorem sum_mem_lem_4 {α : Type} (s : Finset α) (a : α → K) (h : ∀ x, a x ∈ z.A) :
    z.val (∑ x ∈ s, a x) = ∑ x ∈ s, z.val (a x) := by
  classical
  refine Finset.induction_on s (by simpa using artin_galois_eq_zero_lem_6 z) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, artin_galois_mem_lem_22 z (h x) (sum_mem fun y _ => h y), ih]

end MatrixLinearNs1410

private theorem val_ne_zero_lem (𝒢 : Germ ℚ) (r : ℚ) : (r : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (r : 𝒢.K) = r := by
  have hden : ((r.den : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have h_eq_hyp_6104 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) = r.den := by simpa using artin_galois_eq_lem_28 𝒢.z r.den
  have core_arithmetic_exists_lem_828 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hinv := 𝒢.isLocal _ hden (by rw [h_eq_hyp_6104]; exact core_arithmetic_exists_lem_828)
  have hnum : ((r.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hr : (r : 𝒢.K) = (r.num : 𝒢.K) * ((r.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hv1 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) * 𝒢.z.val (((r.den : ℤ) : 𝒢.K)⁻¹) = 1 := by
    rw [← artin_galois_mem_lem_24 𝒢.z hden hinv, mul_inv_cancel₀ (by exact_mod_cast r.den_nz)]
    simpa using artin_galois_eq_lem_28 𝒢.z (K := 𝒢.K) 1
  rw [h_eq_hyp_6104] at hv1
  refine ⟨hr ▸ mul_mem hnum hinv, ?_⟩
  rw [hr, artin_galois_mem_lem_24 𝒢.z hnum hinv, artin_galois_eq_lem_28, eq_inv_of_mul_eq_one_right hv1]
  rw [← div_eq_mul_inv]
  exact Rat.num_div_den r

section CoreArithmeticNs2844
variable {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K)

private def IsSubmoduleAbsExistsPred52 (n : ℕ) : Submodule ℚ (ν → K) :=
  Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length ≤ n ∧ x = submoduleDef_156 v ℓ ∘ Ψ}

private theorem witt_subspace_eq_lem_798 (i : κ) (ℓ : List κ) (g : K) :
    submoduleDef_156 v (i :: ℓ) g = v i (submoduleDef_156 v ℓ g) := rfl

private theorem sum_mem_lem_590 [Fintype κ] (c : κ → ℚ) (y : K) :
    (∑ a, (c a : K) • v a) y = ∑ a, (c a : K) * v a y := by
  simp [Derivation.smul_apply]

private theorem witt_subspace_mem_of_sum_lem_4 [Fintype κ] {n : ℕ} (d : Derivation ℚ K K) (c : κ → ℚ)
    (hd : ∀ y, d y = ∑ a, (c a : K) * v a y) {g : ν → K} (hg : g ∈ IsSubmoduleAbsExistsPred52 v Ψ n) :
    ⇑d ∘ g ∈ IsSubmoduleAbsExistsPred52 v Ψ (n + 1) := by
  have key : IsSubmoduleAbsExistsPred52 v Ψ n ≤ (IsSubmoduleAbsExistsPred52 v Ψ (n + 1)).comap (d.toLinearMap.compLeft ν) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have h : d.toLinearMap.compLeft ν (submoduleDef_156 v ℓ ∘ Ψ) =
        ∑ a, c a • (submoduleDef_156 v (a :: ℓ) ∘ Ψ) := by
      funext l
      change d (submoduleDef_156 v ℓ (Ψ l)) = _
      rw [hd]
      simp [Finset.sum_apply, Rat.smul_def, witt_subspace_eq_lem_798]
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a :: ℓ, by simp; omega, rfl⟩)
  exact key hg

private theorem witt_subspace_mem_lem_638 {n N : ℕ} (h : n < N) {g : ν → K} (hg : g ∈ IsSubmoduleAbsExistsPred52 v Ψ n) :
    g ∈ IsSubmoduleAbsExistsPred20 v Ψ N := by
  have key : IsSubmoduleAbsExistsPred52 v Ψ n ≤ (IsSubmoduleAbsExistsPred20 v Ψ N).restrictScalars ℚ := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Submodule.subset_span ⟨ℓ, by omega, rfl⟩)
  exact key hg

private theorem sum_mem_of_matrix_lem_12 [Fintype κ] (E : Matrix κ κ ℚ) (ℓ : List κ) :
    submoduleDef_156 (fun i => ∑ b, (E i b : K) • v b) ℓ ∘ Ψ ∈ IsSubmoduleAbsExistsPred52 v Ψ ℓ.length := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons i ℓ ih => exact witt_subspace_mem_of_sum_lem_4 v Ψ _ (E i) (sum_mem_lem_590 v (E i)) ih

end CoreArithmeticNs2844

section ConvexMeasureStruct48
variable (𝒢 : Germ ℚ) {κ ν : Type} [Fintype ν] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)

omit [Fintype ν] in
private theorem witt_subspace_lt_lem_100 {j n : ℕ}
    (hA : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, submoduleDef_156 v ℓ (Ψ l) ∈ 𝒢.z.A) (hn : n ≤ j)
    {g : ν → 𝒢.K} (hg : g ∈ IsSubmoduleAbsExistsPred52 v Ψ n) :
    (∀ l, g l ∈ 𝒢.z.A) ∧ ∀ N, n < N → 𝒢.z.val ∘ g ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ N := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    exact ⟨fun l => hA ℓ (hℓ.trans hn) l, fun N hN => Submodule.subset_span ⟨ℓ, by omega, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, fun N _ => ?_⟩
    have h0 : 𝒢.z.val ∘ (0 : ν → 𝒢.K) = 0 := funext fun _ => artin_galois_eq_zero_lem_6 𝒢.z
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (x + y) = 𝒢.z.val ∘ x + 𝒢.z.val ∘ y :=
      funext fun l => artin_galois_mem_lem_22 𝒢.z (hx.1 l) (hy.1 l)
    rw [h]
    exact add_mem (hx.2 N hN) (hy.2 N hN)
  | smul r x _ hx =>
    have hr := val_ne_zero_lem 𝒢 r
    have hm : ∀ l, (r • x) l = (r : 𝒢.K) * x l := fun l => by simp [Rat.smul_def]
    refine ⟨fun l => by rw [hm]; exact mul_mem hr.1 (hx.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (r • x) = r • (𝒢.z.val ∘ x) := funext fun l => by
      rw [Function.comp_apply, hm, artin_galois_mem_lem_24 𝒢.z hr.1 (hx.1 l), hr.2]
      simp
    rw [h]
    exact Submodule.smul_mem _ r (hx.2 N hN)

private theorem matrix_eq_lem_294 {N m : ℕ} (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ)
    (d : Derivation ℚ 𝒢.K 𝒢.K)
    (hQ : ∀ x ∈ IsSubmoduleAbsExistsPred20 v Ψ N, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b)
    (hb : ∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ N)
    (h_mvpoly_poly_mem_hyp_4 : ∀ i l, b i l ∈ 𝒢.z.A) (h_step_hyp_60798 : ∀ i l, d (b i l) ∈ 𝒢.z.A)
    {g : ν → 𝒢.K} (hg : g ∈ IsSubmoduleAbsExistsPred20 v Ψ N) (hgA : ∀ l, g l ∈ 𝒢.z.A) (h_step_hyp_60272 : ∀ l, d (g l) ∈ 𝒢.z.A) :
    𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ N := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → 𝒢.K, y = fun i => ∑ l, g l * (Q l i : 𝒢.K) := ⟨_, rfl⟩
  have h_le_hyp_8790 : ∀ l i, ((Q l i : ℤ) : 𝒢.K) ∈ 𝒢.z.A := fun _ _ => intCast_mem _ _
  have hyA : ∀ i, y i ∈ 𝒢.z.A := fun i => by
    rw [hy]
    exact sum_mem fun l _ => mul_mem (hgA l) (h_le_hyp_8790 l i)
  have hdy : ∀ i, d (y i) = ∑ l, (Q l i : 𝒢.K) * d (g l) := fun i => by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, zero_add, smul_eq_mul]
  have h_step_hyp_7192 : ∀ i, d (y i) ∈ 𝒢.z.A := fun i => by
    rw [hdy]
    exact sum_mem fun l _ => mul_mem (h_le_hyp_8790 l i) (h_step_hyp_60272 l)
  have hvy : ∀ i, 𝒢.z.val (y i) = ((𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ)) i := fun i => by
    rw [hy, sum_mem_lem_4 𝒢.z _ _ fun l => mul_mem (hgA l) (h_le_hyp_8790 l i)]
    simp only [vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [artin_galois_mem_lem_24 𝒢.z (hgA l) (h_le_hyp_8790 l i), artin_galois_eq_lem_28]
  have hgl : ∀ l, g l = ∑ i, y i * b i l := fun l => by
    have h := congrFun (hQ g hg) l
    rw [hy]
    simpa [vecMul, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have h_abs_hyp_36 : ∀ i l, y i * b i l ∈ 𝒢.z.A := fun i l => mul_mem (hyA i) (h_mvpoly_poly_mem_hyp_4 i l)
  have h_step_hyp_27236 : ∀ i l, y i * d (b i l) + b i l * d (y i) ∈ 𝒢.z.A := fun i l =>
    add_mem (mul_mem (hyA i) (h_step_hyp_60798 i l)) (mul_mem (h_mvpoly_poly_mem_hyp_4 i l) (h_step_hyp_7192 i))
  have h_step_hyp_4866 : ∀ l, 𝒢.z.val (d (g l)) =
      ∑ i, (𝒢.z.val (y i) * 𝒢.z.val (d (b i l)) + 𝒢.z.val (b i l) * 𝒢.z.val (d (y i))) :=
        fun l => by
    have h : d (g l) = ∑ i, (y i * d (b i l) + b i l * d (y i)) := by
      conv_lhs => rw [hgl l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h, sum_mem_lem_4 𝒢.z _ _ fun i => h_step_hyp_27236 i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [artin_galois_mem_lem_22 𝒢.z (mul_mem (hyA i) (h_step_hyp_60798 i l)) (mul_mem (h_mvpoly_poly_mem_hyp_4 i l) (h_step_hyp_7192 i)),
      artin_galois_mem_lem_24 𝒢.z (hyA i) (h_step_hyp_60798 i l), artin_galois_mem_lem_24 𝒢.z (h_mvpoly_poly_mem_hyp_4 i l) (h_step_hyp_7192 i)]
  have heq : 𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) =
      ∑ i, 𝒢.z.val (d (y i)) • (𝒢.z.val ∘ b i) := by
    have hv' : (𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ) = fun i => 𝒢.z.val (y i) :=
      funext fun i => (hvy i).symm
    funext l
    rw [← vecMul_vecMul, hv']
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_step_hyp_4866 l]
    simp only [vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

end ConvexMeasureStruct48

private theorem padic_norm_sum_le_of_prime_lem_2 {q : ℕ} [Fact q.Prime] {α : Type} (s : Finset α) (F : α → ℚ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ s, (padicNorm q (F a) : ℝ) ≤ B) :
    (padicNorm q (∑ a ∈ s, F a) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (padicNorm q (F a + ∑ x ∈ s, F x) : ℝ)
        ≤ max (padicNorm q (F a) : ℝ) (padicNorm q (∑ x ∈ s, F x) : ℝ) := by
          exact_mod_cast padicNorm.nonarchimedean
      _ ≤ B := max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem witt_subspace_prop_of_matrix_prime_lem_10 (h_step_hyp_6368 : WittSubspaceNormsNs4) (𝒢 : Germ ℚ) (j : ℕ) {ι κ ν : Type}
    [Finite ι] [Fintype κ] [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ)
    (hf : ∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A)
    (hΨ : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, submoduleDef_156 v ℓ (Ψ l) ∈ 𝒢.z.A)
    (hch : ∀ i ≤ j, 𝒢.IsMatrixAbsSumExistsPred2 f v Ψ i) (hε : 0 ≤ ε)
    (hE : ∀ i, WittSubspaceNs514 w ε (𝒢.z.val ∘ f) ((E * 𝒢.polynomial_rings_eq_lem_4394 v f) i))
    (hM : ∀ l, padicNormAbsPrimeDef w (𝒢.z.val (Ψ l)) ≤ M) (ℓ : List κ) (hℓ : ℓ.length ≤ j) :
    ∃ x : ν → ℚ,
      x - 𝒢.z.val ∘ submoduleDef_156 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ ℓ.length ∧
        ∀ l, padicNormAbsPrimeDef w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length := by
  classical
  have := Fintype.ofFinite ι
  set e : κ → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, (E i b : 𝒢.K) • v b with he
  induction ℓ with
  | nil =>
    refine ⟨𝒢.z.val ∘ Ψ, ?_, fun l => by simpa using hM l⟩
    have h0 : 𝒢.z.val ∘ Ψ - 𝒢.z.val ∘ submoduleDef_156 e [] ∘ Ψ = 0 := sub_self _
    rw [h0]
    exact zero_mem _
  | cons i val_fld_2370 ih =>
    have hn : val_fld_2370.length + 1 ≤ j := by simpa using hℓ
    obtain ⟨x', h_step_hyp_49888, h_mem_hyp_2618⟩ := ih (by omega)
    obtain ⟨m, b, Q, hm, hQ, hb, hbf, h_step_hyp_9322⟩ := hch (val_fld_2370.length + 1) hn w
    choose k c h_cont_hyp_248 using hbf
    have hd : ∀ y, e i y = ∑ a, (E i a : 𝒢.K) * v a y := sum_mem_lem_590 v (E i)
    have h_step_hyp_9888 : ∀ i' l, b i' l = f (k i' l) - c i' l := fun i' l => by
      rw [← (h_cont_hyp_248 i' l).1]; ring
    have h_mvpoly_poly_mem_hyp_4 : ∀ i' l, b i' l ∈ 𝒢.z.A := fun i' l => by
      rw [h_step_hyp_9888]; exact sub_mem (hf _).1 (intCast_mem _ _)
    have h_step_hyp_17856 : ∀ k', e i (f k') ∈ 𝒢.z.A := fun k' => by
      rw [hd]; exact sum_mem fun a _ => mul_mem (val_ne_zero_lem 𝒢 _).1 ((hf k').2.2 a)
    have hdb : ∀ i' l, e i (b i' l) = e i (f (k i' l)) := fun i' l => by
      rw [h_step_hyp_9888, map_sub, Derivation.map_intCast, sub_zero]
    have h_step_hyp_60798 : ∀ i' l, e i (b i' l) ∈ 𝒢.z.A := fun i' l => by rw [hdb]; exact h_step_hyp_17856 _
    have h_step_hyp_52802 : ∀ k', 𝒢.z.val (e i (f k')) = (E * 𝒢.polynomial_rings_eq_lem_4394 v f) i k' := fun k' => by
      rw [hd, sum_mem_lem_4 𝒢.z _ _ fun a => mul_mem (val_ne_zero_lem 𝒢 _).1 ((hf k').2.2 a),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [artin_galois_mem_lem_24 𝒢.z (val_ne_zero_lem 𝒢 _).1 ((hf k').2.2 a), (val_ne_zero_lem 𝒢 _).2]
      rfl
    have h_step_hyp_18228 : ∀ i' l, 𝒢.z.val (e i (b i' l)) = (E * 𝒢.polynomial_rings_eq_lem_4394 v f) i (k i' l) := fun i' l => by
      rw [hdb, h_step_hyp_52802]
    set P : Matrix ν ν ℚ := Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i' l => 𝒢.z.val (e i (b i' l))
      with hP
    have key : ∀ n, n ≤ val_fld_2370.length → ∀ g ∈ IsSubmoduleAbsExistsPred52 v Ψ n,
        𝒢.z.val ∘ (⇑(e i) ∘ g) - (𝒢.z.val ∘ g) ᵥ* P ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ (val_fld_2370.length + 1) ∧
          𝒢.z.val ∘ (⇑(e i) ∘ g) ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ (n + 2) := by
      intro n hnl g hg
      have matrix_linear_eq_lem_5466 := witt_subspace_mem_of_sum_lem_4 v Ψ (e i) (E i) hd hg
      have h_step_hyp_15664 := witt_subspace_lt_lem_100 𝒢 v Ψ hΨ (by omega) hg
      have h_eq_hyp_8832 := witt_subspace_lt_lem_100 𝒢 v Ψ hΨ (by omega) matrix_linear_eq_lem_5466
      exact ⟨matrix_eq_lem_294 𝒢 v Ψ (N := val_fld_2370.length + 1) b Q (e i) hQ hb h_mvpoly_poly_mem_hyp_4 h_step_hyp_60798
        (witt_subspace_mem_lem_638 v Ψ (by omega) hg) h_step_hyp_15664.1 h_eq_hyp_8832.1, h_eq_hyp_8832.2 (n + 2) (by omega)⟩
    have mvpoly_poly_coeff_eq_lem_106 : 𝒢.IsSubmoduleAbsExistsPred70 v Ψ val_fld_2370.length ≤
        (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (val_fld_2370.length + 1)).comap (Matrix.vecMulLinear P) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h_step_hyp_61898, h_step_hyp_45654, rfl⟩
      have hk := key h_step_hyp_61898.length (by omega) _ (Submodule.subset_span ⟨h_step_hyp_61898, le_rfl, rfl⟩)
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply]
      rw [← sub_sub_cancel (𝒢.z.val ∘ (⇑(e i) ∘ (submoduleDef_156 v h_step_hyp_61898 ∘ Ψ)))
        ((𝒢.z.val ∘ (submoduleDef_156 v h_step_hyp_61898 ∘ Ψ)) ᵥ* P)]
      exact sub_mem (Submodule.span_mono (by
        rintro _ ⟨h_prime_hyp, h_ne_zero_hyp_1496, rfl⟩; exact ⟨h_prime_hyp, by omega, rfl⟩) hk.2) hk.1
    have hY := sum_mem_of_matrix_lem_12 v Ψ E val_fld_2370
    have h_step_hyp_58398 := (key val_fld_2370.length le_rfl _ hY).1
    refine ⟨x' ᵥ* P, ?_, ?_⟩
    · have hsplit : x' ᵥ* P - 𝒢.z.val ∘ submoduleDef_156 e (i :: val_fld_2370) ∘ Ψ =
          (x' - 𝒢.z.val ∘ submoduleDef_156 e val_fld_2370 ∘ Ψ) ᵥ* P -
            (𝒢.z.val ∘ (⇑(e i) ∘ (submoduleDef_156 e val_fld_2370 ∘ Ψ)) - (𝒢.z.val ∘ submoduleDef_156 e val_fld_2370 ∘ Ψ) ᵥ* P) := by
        rw [Matrix.sub_vecMul]
        have : 𝒢.z.val ∘ submoduleDef_156 e (i :: val_fld_2370) ∘ Ψ = 𝒢.z.val ∘ (⇑(e i) ∘ (submoduleDef_156 e val_fld_2370 ∘ Ψ)) := rfl
        rw [this]
        abel
      rw [hsplit, List.length_cons]
      exact sub_mem (mvpoly_poly_coeff_eq_lem_106 h_step_hyp_49888) h_step_hyp_58398
    · intro l
      have hxl : (x' ᵥ* P) l =
          ∑ i', (∑ l', x' l' * (Q l' i' : ℚ)) * (E * 𝒢.polynomial_rings_eq_lem_4394 v f) i (k i' l) := by
        rw [hP, ← vecMul_vecMul]
        simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, h_step_hyp_18228]
      have hball := fun i' => ((h_step_hyp_6368 ι (𝒢.z.val ∘ f) (fun k' => (hf k').2.1)).2 w ε _).1 (hE i)
        (k i' l) |>.1 (h_cont_hyp_248 i' l).2
      rw [hxl, List.length_cons]
      rcases w with _ | q
      ·
        simp only [padicNormAbsPrimeDef, Option.elim] at h_mem_hyp_2618 hball ⊢
        set B := M * ((card ν : ℝ) * ε) ^ val_fld_2370.length with hB
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (h_mem_hyp_2618 l)
        have h_step_hyp_46074 : ∀ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| ≤ B := fun i' => by
          have hQi : ∑ l', |((Q l' i' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h_step_hyp_9322 rfl i'
          push_cast
          calc |∑ l', (x' l' : ℝ) * ((Q l' i' : ℤ) : ℝ)|
              ≤ ∑ l', |(x' l' : ℝ)| * |((Q l' i' : ℤ) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun l' => (x' l' : ℝ) *
                  ((Q l' i' : ℤ) : ℝ)) Finset.univ
            _ ≤ ∑ l', B * |((Q l' i' : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right (h_mem_hyp_2618 l') (abs_nonneg _)
            _ = B * ∑ l', |((Q l' i' : ℤ) : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQi hB0
            _ = B := mul_one B
        rw [Rat.cast_sum]
        simp only [Rat.cast_mul]
        calc |∑ i', ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.polynomial_rings_eq_lem_4394 v f) i (k i' l) : ℝ)|
            ≤ ∑ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| *
                |((E * 𝒢.polynomial_rings_eq_lem_4394 v f) i (k i' l) : ℝ)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i' =>
                ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.polynomial_rings_eq_lem_4394 v f) i (k i' l) : ℝ))
                Finset.univ
          _ ≤ ∑ _i' : Fin m, B * ε :=
              Finset.sum_le_sum fun i' _ => mul_le_mul (h_step_hyp_46074 i') (hball i') (abs_nonneg _) hB0
          _ = m * (B * ε) := by simp
          _ ≤ card ν * (B * ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hB0 hε)
          _ = M * ((card ν : ℝ) * ε) ^ (val_fld_2370.length + 1) := by rw [hB]; ring
      ·
        have : Fact (q : ℕ).Prime := ⟨q.2⟩
        simp only [padicNormAbsPrimeDef, Option.elim, one_pow, mul_one] at h_mem_hyp_2618 hball ⊢
        have prop_fld_1538 : 0 ≤ M := le_trans (by exact_mod_cast padicNorm.nonneg _) (h_mem_hyp_2618 l)
        refine padic_norm_sum_le_of_prime_lem_2 _ _ prop_fld_1538 fun i' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        refine le_trans (mul_le_mul ?_ (hball i') (by exact_mod_cast padicNorm.nonneg _) prop_fld_1538)
          (mul_one M).le
        refine padic_norm_sum_le_of_prime_lem_2 _ _ prop_fld_1538 fun l' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        calc ((padicNorm q (x' l') : ℚ) : ℝ) * ((padicNorm q (Q l' i' : ℚ) : ℚ) : ℝ) ≤ M * 1 :=
              mul_le_mul (h_mem_hyp_2618 l') (by exact_mod_cast padicNorm.of_int _)
                (by exact_mod_cast padicNorm.nonneg _) prop_fld_1538
          _ = M := mul_one M

public theorem witt_subspace_eq_lem_1182 : IsMatrixLinearEqPred16 := by
  intro _ h_step_hyp_6368 𝒢 j ι κ ν _ _ _ _ f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
  exact witt_subspace_prop_of_matrix_prime_lem_10 h_step_hyp_6368 𝒢 j f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ

end Arithmetic2.V.SharpForm
