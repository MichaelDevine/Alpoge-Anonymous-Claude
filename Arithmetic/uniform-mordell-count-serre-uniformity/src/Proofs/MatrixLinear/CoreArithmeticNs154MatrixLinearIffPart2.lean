module

public import Proofs.MatrixLinear.CoreArithmeticNs154PolyTotDeg

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {I : Type} [Fintype I]

theorem matrix_linear_iff_lem_240 {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (sum_eq_of_has_deriv_lem A).1 ↔ ∀ j, s j ∈ linearRecurrenceDef (A j) := matrix_linear_iff_lem_502 A s
theorem matrix_linear_iff_lem_586 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ linearRecurrenceDef (S.map (artinGaloisDef_50 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, arithmeticAction M.W (artinGaloisDef_50 K n j) s = fun _ => s j := fun s =>
    PlacedTensorLiouville.matrix_linear_eq_of_matrix_lem_370 (fun _ => j) (artinGaloisDef_50 K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [matrix_linear_iff_lem_1232, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem matrix_linear_prop_of_matrix_lem_102 (X : MatrixLinearNs1896 M) {u : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hu : u * u = u) (hX : ∀ e, (X.b e).CoreArithmeticNs50 u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.mvpoly_poly_ideal_eq_zero_lem_10 γ q).CoreArithmeticNs50 u.1 := by
  refine (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_584 hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).tensorLiouvilleDef_10 (matrixDef_736 γ e)).map (trunc K q e)).CoreArithmeticNs50 u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_794 u.1 _ s ▸ hX e _ hs), CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_794 u.1 _ s⟩
  have le : ((X.b e).tensorLiouvilleDef_10 (matrixDef_736 γ e)).map (trunc K q e) ≤ X.mvpoly_poly_ideal_eq_zero_lem_10 γ q :=
    le_iSup (fun e => ((X.b e).tensorLiouvilleDef_10 (matrixDef_736 γ e)).map (trunc K q e)) e
  exact ((CoreArithmeticNs170.Sub.matrix_linear_iff_lem_584 hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem matrix_linear_mem_of_matrix_det_lem_8 (X : MatrixLinearNs1896 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (ConvexMeasureNs1988.pull r (X.mvpoly_poly_ideal_eq_zero_lem_10 γ) n).1) (primeDef_258 : Fin m → Fin n)
    (hix : ∀ b, (primeDef_258 b : ℕ) = r * b + ρ) : (fun b => s (primeDef_258 b)) ∈ (X.mvpoly_poly_ideal_eq_zero_lem_10 γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 ((iInf_le (fun ρ : Fin r => (X.mvpoly_poly_ideal_eq_zero_lem_10 γ _).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred22 K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [PlacedTensorLiouville.matrix_linear_eq_of_matrix_lem_370 (fun b => (⟨_, lt b⟩ : Fin n)) (IsCoreArithmeticExistsPred22 K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.convex_measure_eq_lem_1282 hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [PlacedTensorLiouville.matrix_linear_eq_of_matrix_lem_370 (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem matrix_linear_iff_lem_138 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace ArtinGaloisNs1612
variable {F : ArtinGaloisNs1612 M I} {x : I → ℤ}
theorem CoreArithmeticNs42.matrix_linear_iff_lem_748 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {f : I → ℤ} (hc : F.CoreArithmeticNs42 c f) (X : MatrixLinearNs1896 M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ linearRecurrenceDef (X.abelianHeightsDef_4 γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.mvpoly_poly_ideal_eq_zero_lem_10 γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ linearRecurrenceDef (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.matrix_linear_eq_lem_192]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.matrix_linear_eq_lem_192]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.abs_le_lem_2412]; simp
  simp only [MatrixLinearNs1896.abelianHeightsDef_4, e₁, e₂, e₃, matrix_linear_iff_lem_482, matrix_linear_iff_lem_72, matrix_linear_iff_lem_586]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, core_arithmetic_eq_lem_15176, e⟩, hy⟩
    have hj := matrix_linear_iff_lem_240.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, matrix_linear_iff_lem_240.1 hs', ?_⟩
    rw [← F.combinatorics_graph_iff_lem_114.1 hy, ← e, map_add, prime_eq_zero_lem_26 core_arithmetic_eq_lem_15176 (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact matrix_linear_eq_zero_lem_1206 hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, matrix_linear_iff_lem_240.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (matrix_linear_eq_zero_lem_328 hj (by tiles)), ?_⟩, matrix_linear_eq_zero_lem_328 hj (by tiles)⟩
    have := F.abs_sum_mem_lem_16 Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, matrix_linear_eq_zero_lem_878] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def IsAbsIffPred16 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ sum_eq_of_has_deriv_lem fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    sum_eq_of_has_deriv_lem fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    sum_eq_of_has_deriv_lem fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem abs_eq_of_sum_lem_2 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ linearRecurrenceDef (F.IsAbsIffPred16 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ linearRecurrenceDef (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, core_arithmetic_eq_lem_15176, rfl⟩ := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.1 ht
    refine ⟨s, hs, matrix_linear_iff_lem_240.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.combinatorics_graph_iff_lem_114.1 (matrix_linear_iff_lem_240.1 ht' i), Pi.add_apply, map_add,
      prime_eq_zero_lem_26 (matrix_linear_iff_lem_240.1 core_arithmetic_eq_lem_15176 i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact matrix_linear_eq_zero_lem_1206 (matrix_linear_iff_lem_240.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.2 ⟨s, ⟨hs, matrix_linear_iff_lem_240.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), matrix_linear_iff_lem_240.2 fun i =>
        Submodule.neg_mem _ (matrix_linear_eq_zero_lem_328 (hs' i) (by tiles)), funext fun i => ?_⟩,
      matrix_linear_iff_lem_240.2 fun i => matrix_linear_eq_zero_lem_328 (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (matrix_sum_iff_lem_12 _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.abs_sum_mem_lem_16 Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, matrix_linear_eq_zero_lem_878] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem matrix_linear_prop_of_abs_lem_20 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (matrix_eq_zero_lem_168 : ∀ m, J.CoreArithmeticNs50 (F.p {k | h k = m})) :
    F.ArtinGaloisNs1492 h (F.IsAbsIffPred16 x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := abs_eq_of_sum_lem_2.1 hw
  refine abs_eq_of_sum_lem_2.2 ⟨_, matrix_eq_zero_lem_168 m s hs, fun i => matrix_linear_eq_zero_lem_328 (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, matrix_linear_eq_lem_7698, Set.inter_comm]

theorem matrix_linear_le_of_matrix_det_lem_20 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : MatrixLinearNs1896 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.IsAbsIffPred16 x R (X.mvpoly_poly_ideal_eq_zero_lem_10 γ _)) ≤ X.artinGaloisDef_56 := by
  obtain ⟨c, rfl, hc⟩ := F.core_arithmetic_exists_of_abs_lem hx
  rw [← MatrixLinearNs1896.matrix_eq_of_det_lem_4 hγ X c, ← F.matrix_linear_eq_lem_13350 (-x)]
  refine ConvexMeasureNs2062.convex_measure_le_lem_2072 (matrix_linear_le_of_abs_lem_2 fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := abs_eq_of_sum_lem_2.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => prime_eq_zero_lem_26 (F.poly_ideal_prime_mem_lem_2 _ _) ?_) (by simp), matrix_linear_eq_lem_7698, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine matrix_linear_le_lem_818 (le_iSup _ j) ((hc.matrix_linear_iff_lem_748 X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact matrix_linear_mem_lem_448 (hs' i) ((comp i).symm.trans (prime_eq_zero_lem_26 hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (matrix_linear_eq_zero_lem_1206 hz' (by tiles))
  · rw [prime_eq_zero_lem_26 hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem matrix_linear_eq_lem_8500 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : MatrixLinearNs1896 M) (Λ : ConvexMeasureNs412 K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : F.CoreArithmeticNs42 c fun k => Λ.q * x k + w k) :
    (X.pull Λ).convexMeasureDef_436 (matrixDef_26 s₀) c = F.matrixLinearDef_1292 (-x) (F.matrixLinearDef_1292 w (F.IsAbsIffPred16 x R (X.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (matrixDef_26 s).det ≠ 0 := fun s => by rw [det_ne_zero_lem_108]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.core_arithmetic_exists_of_abs_lem (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [MatrixLinearNs1896.convex_measure_eq_lem_4138 (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (iSup_le fun j => matrix_linear_iff_lem_1138 fun y hy => ?_) ?_
  swap
  · rw [matrix_linear_eq_lem_13350, matrix_linear_eq_lem_13350, ConvexMeasureNs826.convex_measure_eq_lem_1920 ((X.pull Λ).convexMeasureDef_436 _ _), MatrixLinearNs1896.matrix_eq_of_det_lem_4 (det s₀), (X.combinatorics_graph_eq_lem_660 Λ).1]
    exact matrix_linear_le_of_matrix_det_lem_20 hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.matrix_linear_iff_lem_748 _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => matrix_linear_iff_lem_138 (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, core_arithmetic_eq_of_matrix_lem_476]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [prime_eq_zero_lem_26 (F.combinatorics_graph_iff_lem_114.2 (F.matrix_linear_eq_zero_lem_878 _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let primeDef_258 : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (primeDef_258 b) ∈ linearRecurrenceDef (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (primeDef_258 b))
    have e : (primeDef_258 b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, primeDef_258, core_arithmetic_eq_of_matrix_lem_476, add_assoc] using hk
  rw [MatrixLinearNs1896.combinatorics_graph_eq_of_matrix_det_lem] at hs
  have matrix_eq_zero_lem_168 := matrix_linear_mem_of_matrix_det_lem_8 X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs primeDef_258 fun _ => rfl
  have h₁ := matrix_linear_iff_lem_474 (f := w) (n := u)
    ((abs_eq_of_sum_lem_2 (x := x)).2 ⟨_, matrix_eq_zero_lem_168, fun b => matrix_linear_le_lem_818 (matrix_linear_le_lem_1746 (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => matrix_linear_eq_zero_lem_328 (hf b) (by split_ifs <;> tiles))
  have h₂ := matrix_linear_iff_lem_474 (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [matrix_linear_eq_lem_7698]; exact matrix_linear_eq_zero_lem_328 (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), matrix_linear_eq_lem_7698, matrix_linear_eq_lem_7698] at h₂
  · rw [show j = primeDef_258 ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [matrix_linear_eq_zero_lem_1206 (F.combinatorics_graph_iff_lem_114.2 (F.matrix_linear_eq_zero_lem_878 _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [matrix_linear_eq_lem_7698, matrix_linear_eq_lem_7698]
    exact prime_eq_zero_lem_26 (hf b) (by tiles)
end ArtinGaloisNs1612
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
