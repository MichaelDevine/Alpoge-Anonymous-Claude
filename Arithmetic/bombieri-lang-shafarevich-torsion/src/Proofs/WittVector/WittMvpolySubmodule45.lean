import Proofs.WittVector.WittMvpolySubmodule8
import Proofs.WittVector.WittMvpolySubmoduleEq11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514 aux_sym_10514.AuxNs4199 aux_sym_5167.E.AuxNs5223.WittMvpolyNs5
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_6686 aux_sym_10288 aux_sym_1369 aux_sym_2376 auxDef_260 algHomDef_25 submoduleDef_14 submoduleDef_113 aux_sym_8476 AuxNs5244 mvpolyPrimeDef_26 primeCoeffDef_2 wittPrimeFinsetDef_5 auxDef_6463 aux_sym_9925 auxDef_11057)

theorem aux_lem_13029 : auxDef_8648 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn aux_sym_10046 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, aux_sym_6184, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (aux_sym_1256.aux_sym_7932 p)
  have h_step_40700 := fun l => aux_sym_5167.E.AuxNs5223.AuxNs1286.aux_sym_420 (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, h_step_17490⟩ := (hΦ ι Unit (m + 1) s k hn τ p (aux_sym_1256.aux_sym_7932 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (aux_sym_6919.2 fun a ha => (aux_lem_31732 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_step_40700 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha) (Nat.cast_nonneg _))
        simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := aux_lem_6728 (r := wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (aux_sym_1256.aux_sym_7932 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have aux_sym_7415 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ auxDef_6463 (m + 1) k := by
    have aux_sym_9569 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := aux_sym_9569 4 (by norm_num)
    have h3 := aux_sym_9569 3 (by norm_num)
    have h4 := aux_sym_9569 1 (by norm_num)
    rw [auxDef_6463, aux_sym_6686]
    nlinarith
  have aux_sym_7269 : 2 * k ≤ aux_sym_1369 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [aux_sym_1369]
    omega
  generalize algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) (m + 1) k τ = Φ at dA h_step_17490 phi ⊢
  generalize hz : (Sum.elim (fun i => aux_sym_9925 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) (m + 1) (E i))
    fun i => WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) (m + 1) m.succ_pos).toRingHom
      (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMvpolyEvalDef_5 p (m + 1) ρ) B) = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (.inl i) *
        aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (.inr i)) B) := by
    rw [aux_eq_lem_16167, aux_eq_lem_16167]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) B
    have t := fun y => witt_lem_63 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) (m + 1))
          (aux_decl_569 (s := s) (aux_sym_10288 (m + 1) k τ) (E i) (ρ i))) :=
      aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [aux_sym_3628.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (auxDef_6463 (m + 1) k) ∧ auxDef_260 p _ (m + 1) k hn τ (auxDef_6463 (m + 1) k) (X * Φ A) ∈
        aux_sym_8787 p _ (m + 1) (aux_sym_1369 k) (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u)) *
          submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 (m + 1) k : ℝ)) :=
    ⟨(submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (auxDef_6463 (m + 1) k) ⊓
      (aux_sym_8787 p _ (m + 1) (aux_sym_1369 k) (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u)) *
        submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 (m + 1) k : ℝ))).comap ({
          toFun := auxDef_260 p _ (m + 1) k hn τ (auxDef_6463 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[aux_sym_1256.aux_sym_7932 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← aux_sym_5944, e]
  refine AuxNs4199.aux_mem_lem_23 _ fun a ha => ?_
  have lo := aux_iff_lem_1923.1 (aux_mem_lem_764 aux_sym_6184).1 a ha
  have hi := aux_sym_6919.1 (aux_mem_lem_764 aux_sym_6184).2 a ha
  obtain ⟨N, β, a', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 aux_sym_755).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have aux_sym_6544 := mul_le_mul_of_nonneg_left hi m0
  have aux_sym_9102 := (Nat.cast_le (α := ℝ)).2 aux_sym_7415
  have aux_sym_1323 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 aux_sym_6544 aux_sym_9102 dA h_step_17490 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * auxDef_6463 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ auxDef_6463 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have aux_sym_1186 : (N' : ℝ) / (p : ℝ) ^ m = auxDef_6463 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have aux_sym_3055 := aux_mem_lem_337 e2
  have aux_sym_2416 : β * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (N' / (p : ℝ) ^ m) := aux_le_lem_3160 (by linarith) (aux_sym_3570 aux_sym_6595 dA)
  rw [aux_sym_5944, e1, mul_assoc]
  refine ⟨aux_le_lem_3160 (by linarith) (aux_sym_3570 (aux_iff_lem_748.1 aux_sym_3055) aux_sym_2416), ?_⟩
  rw [auxDef_260, Nat.add_sub_cancel, hN', (law N N' _ _).1 aux_sym_3055 (aux_iff_lem_748.2 aux_sym_2416), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨aux_iff_lem_1923.2 fun x hx => ?_, aux_sym_6919.2 fun x hx => ?_⟩, rfl⟩
    (aux_le_lem_3160 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (aux_sym_3570 aux_sym_8197 h_step_17490)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858]
    refine ((aux_lem_31732 (fun l => ?_) a).trans hi).trans (by exact_mod_cast aux_sym_7269)
    unfold aux_sym_5845
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs5223
