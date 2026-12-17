module
public import Proofs.Polynomial.PolyMatrixDetEq30

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs5490
open aux_sym_10033 aux_sym_10033.AuxNs5490 AuxStruct26.Sub aux_sym_3844 AuxNs2070 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : AuxNs1909 p M) {n : ℕ}
private theorem aux_le_lem_7049 (m : aux_sym_87 n) (k : Fin 3) : m.1 k ≤ n := by
  have h := aux_eq_lem_2432 m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem aux_iff_lem_1421 {i : ℕ} {x : aux_sym_87 n → M.W} : x ∈ (aux_decl_49 P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : aux_sym_87 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [aux_decl_49, AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_857]

theorem aux_le_lem_8658 : P.E n ≤ aux_decl_49 P n 0 := fun x hx =>
  (aux_iff_lem_1421 P).2 ⟨hx, fun m => by simpa using ((aux_iff_lem_468 P).1 hx).1 m⟩
theorem aux_eq_zero_lem_1391 {x : aux_sym_87 n → M.W} (hx : x ∈ (aux_decl_49 P n (n + 1)).1) {m : aux_sym_87 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((aux_iff_lem_1421 P).1 hx).2 m
theorem aux_eq_lem_3083 : aux_decl_49 P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    aux_eq_zero_lem_1391 P hx (Nat.le_zero.1 (aux_le_lem_7049 m 0))
theorem mem_of_matrix_det_lem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : aux_sym_87 (n + 1) → M.W} (hx : x ∈ (matrixDef_254 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (matrixDef_254 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := eq_of_matrix_lem_342 hinv h₀
  rw [eq_of_matrix_det_lem_37 hg] at hq
  refine ⟨y ∘ up 1, (aux_iff_lem_857 _ _).2 fun m => ?_, ?_⟩
  · simpa [aux_eq_lem_6792] using (aux_iff_lem_857 _ _).1 hy (up 1 m)
  · rw [hq, aux_sym_2966, ← eq_of_matrix_lem_70, Matrix.nonsing_inv_mul g hg.isUnit, matrix_eq_lem_334, aux_sym_324]
theorem aux_le_lem_2411 : aux_sym_6360 (aux_decl_49 P (n + 1) (n + 2)) ≤ aux_sym_6360 (P.E n) := by
  have aux_sym_5181 : aux_decl_49 P (n + 1) (n + 2) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact aux_eq_zero_lem_1391 P hA hm
    · obtain ⟨m', rfl⟩ := aux_lem_18408 hm
      exact congrFun ((aux_eq_lem_8387 _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (aux_decl_49 P (n + 1) (n + 2)).map (aux_sym_10991 K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [aux_eq_lem_8387]
    obtain ⟨hE, hc⟩ := (aux_iff_lem_1421 P).1 hx
    refine (aux_iff_lem_468 P).2 ⟨fun m => ?_, fun j a => mem_of_matrix_det_lem (det_ne_zero_of_zmod_lem j a) (eq_of_zmod_lem_247 j a)
      (((aux_iff_lem_468 P).1 hE).2 j a) fun _ => aux_eq_zero_lem_1391 P hx⟩
    have := aux_le_lem_7049 m 0
    simpa [aux_eq_lem_6792, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [eq_of_matrix_lem_354 (aux_sym_10991 K (up (n := n) 0)) _, aux_sym_5181, aux_eq_zero_lem_1398, add_zero]
  exact aux_sym_4351.monotone hle

def aux_sym_159 {k : ℕ} (D : AuxStruct29 M k) : AuxStruct29 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  aux_sym_6434 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.aux_sym_6434 h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def aux_sym_215 : AuxStruct29 M (zmodFinsetDef_31 p K).card := aux_sym_159 (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R))
theorem aux_eq_lem_8620 : (aux_sym_215 P).aux_sym_228.aux_sym_347 (1, 0) = aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [aux_sym_215, aux_sym_7634, eq_of_matrix_det_lem_36 _ (aux_sym_159 _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [aux_sym_283]
theorem aux_eq_lem_10807 : (aux_sym_215 P).aux_sym_5734 = (p + 1) * ((p + 1) * P.c.R) := aux_eq_lem_9814 (M := M) (zmodDef_95 p P.H) _
theorem eq_of_card_lem_19 (v : Fin (zmodFinsetDef_31 p K).card) :
    ∃ j, ∃ c : K, matrixAlgHomZmodDef_5 K j 0 = c • (aux_sym_215 P).g v 0 ∧ (aux_sym_215 P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := aux_lem_17329 (K := K) (of_zmod_lem_148 P) v
  have hg' : (aux_sym_215 P).g v = aux_sym_439 (aux_sym_138 p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [matrixAlgHomZmodDef_5, aux_sym_439, aux_sym_138], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [matrixAlgHomZmodDef_5, aux_sym_439, aux_sym_138, Algebra.algebraMap_eq_smul_one], hz⟩
theorem aux_mem_lem_1357 {i : ℕ} (hi : i ≤ n) {x : aux_sym_87 n → M.W} (hx : x ∈ (aux_decl_49 P n i).1) {π}
    (hπ : AuxNs244 P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine aux_mem_lem_1692 (aux_sym_215 P) ((aux_iff_lem_857 _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := eq_of_card_lem_19 P v
  rw [hz, show (aux_sym_215 P).R v = (p + 1) * P.c.R from rfl]
  refine le_of_matrix_det_lem_4 ((aux_sym_215 P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0)⁻¹ n) x
  have hxy : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 (zmodDef_184 (K := K) p j 0) n) y = x := by
    rw [aux_sym_2966, ← eq_of_matrix_lem_70, Matrix.nonsing_inv_mul _ (det_ne_zero_of_zmod_lem j 0).isUnit, matrix_eq_lem_334, aux_sym_324]
  have hs := (of_zmod_lem_248 (K := K) j).aux_eq_lem_8827 hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (aux_iff_lem_857 _ _).2 fun r => ?_, ?_⟩
  · have h2 := aux_eq_lem_1744 (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := aux_eq_lem_8818 (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := mem_of_zmod_lem_6 P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [aux_sym_9294, map_sum]
theorem aux_le_lem_4033 {i : ℕ} (hi : i ≤ n) : aux_sym_6360 (aux_decl_49 P n i) ≤ aux_sym_6360 (aux_decl_49 P n (i + 1)) +
    aux_sym_6360 (aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := aux_lem_20990 P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have aux_sym_5944 : aux_decl_49 P n i ⊓ (aux_sym_3244 fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).aux_sym_254 (aux_sym_10991 K (slice (finRotate 3) hd)) ≤ aux_decl_49 P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_8387, aux_iff_lem_857] at hz
    obtain ⟨hE, hm⟩ := (aux_iff_lem_1421 P).1 hc
    refine (aux_iff_lem_1421 P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := aux_le_lem_7049 m 0
      obtain ⟨r, rfl⟩ := aux_lem_31119 (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (aux_decl_49 P n i).map (aux_sym_10991 K (slice (finRotate 3) hd)) ≤ aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1) ⊔
        aux_sym_3244 fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [aux_eq_lem_8387]
    refine Submodule.mem_sup.2 ⟨_, aux_mem_lem_1357 P hi hx hπ, _, (aux_iff_lem_857 _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using aux_eq_lem_1744 (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((aux_iff_lem_1421 P).1 hx).2 (slice (finRotate 3) hd r))
  exact (le_of_matrix_lem_114 _ hle).trans (add_le_add_left (aux_sym_4351.monotone aux_sym_5944) _)
theorem aux_lem_3719 :
    AuxNs2652 (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p P.H) ((p + 1) * P.c.R)).aux_lem_3719 (p := aux_sym_283 OnePoint.infty) (by simp [aux_sym_283])
  rwa [aux_eq_lem_9814] at h
theorem card_le_lem_376 (i r : ℕ) :
    auxDef_11928 P.c (P.c.R - i) ⊓ ((aux_sym_215 P).aux_sym_228.aux_sym_347 (1, 0)).step ((aux_sym_215 P).aux_sym_5734 - ((zmodFinsetDef_31 p K).card * i + r : ℕ)) ≤
      P.aux_sym_318.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := nnreal_le_lem_52 P.c (aux_lem_3719 P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [aux_eq_lem_8620, aux_eq_lem_10807, card_eq_lem_133, AuxNs1909.aux_sym_318]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem finset_sum_lem_8 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem finset_sum_le_lem_30 (n : ℕ) : aux_sym_6360 (P.E n) ≤ aux_sym_6360 (aux_decl_49 P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), aux_sym_6360 (P.aux_sym_318.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have h_step_24092 : ∀ k ≤ n + 1, aux_sym_6360 (P.E n) ≤ aux_sym_6360 (aux_decl_49 P n k) +
      ∑ i ∈ Finset.range k, aux_sym_6360 (aux_sym_8248 (aux_sym_215 P) (auxDef_11928 P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using aux_sym_4351.monotone (aux_le_lem_8658 P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), aux_le_lem_4033 P (n := n) (i := k) (by omega)]
  refine (h_step_24092 (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => finset_sum_le_lem_81 (aux_sym_215 P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [finset_sum_lem_8]
  refine Finset.sum_le_sum fun d _ => finset_sum_le_lem_139 P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using card_le_lem_376 P i (d - i)
end AuxNs5490
end aux_sym_4249.aux_sym_1256
