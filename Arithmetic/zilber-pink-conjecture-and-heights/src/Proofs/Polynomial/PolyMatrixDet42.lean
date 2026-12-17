module
public import Proofs.Polynomial.PolySubmoduleLinearMap5

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_3054 (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := aux_sym_3244 fun i : Fin n => s (N - i)

theorem aux_lem_5941 {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (aux_sym_3054 s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).aux_sym_241 := aux_iff_lem_857 _ x

theorem aux_le_lem_7601 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    aux_sym_3054 s n N ≤ aux_sym_3054 s' n N' := aux_le_lem_1151 fun i => h i

theorem aux_le_lem_3619 {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : aux_sym_3054 s n (N + 1) ≤ aux_sym_3054 s n N :=
  aux_le_lem_7601 fun _ => hs (by omega)

theorem aux_eq_lem_6900 (z : M.F) (R : ℕ) : aux_sym_640 z R = aux_sym_3054 (aux_sym_212 z) (2 * R) R := by
  simp [aux_sym_640, aux_sym_3054, aux_sym_212]

theorem poly_eq_lem_30 {n : ℕ} (x : Fin n → M.W) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [aux_sym_9294, polyMatrixCoeffDef_3, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem aux_sym_6670 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    aux_sym_47 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [aux_sym_9294, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem aux_eq_lem_2388 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : aux_sym_47 M.W (aux_sym_271 K e j) x () = x j := by
  simp [aux_sym_9294, aux_sym_271, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : AuxNs4727 M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def aux_decl_349 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.aux_sym_3864 g n ⊓ aux_sym_3054 s n N

theorem aux_le_lem_6196 : aux_decl_349 𝔟 s g n N ≤ aux_sym_3054 s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem aux_iff_lem_737 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.aux_sym_3864 g (n + 1)).1 ↔ x ∈ (𝔟.aux_sym_3864 g n).1 := by
  rw [← 𝔟.aux_eq_lem_10961 hg n 1, iff_of_matrix_lem, poly_eq_lem_30]

theorem aux_eq_lem_3322 (h : s (N + 1) = ⊥) :
    aux_decl_349 𝔟 s g (n + 1) (N + 1) = (aux_decl_349 𝔟 s g n N).map (polyMatrixCoeffDef_3 (X ^ 1) n (n + 1)) := by
  refine aux_eq_lem_16641 fun y => ?_
  simp only [aux_decl_349, aux_sym_206, aux_iff_lem_49, aux_lem_5941, poly_eq_lem_30]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (aux_sym_334.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(aux_iff_lem_737 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(aux_iff_lem_737 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem aux_eq_lem_11174 (h : s (N - n) = ⊤) :
    (aux_decl_349 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = aux_decl_349 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine aux_eq_lem_16641 fun y => ?_
  rw [aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [aux_decl_349, aux_iff_lem_49, aux_lem_5941] at hx ⊢
    rw [← 𝔟.aux_eq_lem_2829 hg ht, aux_sym_206]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [aux_sym_6670 ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [aux_decl_349, aux_iff_lem_49, aux_lem_5941, ← 𝔟.aux_eq_lem_2829 hg ht, aux_sym_206] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, aux_iff_lem_49.2 ⟨hx, aux_lem_5941.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [aux_sym_6670 ht] at this

theorem aux_eq_lem_13518 (h : s (N + 1) = ⊥) : aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) (N + 1)) = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g n N) :=
  by
  have hk : aux_sym_254 (polyMatrixCoeffDef_3 (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine aux_eq_lem_16641 fun x => ?_
    simp only [iff_of_matrix_lem, aux_sym_334, poly_eq_lem_30]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [aux_eq_lem_3322 𝔟 s hg h, aux_sym_3844.eq_of_matrix_lem_354 (polyMatrixCoeffDef_3 (X ^ 1) n (n + 1)) (aux_decl_349 𝔟 s g n N), hk, inf_bot_eq,
    aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

theorem aux_eq_lem_16125 (h : s (N - n) = ⊤) : aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) N) = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g n N) + 𝔟.aux_sym_332 :=
  by
  have ht := Nat.le_succ n
  have hw : aux_sym_254 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ aux_sym_3054 s (n + 1) N := by
    intro x hx
    rw [iff_of_matrix_lem, aux_sym_334, aux_sym_6670 ht] at hx
    refine aux_lem_5941.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := aux_sym_3844.eq_of_matrix_lem_354 (trunc K n (n + 1)) (aux_decl_349 𝔟 s g (n + 1) N)
  have aux_sym_7858 := aux_sym_3844.eq_of_matrix_lem_354 (trunc K n (n + 1)) (𝔟.aux_sym_3864 g (n + 1))
  rw [aux_eq_lem_11174 𝔟 s hg h] at e2
  rw [𝔟.aux_eq_lem_2829 hg ht, 𝔟.aux_eq_lem_8157 hg, 𝔟.aux_eq_lem_8157 hg] at aux_sym_7858
  simp only [aux_decl_349, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at aux_sym_7858
  linarith

theorem aux_eq_lem_15658 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) N) - aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) (N + 1)) = 𝔟.aux_sym_332 := by
  rw [aux_eq_lem_13518 𝔟 s hg h₀, aux_eq_lem_16125 𝔟 s hg h₁]
  ring

end aux_sym_10033.AuxNs1315
end aux_sym_4249
