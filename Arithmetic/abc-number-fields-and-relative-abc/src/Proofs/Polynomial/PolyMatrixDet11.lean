module

public import Proofs.Polynomial.PolySubmoduleLinearMap3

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
  simp only [aux_sym_640, aux_sym_3054, aux_sym_212, Int.cast_sub, Int.cast_natCast]

theorem poly_eq_lem_30 {n : ℕ} (x : Fin n → M.W) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [aux_sym_9294, polyMatrixCoeffDef_3]
  · simp [aux_sym_9294, polyMatrixCoeffDef_3, coeff_X_pow, Fin.val_inj]

theorem aux_sym_6670 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    aux_sym_47 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  eq_of_matrix_lem_220 (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem aux_eq_lem_2388 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : aux_sym_47 M.W (aux_sym_271 K e j) x () = x j :=
  congrFun (eq_of_matrix_lem_220 (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : AuxNs4727 M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def aux_decl_349 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.aux_sym_3864 g n ⊓ aux_sym_3054 s n N

theorem aux_le_lem_6196 : aux_decl_349 𝔟 s g n N ≤ aux_sym_3054 s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem aux_iff_lem_737 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.aux_sym_3864 g (n + 1)).1 ↔ x ∈ (𝔟.aux_sym_3864 g n).1 := by
  rw [← poly_eq_lem_30, ← iff_of_matrix_lem, 𝔟.aux_eq_lem_10961 hg]

theorem aux_eq_lem_3322 (h : s (N + 1) = ⊥) :
    aux_decl_349 𝔟 s g (n + 1) (N + 1) = (aux_decl_349 𝔟 s g n N).map (polyMatrixCoeffDef_3 (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, aux_sym_7702] using aux_lem_5941.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(aux_iff_lem_737 𝔟 hg).1 (e.symm ▸ hy.1), aux_lem_5941.2 fun i => ?_⟩, (poly_eq_lem_30 _).trans e⟩
    rw [← idx]
    exact aux_lem_5941.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [poly_eq_lem_30]
    refine ⟨(aux_iff_lem_737 𝔟 hg).2 hx.1, aux_lem_5941.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact aux_lem_5941.1 hx.2 i

theorem aux_eq_lem_11174 (h : s (N - n) = ⊤) :
    (aux_decl_349 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = aux_decl_349 𝔟 s g n N := by
  have e : aux_sym_3054 s (n + 1) N = (aux_sym_3054 s n N).aux_sym_254 (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [iff_of_matrix_lem, aux_sym_6670 n.le_succ, aux_lem_5941, aux_lem_5941, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, aux_mem_lem_1218, and_true]
    rfl
  rw [aux_decl_349, e, eq_of_matrix_lem_378, 𝔟.aux_eq_lem_2829 hg n.le_succ, aux_decl_349]

theorem aux_eq_lem_13518 (h : s (N + 1) = ⊥) : aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) (N + 1)) = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g n N) := by
  rw [aux_eq_lem_3322 𝔟 s hg h, aux_sym_3844.eq_of_matrix_lem_354 (polyMatrixCoeffDef_3 (X ^ 1) n (n + 1)) (aux_decl_349 𝔟 s g n N),
    eq_of_poly_lem_5 (by simp) n 1 (by simp), inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

theorem aux_eq_lem_16125 (h : s (N - n) = ⊤) : aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) N) = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g n N) + 𝔟.aux_sym_332 := by
  have ker : Sub.aux_sym_254 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ aux_sym_3054 s (n + 1) N := fun x hx => by
    rw [iff_of_matrix_lem, aux_sym_6670 n.le_succ, aux_sym_334] at hx
    refine aux_lem_5941.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, aux_mem_lem_1218]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := aux_sym_3844.eq_of_matrix_lem_354 (trunc K n (n + 1)) (aux_decl_349 𝔟 s g (n + 1) N)
  have h₂ := aux_sym_3844.eq_of_matrix_lem_354 (trunc K n (n + 1)) (𝔟.aux_sym_3864 g (n + 1))
  rw [aux_eq_lem_11174 𝔟 s hg h, aux_decl_349, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.aux_eq_lem_2829 hg n.le_succ, 𝔟.aux_eq_lem_8157 hg, 𝔟.aux_eq_lem_8157 hg] at h₂
  push_cast at h₂
  rw [aux_decl_349]
  linarith

theorem aux_eq_lem_15658 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) N) - aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 s g (n + 1) (N + 1)) = 𝔟.aux_sym_332 := by
  rw [aux_eq_lem_13518 𝔟 s hg h₀, aux_eq_lem_16125 𝔟 s hg h₁, add_sub_cancel_left]

end aux_sym_10033.AuxNs1315
end aux_sym_4249
