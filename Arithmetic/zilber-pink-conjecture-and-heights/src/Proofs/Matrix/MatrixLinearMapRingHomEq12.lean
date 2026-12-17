import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.Matrix.MatrixSubmoduleLinearMap115

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs31
open Matrix aux_sym_6671 aux_sym_6671.L AuxNs1671.S
open aux_sym_9078 (AuxNs196 aux_sym_2941)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 low auxDef_11792 aux_sym_8656 AuxNs4330)
variable {n g r : ℕ} {𝔲 : aux_sym_2832.Sub r} {D : aux_sym_2482 n} {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : AuxNs196 g K} {v v' : aux_sym_8656 g r K} {S S' : AuxNs4330 r K} {x y : aux_sym_3583 n K}

theorem aux_eq_lem_9286 (x : aux_sym_3583 n K) : aux_sym_332 ρ K x = ∑ i, x i • aux_sym_3042 K (ρ (Pi.single i 1)) := rfl
theorem aux_eq_lem_1158 (x : aux_sym_3583 n ℚ) : aux_sym_332 ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (aux_eq_lem_9286 x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem eq_of_linear_map_lem_16 (φ : K →ₗ[ℚ] ℚ) (x : aux_sym_3583 n K) : (aux_sym_332 ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← aux_eq_lem_1158, aux_eq_lem_9286, aux_eq_lem_9286]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => eq_of_matrix_lem_18 φ _ _)
theorem aux_eq_lem_9246 (f : K →+* K') (x : aux_sym_3583 n K) : (aux_sym_332 ρ K x).map f = aux_sym_332 ρ K' (f ∘ x) := by ext; simp [aux_eq_lem_9286, aux_sym_3042, Matrix.sum_apply]
theorem aux_eq_lem_5313 (x : aux_sym_3583 n ℚ) : aux_sym_332 ρ K (aux_decl_221 K x) = aux_sym_3042 K (ρ x) := (aux_eq_lem_9246 (Rat.castHom K) x).symm.trans (by rw [aux_eq_lem_1158]; rfl)
theorem linear_map_iff_lem_2 {G : ℕ} {A : AuxNs196 G K} : aux_sym_2941 A ↔ ∀ φ : K →ₗ[ℚ] ℚ, aux_sym_2941 (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = aux_sym_3042 K (J (Fin G) ℚ) from (aux_sym_6333 (Rat.castHom K)).symm, aux_eq_lem_4021, aux_sym_6485]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => of_linear_map_lem_17 fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem aux_sym_8210 {G : ℕ} : aux_sym_2941 (0 : AuxNs196 G K) := by simp [aux_sym_2941]
theorem aux_eq_lem_3653 (i j) : aux_sym_241 c a v S (aux_sym_2832.aux_sym_7858 g r (.inr (.inl i))) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))) = S i j := by simp [aux_sym_241, aux_sym_2832.aux_sym_7739]
variable (M : auxDef_11792)
include M
theorem aux_lem_4175 : aux_sym_241 c a v S = aux_sym_241 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem aux_eq_lem_12803 : aux_sym_2832.aux_sym_8626 (aux_sym_241 c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem aux_sym_7463 : aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem aux_eq_zero_lem_727 : aux_sym_241 (0 : K) (0 : AuxNs196 g K) (0 : aux_sym_8656 g r K) 0 = 0 := by simpa using aux_sym_7463 (c := (0 : K)) (c' := 0) (a := (0 : AuxNs196 g K)) (a' := 0) (v := (0 : aux_sym_8656 g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem aux_sym_7385 (t : K) : t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := by
  simpa [aux_eq_zero_lem_727 M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem aux_eq_lem_14900 : -aux_sym_241 c a v S = aux_sym_241 (-c) (-a) (-v) (-S) := by simpa using aux_sym_7385 (c := c) (a := a) (v := v) (S := S) M (-1)
namespace aux_sym_5800
variable (P : aux_sym_5800 𝔲 D ρ)
include P
omit M in
theorem aux_injective_lem_224 : Function.Injective (aux_sym_332 ρ K) := (injective_iff_map_eq_zero _).2 fun x h => eq_zero_of_linear_map_lem_18 fun φ =>
  P.inj (by rw [← eq_of_linear_map_lem_16, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : aux_sym_3583 n K) : ∃ c a v S, aux_sym_2941 a ∧ S.IsSymm ∧ aux_sym_332 ρ K x = aux_sym_241 c a v S := by
  choose t ht using fun i => ((P.aux_sym_4391 _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨linear_map_iff_lem_2.2 fun φ => eq_of_linear_map_lem_16 φ x ▸ ((P.aux_sym_4391 _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, aux_sym_3042 K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, aux_sym_3042, e, -Rat.cast_inj] using this
  rw [aux_eq_lem_9286, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem aux_sym_1139 (c : K) (h : aux_sym_2941 a) (v : aux_sym_8656 g r K) (h' : S.IsSymm) : ∃ x, aux_sym_332 ρ K x = aux_sym_241 c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize aux_sym_241 c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • aux_decl_221 K (Λ (single i j 1)), of_linear_map_lem_17 fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.aux_sym_4391 (A.map φ)).1 ⟨linear_map_iff_lem_2.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [eq_of_linear_map_lem_16, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, aux_decl_221, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem aux_eq_lem_12519 (x y : aux_sym_3583 n K) : aux_sym_332 ρ K (ad D.L K x *ᵥ y) = aux_sym_332 ρ K x * aux_sym_332 ρ K y - aux_sym_332 ρ K y * aux_sym_332 ρ K x := by
  have : ∀ u, aux_sym_332 ρ K (ad D.L K (aux_decl_221 K u) *ᵥ y) = aux_sym_332 ρ K (aux_decl_221 K u) * aux_sym_332 ρ K y - aux_sym_332 ρ K y * aux_sym_332 ρ K (aux_decl_221 K u) := fun u =>
    of_linear_map_lem_17 fun φ => by
      rw [eq_of_linear_map_lem_16, Matrix.map_sub _ φ.map_sub, aux_eq_lem_5313, aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_lem_16, ← P.aux_sym_1028, ← aux_eq_lem_13155]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (aux_eq_lem_10227 (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • aux_decl_221 K (Pi.single i 1) from funext fun j => by simp [aux_decl_221, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [sum_eq_of_finset_lem_161, aux_sym_8511, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem aux_sym_251 (e : aux_sym_332 ρ K x = aux_sym_241 c a v S) : aux_sym_2941 a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (aux_lem_4175 M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem aux_lem_8877 (e : aux_sym_332 ρ K x = aux_sym_241 c a v S) (e' : aux_sym_332 ρ K y = aux_sym_241 c' a' v' S') : aux_sym_332 ρ K (ad D.L K x *ᵥ y) =
    aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.aux_eq_lem_12519, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.aux_sym_251 M e).1 (P.aux_sym_251 M e').1]
theorem aux_sym_7274 : aux_sym_332 ρ K (aux_decl_221 K D.w) = aux_sym_241 (-1) 0 0 0 := by
  rw [aux_eq_lem_5313, P.w, aux_sym_2832.aux_sym_237, aux_eq_lem_14900 M]
  exact (aux_eq_lem_12282 (Rat.castHom K) _ _ _ _).trans (by simp)
theorem aux_sym_208 {k : ℕ} (e : aux_sym_332 ρ K x = aux_sym_241 c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [aux_iff_lem_718, ← P.aux_injective_lem_224.eq_iff, W, P.aux_lem_8877 M (P.aux_sym_7274 M) e, map_smul, e, aux_sym_7385 M, aux_lem_4175 M]; simp [aux_sym_6869]
theorem aux_sym_6713 : x ∈ G D K 0 ↔ ∃ c a, aux_sym_332 ρ K x = aux_sym_241 c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.aux_sym_208 M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.aux_sym_208 M e).2 (by simp)⟩
theorem aux_decl_137 : x ∈ G D K 1 ↔ ∃ v, aux_sym_332 ρ K x = aux_sym_241 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((aux_lem_4175 M).2 (by simpa [two_smul, eq_comm] using (P.aux_sym_208 M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.aux_sym_208 M e).2 (by simp)⟩
theorem aux_decl_48 : x ∈ G D K 2 ↔ ∃ S, aux_sym_332 ρ K x = aux_sym_241 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.aux_sym_208 M e).1 h
    exact ⟨S, e.trans ((aux_lem_4175 M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.aux_sym_208 M e).2 (by simp)⟩
end aux_sym_5800
theorem aux_sym_10091 : aux_sym_8415 := fun _ _ _ _ _ _ P _ _ _ => ⟨P.aux_injective_lem_224, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.aux_sym_1139 M c p v q⟩,
  P.aux_eq_lem_12519, fun _ => P.aux_sym_6713 M, fun _ => P.aux_decl_137 M, fun _ => P.aux_decl_48 M⟩
end AuxNs1671.AuxNs31
