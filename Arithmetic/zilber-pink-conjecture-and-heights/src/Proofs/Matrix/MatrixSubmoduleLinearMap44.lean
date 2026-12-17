module
public import Proofs.Polynomial.PolyMatrixEnnrealDefs
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Measure.MeasurePolySubmoduleLe

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

def matrixDef_207 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def matrixDef_152 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem aux_eq_lem_15008 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    auxDef_4167 (1 : A) (-a) N * matrixDef_207 a N + matrixDef_152 a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, auxDef_4167, matrixDef_207, matrixDef_152, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem aux_lem_30142 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    aux_sym_8762 (a, 1) (N + 1) * auxDef_4167 (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, auxDef_4167, aux_sym_8762, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem aux_eq_zero_lem_137 {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : aux_sym_47 W (aux_sym_8762 (a, 1) (N + 1)) x = 0) : aux_sym_47 W (matrixDef_152 a N) x = 0 := by
  funext i
  rw [aux_sym_9294, Pi.zero_apply]
  have h := congrFun hx ()
  rw [aux_sym_9294, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [matrixDef_152, aux_sym_8762, hi] using h
  · simp [matrixDef_152, hi]

theorem aux_eq_lem_2212 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    aux_sym_9362 𝔽 (aux_sym_8762 ((u, 1) : ℤ × ℤ) N) = aux_sym_8762 ((u : 𝔽), 1) N := by
  ext _ i
  simp [aux_sym_9362, aux_sym_8762]

theorem aux_eq_lem_938 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) (-u) N) = auxDef_4167 (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [aux_sym_9362, auxDef_4167, Matrix.map_apply]
  split_ifs <;> simp

theorem aux_le_lem_5610 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) (N : ℕ) :
    aux_sym_3844.aux_sym_6360 (𝔟.b (N + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b N) ≤ 𝔟.aux_sym_332 := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => aux_sym_3844.aux_sym_6360 (𝔟.b (e + 1)) - aux_sym_3844.aux_sym_6360 (𝔟.b e) := by
    intro m n hmn
    simp only [← AuxNs4727.aux_sym_9627 𝔟 hp]
    exact aux_sym_3844.aux_sym_4351.monotone (AuxNs4727.aux_lem_9123 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendsto_nhds_lem_251 N

theorem aux_le_lem_3810 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) : aux_sym_3844.aux_sym_6360 (𝔟.b 0) ≤ 0 := by
  have h := aux_sym_3844.aux_sym_4351.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [aux_sym_3844.aux_eq_lem_930] at h
  simpa using h

theorem aux_le_lem_5368 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) (N : ℕ) :
    aux_sym_3844.aux_sym_6360 (𝔟.b N) ≤ N * 𝔟.aux_sym_332 := by
  induction N with
  | zero => simpa using aux_le_lem_3810 𝔟
  | succ n ih =>
    have h := aux_le_lem_5610 𝔟 n
    push_cast
    linarith

theorem aux_le_lem_4431 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) (N : ℕ) :
    N * 𝔟.aux_sym_332 - 𝔟.aux_sym_92 ≤ aux_sym_3844.aux_sym_6360 (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (𝔟.b N) ≤ 𝔟.aux_sym_92 := le_ciSup h N
  linarith

theorem aux_lem_32877 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).aux_sym_254 (aux_sym_9362 𝔽 (aux_sym_8762 ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) (-u) N)) := by
  rw [aux_eq_lem_2212, aux_eq_lem_938]
  apply le_antisymm
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).aux_sym_254 (aux_sym_8762 ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← AuxStruct26.Sub.aux_eq_lem_33]
      exact hx
    obtain ⟨hxS, h_step_3352⟩ := Submodule.mem_inf.mp hx2
    have hxe := AuxStruct26.Sub.iff_of_matrix_lem.mp h_step_3352
    rw [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at hxe
    have h_step_32556 := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : aux_sym_47 M.W (auxDef_4167 (1 : 𝔽) (-(u : 𝔽)) N * matrixDef_207 (u : 𝔽) N + matrixDef_152 (u : 𝔽) N) x = x := by
      rw [aux_eq_lem_15008]
      simp
    rw [eq_of_matrix_lem_489, LinearMap.add_apply, aux_eq_zero_lem_137 _ _ x hxe, add_zero, ← aux_sym_2966] at key
    refine AuxStruct26.Sub.aux_sym_206.mpr ⟨_, ?_, key⟩
    rw [← h_step_32556]
    refine AuxStruct26.Sub.iff_of_matrix_lem.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_255, aux_lem_30142, AuxStruct26.Sub.matrix_eq_lem]
    exact le_top

theorem aux_le_lem_1869 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (aux_sym_9362 𝔽 (aux_sym_8762 ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.aux_sym_347 ((u : 𝔽), 1) := by
  rw [aux_eq_lem_2212]
  exact le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 ((u : 𝔽), 1) e)) N

theorem aux_eq_lem_1488 {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    ∃ G : AuxNs427 M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.aux_sym_347 ((u : 𝔽), 1)) ∧ G.rk = 𝔟.aux_sym_332 ∧ G.dg = 𝔟.aux_sym_92 :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.aux_sym_347 ((u : 𝔽), 1)
     rk := 𝔟.aux_sym_332
     dg := 𝔟.aux_sym_92
     aux_sym_5371 := aux_le_lem_5368 𝔟
     fld_1967 := aux_le_lem_4431 𝔟 h
     fld_2098 := aux_le_lem_5610 𝔟
     aux_sym_9817 := aux_lem_32877 𝔟
     aux_sym_8785 := aux_le_lem_1869 𝔟
     aux_sym_5305 := fun _ => AuxNs4727.aux_sym_5305 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem matrix_eq_lem_168 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (toAuxStruct4 t : Matrix κ ι O) : Matrix κ ι 𝔽) = aux_sym_9362 𝔽 t := by
  ext i j
  simp [toF, toAuxStruct4, aux_sym_9362]

theorem eq_of_ideal_lem_107 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : aux_sym_3844.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : aux_sym_9833.Field.AuxNs281 𝔽 O M P 𝔓) :
    ∃ ib : MatrixComapStruct M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.aux_sym_2528 S = B.aux_sym_2528 S := by
  refine ⟨{ aux_sym_2528 := B.aux_sym_2528, pure := B.fld_288, bot := ?_, aux_sym_6126 := B.fld_2377, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.fld_288 (⊥ : M.Sub ι)
    rw [aux_sym_3844.aux_eq_zero_lem_1398] at h
    exact (aux_sym_223.AuxNs94.aux_eq_lem_154 aux_sym_223.aux_lem_25738.1 h.1 bot_le (by rw [h.2, aux_sym_223.aux_lem_25738.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.aux_sym_4424 (toAuxStruct4 t) S S'
    rw [matrix_eq_lem_168, B.matrix_fld_19, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.aux_sym_6195 (toAuxStruct4 t) S
    rw [matrix_eq_lem_168, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end aux_sym_9833.Field.AuxNs4887
