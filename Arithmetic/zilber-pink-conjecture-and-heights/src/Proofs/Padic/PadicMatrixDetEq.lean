import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162
import Proofs.Padic.PadicMatrixSubmoduleNeZero
import Proofs.Polynomial.PolyMatrixTrace4
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E.PadicMatrixNs
open Matrix Filter Topology aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395)
variable {n : ℕ} {L : MatrixSumStruct n}

theorem aux_decl_399 (A : aux_sym_5046 n ℤ) (m : ℕ) : ∃ C : aux_sym_5046 n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem aux_decl_131 (C : aux_sym_5046 n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : aux_sym_5046 n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : aux_sym_5046 n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : aux_sym_5046 n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (h_step_17576 e1.symm))
where h_step_17576 {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem aux_sym_7098 (S T : aux_sym_5046 n ℤ) (h : S.det ≠ 0) (b : aux_sym_3583 n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem aux_lem_14144 (b : aux_sym_3583 n K) (m : ℕ) : m ≠ 0 → ∀ A : aux_sym_5046 n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have aux_sym_7858 : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, aux_sym_7858] at e
      have aux_sym_755 := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at aux_sym_755
      exact aux_sym_7098 _ _ (aux_decl_131 _ (by norm_num)) b aux_sym_755
    · obtain ⟨C, e1⟩ := aux_decl_399 A m
      rw [e1] at e
      exact aux_sym_7098 _ _ (aux_decl_131 C h) b e

def aux_sym_3340 (V : Set (aux_sym_3583 n K)) (V' : Submodule K (aux_sym_3583 n K)) : Submodule K (aux_sym_5046 n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem aux_eq_lem_14678 (γ : aux_sym_5527 n) : (aux_sym_3395 γ.1).map (Rat.cast : ℚ → K) = aux_sym_7426 K γ := by
  ext i j; simp [aux_sym_3395]

theorem aux_sym_7747 {Γ : Subgroup (aux_sym_5527 n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = aux_sym_3395 γ.1 - 1})
    (S : Submodule K (aux_sym_5046 n K)) (hS : ∀ γ ∈ Γ, aux_sym_7426 K γ - 1 ∈ S) (y : aux_sym_3583 n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = aux_sym_3395 γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← aux_eq_lem_14678] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem aux_sym_1508 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (X : aux_sym_5046 n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → aux_sym_5046 n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ aux_sym_10576 L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine eq_of_matrix_lem_467 aux_sym_5952 fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (aux_sym_5248 L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : aux_sym_5046 n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, aux_sym_5935, aux_sym_8511, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open AuxNs4262

variable (l) in
def aux_decl_187 (Γ : Subgroup (aux_sym_5527 n)) : Submonoid (aux_sym_5046 n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = aux_sym_7426 ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, aux_eq_lem_9070.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (aux_eq_lem_4990 γ δ).symm⟩

theorem of_subgroup_lem_16 (Γ : Subgroup (aux_sym_5527 n)) : aux_sym_5701 (aux_decl_187 l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(aux_sym_10707 zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, aux_eq_lem_10532 γ⟩

theorem aux_sym_10587 : auxDef_2037 := by
  intro D l _ Γ le sp
  have aux_sym_1524 : ∀ γ ∈ Γ, auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 3 γ.1 1 := fun γ m => ((aux_lem_8125 D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ aux_decl_187 l Γ, aux_sym_10576 D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact aux_eq_lem_13218 (aux_sym_1524 γ m).1
  have aux_sym_2926 := of_subgroup_lem_16 (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (aux_sym_3583 D.n ℚ_[l]), ∀ x, x ∈ W ↔ aux_sym_6854 l (aux_decl_187 l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(aux_decl_380 l (aux_decl_187 l Γ)).comap (aux_sym_5248 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ aux_sym_3340 (W : Set (aux_sym_3583 D.n ℚ_[l])) W := aux_sym_7747 sp _ fun γ m x aux_sym_4537 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) aux_sym_4537
    rw [aux_eq_lem_8366 (aux_sym_1524 γ m).1]
    exact ((hW x).1 aux_sym_4537).conj aux_sym_2926 ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (aux_eq_lem_10532 γ).1
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b aux_sym_9404 => by
    have aux_sym_5336 : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w aux_sym_4542 =>
      eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := aux_eq_lem_8861 (L := D.L) w (Pi.single i 1) b
        rw [aux_eq_lem_10312, neg_dotProduct, (aux_sym_9003 W b).1 aux_sym_9404 _ (id _ w aux_sym_4542), neg_inj] at e
        simpa using e.symm)
    have aux_sym_5555 : ∀ y, ad D.L ℚ_[l] y ∈ aux_sym_3340 {b} ⊥ := aux_sym_7747 sp _ fun γ m x aux_sym_4537 => by
      obtain rfl : x = b := aux_sym_4537
      obtain ⟨j, aux_sym_3336, aux_sym_8253⟩ := aux_sym_9569 aux_sym_2926 ⟨γ, m, rfl⟩ (pow_pos (aux_sym_6612 (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := aux_sym_6360 (l := l) aux_sym_8253.le
      have aux_sym_9440 : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ aux_decl_187 l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show aux_sym_7426 ℚ_[l] γ ∈ aux_decl_187 l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := aux_sym_1508 D.mem X _ a (fun k => ⟨pow_ne_zero k aux_sym_7933, hm _ (aux_sym_9440 k)⟩) aux_sym_10808 a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (aux_sym_5336 w ((hW w).2 (aux_sym_6854.of_tendsto_nhds_lem_21 aux_sym_9440 a2))) i)
      have e2 : (aux_sym_7426 ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (aux_sym_1524 γ m).2
      have aux_sym_7858 : γ.1 - 1 = (3 : ℤ) • (of A : aux_sym_5046 D.n ℤ) := Matrix.ext fun p q => hA p q
      have aux_sym_755 := aux_lem_14144 x j aux_sym_3336.ne' (of A) (by rw [← aux_sym_7858, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← aux_sym_7858, map_sub, map_one] at aux_sym_755
      exact aux_sym_755
    refine aux_eq_zero_lem_300 D.mem (aux_lem_10768 fun u v => ?_)
    rw [aux_eq_lem_10312, show ad D.L ℚ_[l] v *ᵥ b = 0 from aux_sym_5555 v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← aux_sym_6212 W, aux_sym_9003]
    intro x aux_sym_4537
    rw [z x aux_sym_4537, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := AuxNs4262.aux_sym_10587 (l := l) aux_sym_2926 {g | aux_sym_10576 D.L g} (fun g m x aux_sym_4537 => (hm g m).mul aux_sym_4537) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := aux_sym_1508 D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g aux_sym_4870 d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g aux_sym_4870.2 ((aux_sym_580 e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [aux_sym_274, aux_eq_lem_14678]
  exact (aux_sym_580 e').1 d'

end aux_sym_6671.E.PadicMatrixNs
