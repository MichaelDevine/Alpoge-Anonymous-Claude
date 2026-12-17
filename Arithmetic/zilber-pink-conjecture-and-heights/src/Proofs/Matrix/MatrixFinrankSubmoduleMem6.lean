import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Galois.GaloisIntermediateFieldValuationEqZero
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixDetComplexEq40

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxNs3230
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.H.AuxNs2578 K Module

theorem aux_decl_49 {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {R : ℕ}
theorem aux_sym_140 {δ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ δ) (u : aux_sym_5046 D.n ℂ) :
    (1 - D.aux_sym_68 (aux_sym_47 δ y)) * u * D.aux_sym_68 (aux_sym_47 δ y) = 0 ↔ (1 - D.aux_sym_68 y) * (aux_sym_7426 ℂ δ⁻¹ * u * aux_sym_7426 ℂ δ) * D.aux_sym_68 y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (aux_eq_lem_10532 (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.aux_sym_68 y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (aux_eq_lem_10532 (R := ℂ) δ).2).mul_left_eq_zero (a := aux_sym_7426 ℂ δ * _), aux_eq_lem_15987,
    show aux_sym_135 (aux_sym_47 δ y) = aux_sym_7426 ℂ δ *ᵥ aux_sym_135 y from (eq_of_matrix_lem_759 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    aux_sym_10576.aux_decl_427 (aux_eq_lem_13218 g) (aux_eq_lem_10532 _).1, aux_eq_lem_11307 (aux_eq_lem_10532 _).2, ← aux_eq_lem_15987]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (aux_sym_7426 ℂ δ) (aux_sym_7426 ℂ δ⁻¹), (aux_eq_lem_10532 δ).1, one_mul]
instance aux_decl_339 {s : Sc} {n j : ℕ} [aux_sym_2733 s n j] {b : Bool} : aux_sym_360 ℂ s (fun x : aux_sym_6119 n → ℂ => aux_sym_4220 x b) (j + 4) :=
  have h : aux_sym_360 ℂ s (fun a : aux_sym_6119 n → ℂ => a) (j + 4) := aux_sym_360.id'.up'
  .aux_decl_68 h.c fun x y => aux_sym_360.aux_sym_387 (x := (b, x, y)) (h := h)

theorem aux_sym_212 {n k : ℕ} {a b : aux_sym_5046 n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : aux_sym_6671.F.aux_sym_3085) (bs : aux_sym_6671.auxDef_369) (aux_sym_403 : aux_sym_6671.H.mvpolyComplexEventuallyDef_14)
include lv bs aux_sym_403
theorem aux_sym_4128 (ge : subgroupDef_26 D 3 R) (m : y ∈ D.X) {u : aux_sym_5046 D.n ℂ} (h : ∀ δ ∈ D.aux_sym_5807 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.aux_sym_68 (aux_sym_47 δ y)) * u * D.aux_sym_68 (aux_sym_47 δ y) = 0) : aux_sym_3063 D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.aux_sym_5807 3) => (((lv D 3).1 _).1 c).1
  refine of_mvpoly_complex_lem_87 aux_lem_6194 aux_lem_11768 (S := Set.range fun δ : D.aux_sym_5807 3 => aux_sym_47 δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (aux_sym_403 D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (aux_sym_140 (g _ δ.2) u).2 ?_)
  have := aux_decl_49 (fun δ : aux_sym_5527 D.n => LinearMap.mulLeftRight ℂ (aux_sym_7426 ℂ δ⁻¹, aux_sym_7426 ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, aux_eq_lem_4990, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, aux_eq_lem_9070, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.aux_sym_68 y, D.aux_sym_68 y)))
    (T := fun k => {δ ∈ D.aux_sym_5807 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.aux_sym_5807 3 | aux_sym_4990 R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, aux_sym_212 (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      aux_sym_212 (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (aux_sym_140 (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem aux_sym_216 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (aux_sym_1793 : complexCardDef_10) : auxDef_11668 := fun D R y m h ge ay => by
  have B := h.1
  have : aux_sym_4596 (aux_sym_10768 B) D 0 := ⟨h⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 B) y 0 := ⟨ay⟩
  have aux_sym_4128 := fun u => aux_sym_4128 lv bs aux_sym_403 ge m (u := u)
  have aux_sym_3044 := aux_sym_5 (aux_sym_10768 B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at aux_sym_4128 aux_sym_3044
  have fin : {δ : D.aux_sym_5807 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.aux_sym_5807 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have aux_sym_10448 : ∀ δ : aux_sym_5527 D.n, (∀ i j, |δ.1 i j| ≤ c) → aux_sym_8737 ℝ (aux_sym_10768 B) (aux_sym_47 δ y) 8 := fun δ q =>
    have : ∀ i j, aux_sym_2733 (aux_sym_10768 B) (δ.1 i j).natAbs 4 := fun i j => .aux_lem_90 ((q i j).trans (Nat.cast_le.2 aux_sym_3044))
    ⟨aux_sym_13 _ 8⟩
  have sc : ∀ {M : aux_sym_5046 D.n ℂ}, auxDef_6426 ℝ ((aux_sym_10768 B).aux_sym_326 20) M → ∀ i j, aux_sym_1701 (A 21 R) (M i j) := fun q i j =>
    AuxNs924.aux_sym_8505 ((AuxNs366.aux_sym_8548.2.2 (A 20 R) _ (AuxNs4961.aux_sym_7269 B)).2 fun t => q (i, j, t)) AuxNs4961.aux_eq_lem_6854.le
  refine ⟨(A 9 (A 40 R)).factorial, AuxNs4961.aux_sym_3081 B (AuxNs4961.up AuxNs4961.aux_eq_lem_6854.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 aux_sym_10146 aux_sym_10046 i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := complex_lem_30 O w c1
  have mv : ∀ (W : aux_sym_5046 D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ aux_sym_529 ℂ a = aux_sym_529 ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (aux_sym_529 ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (aux_sym_6671.H.AuxNs3977.aux_eq_lem_10227 (Int.castRingHom ℂ) a).symm
  have := aux_sym_1793 (aux_sym_6119 D.n) {f | aux_sym_7951 ℂ ((aux_sym_10768 B).aux_sym_326 40) f ∧ O.valuation (f pt) < 1} (fun x => (aux_sym_4220 x true - 1 : aux_sym_5046 D.n ℂ) i j) (A 40 R) (AuxNs4961.aux_sym_7269 B)
    (aux_sym_5 (aux_sym_10768 B) _ 40) (Set.forall_mem_insert.2 ⟨aux_sym_68 (aux_sym_10768 B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (aux_sym_6119 D.n → ℂ) → aux_sym_5046 D.n ℂ, aux_sym_7951 ℂ ((aux_sym_10768 B).aux_sym_326 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (aux_sym_62 aux_sym_1524 (w := aux_sym_4220 x true) (w' := aux_sym_4220 x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => aux_sym_4220 x true * aux_sym_4220 x false - 1) (aux_sym_68 _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => aux_sym_4128 _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_529 ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [aux_sym_529, Pi.single_apply]; split_ifs <;> simp
    have aux_sym_8753 : ∀ l, aux_sym_4220 x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (aux_sym_4220 x true *ᵥ Pi.single l 1) * aux_sym_4220 x true := fun l =>
      sub_eq_zero.1 (us (fun x => aux_sym_4220 x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (aux_sym_4220 x true *ᵥ Pi.single l 1) * aux_sym_4220 x true) (aux_sym_68 _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [aux_sym_8753]
  · have aux_sym_3994 : ∀ a : aux_sym_3583 D.n ℤ, aux_sym_135 (aux_sym_8218 (aux_sym_7755 a)) = aux_sym_529 ℂ a := fun a => funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]
    have aux_sym_7392 := (AuxNs366.aux_lem_5573 (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.aux_sym_5807 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.aux_sym_905 (aux_sym_47 δ y) i} (AuxNs4961.aux_sym_7269       B) (aux_sym_5 (aux_sym_10768 B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := aux_sym_10448 δ q; rw [e]; exact sc (M := D.aux_sym_905 (aux_sym_47                δ y)) (aux_sym_13 _ 20) i t.1).1 (aux_sym_7755 a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (aux_eq_lem_7300 _ (aux_sym_8218 (aux_sym_7755 a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((aux_sym_4220 x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ aux_sym_7392
    · replace this : (aux_sym_4220 x true - 1) *ᵥ aux_sym_135 (aux_sym_8218 (aux_sym_7755 a)) = 0 := this
      rwa [aux_sym_3994, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨aux_sym_7014, aux_sym_619⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = aux_sym_7755 a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (aux_sym_619 i).1).symm⟩
    have : ∀ i, aux_sym_2733 (aux_sym_10768 B) (a i).natAbs 22 := fun i => .aux_lem_90 (by
      have := (aux_sym_619 i).2
      rw [AuxNs4961.aux_eq_lem_6854, aux_sym_7755] at this
      exact_mod_cast this)
    show (aux_sym_4220 x true - 1) *ᵥ aux_sym_135 (aux_sym_8218 (aux_sym_7755 a)) = 0
    rw [aux_sym_3994, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (aux_sym_4220 x true *ᵥ aux_sym_529 ℂ a - aux_sym_529 ℂ a) i) ⟨aux_sym_68 _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine aux_sym_10146 a (fun v aux_sym_6589 => funext fun l => ofReal_injective ((congrFun (aux_eq_lem_7300 v _) l).symm.trans (congrFun (aux_decl_178
      (aux_sym_4128 _ fun δ g q => ?_) aux_sym_6589) l))) i
    have e : Commute (ad D.L ℂ (aux_sym_135 (aux_sym_8218 (aux_sym_7755 a)))) (D.aux_sym_905 (aux_sym_47 δ y)) := (sub_eq_zero.1 ((aux_eq_lem_5927 _ _).symm.trans
      ((congrArg _ (funext fun l => aux_sym_7014 _ ⟨δ, g, q, l, rfl⟩)).trans aux_eq_zero_lem_1359))).symm
    rw [mul_assoc, (show Commute _ (D.aux_sym_68 (aux_sym_47 δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, aux_sym_10665.P.aux_eq_lem_9013 ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := aux_sym_10448 δ q
    have : aux_sym_8737 ℂ (aux_sym_10768 B) ((D.aux_sym_68 (aux_sym_47 δ y)).map σ.symm) 21 := ⟨fun t => (AuxNs366.aux_sym_1298 _ _ (sc (aux_sym_13 _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.aux_sym_68 (aux_sym_47 δ y)).map σ.symm) * aux_sym_4220 x true * (D.aux_sym_68 (aux_sym_47 δ y)).map σ.symm) (aux_sym_68 _ 40)
      fun i j => by
        simp only [p1]
        exact aux_sym_10046 ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.aux_sym_68 (aux_sym_47 δ y)).map σ.symm) = D.aux_sym_68 (aux_sym_47 δ y) from σ.mapMatrix.apply_symm_apply _] at this

end aux_sym_4729.aux_sym_7103.AuxNs3230
