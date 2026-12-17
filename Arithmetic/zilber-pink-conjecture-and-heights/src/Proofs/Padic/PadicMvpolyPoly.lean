import Proofs.Padic.PadicPolyMatrix8
import Proofs.Matrix.MatrixSubmoduleLinearMapLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.A
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module
open aux_sym_2639 (aux_sym_6650 aux_sym_8252)
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n}

abbrev up : aux_sym_5046 n ℤ_[l] →+* aux_sym_5046 n ℚ_[l] := (algebraMap ℤ_[l] ℚ_[l]).mapMatrix
abbrev aux_sym_9054 : aux_sym_5046 n ℤ_[l] →+* aux_sym_5046 n (ZMod l) := (PadicInt.toZMod (p := l)).mapMatrix
theorem aux_lem_5275 : Function.Injective (up (n := n) (l := l)) := Matrix.map_injective Subtype.val_injective
theorem aux_eq_lem_9077 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ 1) : ∃ B, up B = A := ⟨of fun i j => ⟨A i j, padic_norm_iff_lem_2.1 h i j⟩, rfl⟩
theorem alg_hom_eq_of_norm_lem {x : aux_sym_3583 n ℚ_[l]} (h : ‖x‖ ≤ 1) : ∃ y : aux_sym_3583 n ℤ_[l], (fun i => algebraMap ℤ_[l] ℚ_[l] (y i)) = x :=
  ⟨fun i => ⟨x i, (norm_le_pi_norm x i).trans h⟩, rfl⟩
theorem alg_hom_norm_le_lem_2 (y : aux_sym_3583 n ℤ_[l]) : ‖fun i => algebraMap ℤ_[l] ℚ_[l] (y i)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (y i).2
theorem aux_sym_8697 {z : ℤ_[l]} : PadicInt.toZMod z = 0 ↔ ‖algebraMap ℤ_[l] ℚ_[l] z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; rfl
theorem aux_eq_lem_9345 {A B : aux_sym_5046 n ℤ_[l]} (h : ‖up A - up B‖ < 1) : aux_sym_9054 A = aux_sym_9054 B := by
  rw [← map_sub] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => aux_sym_8697.2 ((aux_sym_580 one_pos).1 h i j)

omit [Fact l.Prime] in
theorem trace_finrank_eq_lem_2 {K : Type} [Field K] {u : aux_sym_5046 n K} (h : u * u = u) : (1 - u).trace = finrank K (LinearMap.ker (toLin' u)) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨fun x => show u *ᵥ (1 - u) *ᵥ x = 0 by rw [mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec],
    fun x m => show (1 - u) *ᵥ x = x by rw [sub_mulVec, one_mulVec, show u *ᵥ x = 0 from m, sub_zero]⟩
omit [Fact l.Prime] in
theorem aux_lem_27477 {K : Type} [Field K] {Y : aux_sym_5046 n K} {ρ : ℕ} (h : Y.charpoly.coeff ρ ≠ 0) : finrank K (LinearMap.ker (toLin' Y)) ≤ ρ :=
  (Submodule.finrank_mono (t := End.maxGenEigenspace (toLin' Y) 0) fun x m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using m⟩).trans
    ((LinearMap.finrank_maxGenEigenspace_zero_eq _).trans_le (Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [charpoly_toLin'])))
theorem finrank_linear_map_lt_of_coeff_lem (ln : n < l) {Y u : aux_sym_5046 n ℤ_[l]} (id : u * u = u) {k ρ : ℕ} (a : aux_sym_9054 Y ^ (k + 1) = aux_sym_9054 u)
    (h : ∀ i ≤ ρ, (aux_sym_9054 Y).charpoly.coeff i = 0) : ρ < finrank ℚ_[l] (LinearMap.ker (toLin' (up u))) := by
  have id' : aux_sym_9054 u * aux_sym_9054 u = aux_sym_9054 u := by rw [← map_mul, id]
  have e1 := trace_finrank_eq_lem_2 (u := up u) (by rw [← map_mul, id])
  have e2 := trace_finrank_eq_lem_2 id'
  rw [← map_one up, ← map_sub, ← map_natCast (algebraMap ℤ_[l] ℚ_[l])] at e1
  rw [← map_one aux_sym_9054, ← map_sub] at e2
  have aux_sym_7858 := (AddMonoidHom.map_trace (PadicInt.toZMod (p := l)) (1 - u)).trans e2
  rw [Subtype.val_injective ((AddMonoidHom.map_trace (algebraMap ℤ_[l] ℚ_[l]) (1 - u)).trans e1), map_natCast,
    ZMod.natCast_eq_natCast_iff] at aux_sym_7858
  rw [aux_sym_7858.eq_of_lt_of_lt ((Submodule.finrank_le _).trans_lt (by simpa using ln)) ((Submodule.finrank_le _).trans_lt (by simpa using ln))]
  refine lt_of_lt_of_le ?_ (Submodule.finrank_mono (s := End.maxGenEigenspace (toLin' (aux_sym_9054 Y)) 0) fun x m => ?_)
  · rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    exact Polynomial.le_natTrailingDegree (charpoly_monic _).ne_zero fun i m => h i (Nat.lt_succ_iff.1 m)
  · obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    rw [zero_smul, sub_zero] at hj
    rw [← IsIdempotentElem.pow_succ_eq j id', ← a, ← pow_mul, toLin'_pow]
    exact End.pow_map_zero_of_le (by nlinarith) hj

omit [Fact l.Prime] in
theorem aux_lem_33231 {K : Type} [Field K] [CharZero K] {X H : aux_sym_5046 n K} (h : X * H - H * X = X) : IsNilpotent X := by
  by_contra nn
  refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) (fun j => End.hasEigenvalue_of_hasEigenvector
    (x := X ^ j) ⟨End.mem_eigenspace_iff.2 ?_, fun z => nn ⟨j, z⟩⟩)
    (End.finite_hasEigenvalue (LinearMap.mulRight K H - LinearMap.mulLeft K H))
  show X ^ j * H - H * X ^ j = _
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, eq_add_of_sub_eq h, mul_add, ← mul_assoc, eq_add_of_sub_eq ih, Nat.cast_succ, add_smul,
      one_smul, add_mul, smul_mul_assoc, mul_assoc]; abel

omit [Fact l.Prime] in
theorem eq_of_det_lem_53 {k : Type} [Field k] (u : (aux_sym_9261 L k).det ≠ 0) {P : aux_sym_5046 n k} (id : P * P = P) (aux_sym_6198 : Pᵀ * aux_sym_9261 L k = aux_sym_9261 L k * P) {y : aux_sym_3583 n k}
    (m : P *ᵥ y = y) (c : ad L k y * P = P * ad L k y) (nil : IsNilpotent (ad L k y)) : ∃ h, (ad L k y * P) *ᵥ h = y := by
  by_contra f
  have kf : ∀ x y, (P *ᵥ x) ⬝ᵥ aux_sym_9261 L k *ᵥ y = x ⬝ᵥ aux_sym_9261 L k *ᵥ P *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, aux_sym_6198]
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L k y * P).mulVecLin) f inferInstance
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x ⬝ᵥ aux_sym_9261 L k *ᵥ z = φ x := ⟨(aux_sym_9261 L k)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  have e : ad L k y *ᵥ P *ᵥ z = 0 := aux_eq_zero_lem_341 u fun x => by
    rw [← neg_eq_zero, ← aux_eq_lem_8861, ← kf, mulVec_mulVec, ← c, hz]
    exact q.le ⟨_, ⟨x, rfl⟩, rfl⟩
  have e' := aux_eq_lem_5927 (L := L) y (P *ᵥ z)
  rw [e, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at e'
  refine p ?_
  rw [← hz, ← m, kf, trace_eq_lem_82]
  exact (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right e' nil)).eq_zero

variable {π : aux_sym_5046 n ℚ_[l]} {V : aux_sym_6650 n ℚ_[l]}
theorem eq_of_det_lem_9 (u : (aux_sym_9261 L ℚ_[l]).det ≠ 0) (h : aux_sym_1158 L π V) {y : aux_sym_3583 n ℚ_[l]} (m : ∀ x ∈ V, ad L ℚ_[l] y *ᵥ x ∈ V) :
    ad L ℚ_[l] y * π = π * ad L ℚ_[l] y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← aux_eq_lem_4312 h (m _ (aux_sym_2526 h x)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact aux_eq_zero_lem_341 u fun w => by
    rw [← aux_eq_lem_6726 h, ← neg_eq_zero, ← aux_eq_lem_8861, ← aux_eq_lem_4312 h (m _ (aux_sym_2526 h w)), aux_eq_lem_6726 h, mulVec_sub π, aux_eq_lem_4312 h (aux_sym_2526 h x), sub_self,
      mulVec_zero, dotProduct_zero]

theorem ne_zero_of_det_norm_lem (ln : n < l) (u1 : ‖(aux_sym_9261 L ℚ_[l]).det‖ = 1) (h : aux_sym_1158 L π V) {y : aux_sym_3583 n ℚ_[l]} (m : y ∈ V) (n1 : ‖y‖ = 1) {k : ℕ}
    (t : ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1) : ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z)) := by
  have c := eq_of_det_lem_9 (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)) h (h.2.2.2.2 y m)
  obtain ⟨x, aux_sym_4537, aux_sym_8270, d⟩ : ∃ x ∈ V, ‖x‖ ≤ 1 ∧ ‖(ad L ℚ_[l] x - 1) *ᵥ y‖ < 1 := by
    have f := aux_eq_lem_4312 h m
    obtain ⟨P, rfl⟩ := aux_eq_lem_9077 ((aux_sym_8874 zero_le_one).1 h.1)
    obtain ⟨y, rfl⟩ := alg_hom_eq_of_norm_lem n1.le
    rw [← aux_eq_lem_10227] at c t
    obtain ⟨x, hx⟩ := eq_of_det_lem_53 (L := L) (P := aux_sym_9054 P) (y := fun i => PadicInt.toZMod (y i)) (by
        rw [← aux_eq_lem_6327 (PadicInt.toZMod (p := l)), ← RingHom.map_det, Ne, aux_sym_8697, RingHom.map_det, aux_eq_lem_6327, u1]; exact lt_irrefl 1)
      (by rw [← map_mul, aux_lem_5275 ((map_mul _ _ _).trans h.2.1)]) (by
        have aux_sym_8803 : Pᵀ * aux_sym_9261 L ℤ_[l] = aux_sym_9261 L ℤ_[l] * P := aux_lem_5275 (by rw [map_mul, map_mul, aux_eq_lem_6327]; exact h.2.2.1)
        have := congrArg aux_sym_9054 aux_sym_8803
        rw [map_mul, map_mul, aux_eq_lem_6327] at this
        exact this)
      (by rw [aux_eq_lem_2050, show P *ᵥ y = y from funext fun i => Subtype.val_injective (congrFun ((aux_eq_lem_2050 _ P y).symm.trans f) i)])
      (by rw [← aux_eq_lem_10227, ← map_mul, ← map_mul, aux_lem_5275 ((map_mul _ _ _).trans (c.trans (map_mul _ _ _).symm))])
      ⟨k + 1, by rw [← aux_eq_lem_10227, ← map_pow, aux_eq_lem_9345 (B := 0) (by rwa [map_zero, sub_zero, map_pow]), map_zero]⟩
    choose x' hx' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (x i)
    rw [← funext hx', ← aux_eq_lem_10227, ← map_mul, aux_eq_lem_2050] at hx
    refine ⟨_, neg_mem (aux_sym_2526 h _), (norm_neg _).trans_le ((norm_le_lem_24 ((aux_sym_8874 zero_le_one).1 h.1) _).trans (alg_hom_norm_le_lem_2 x')), ?_⟩
    rw [sub_mulVec, one_mulVec, aux_eq_lem_14178, neg_mulVec, ← aux_eq_lem_10312, mulVec_mulVec, ← aux_eq_lem_10227, ← map_mul, aux_eq_lem_2050]
    exact (pi_norm_lt_iff one_pos).2 fun i => by
      rw [Pi.sub_apply, ← map_sub, ← aux_sym_8697, map_sub, congrFun hx i, sub_self]
  have h_step_6638 := (aux_lem_11114 (L := L) x).trans aux_sym_8270
  obtain ⟨Q, h_step_46465, mQ, aux_sym_5078, id, -, cl⟩ := aux_sym_1480 (aux_sym_3742 h_step_6638 E.AuxNs4262.aux_decl_242)
  have aux_sym_10768 : ad L ℚ_[l] x - 1 ∈ aux_sym_472 V := sub_mem (h.2.2.2.2 x aux_sym_4537) (one_mem _)
  obtain ⟨z, hz⟩ : ∃ z, z = y - ((ad L ℚ_[l] x - 1) * Q) *ᵥ y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := fun e => by
    rw [hz, sub_eq_zero, aux_sym_5078, ← mulVec_mulVec] at e
    exact (n1.symm.trans_le ((congrArg norm e).trans_le (norm_le_lem_24 h_step_46465 _))).not_gt d
  have aux_sym_7755 := (cl z).1 (by rw [hz, mulVec_sub, mulVec_mulVec, id, sub_self])
  rw [map_sub, toLin'_one, ← End.one_eq_id, ← one_smul ℚ_[l] (1 : End _ _)] at aux_sym_7755
  exact ⟨x, aux_sym_4537, z, hz ▸ sub_mem m (mul_mem aux_sym_10768 (mQ (aux_sym_472 V).toSubmodule fun k => (aux_sym_472 V).pow_mem aux_sym_10768 k) y m), fun e => (aux_sym_7755.aux_sym_7358 (c := -1) (by simp [e]) z0).ne
    (by simp), n, aux_lem_15073 ln aux_sym_8270 (aux_sym_7755.map ((Commute.refl _).sub_left ((Commute.one_left _).smul_left _)) (of_norm_lem_15 aux_sym_8270))⟩

theorem aux_sym_4323 {d m : ℕ} {F : MvPolynomial (Fin d) ℤ_[l]} (hom : F.IsHomogeneous m) (m0 : m ≠ 0) (h : m < d) :
    ∃ c : Fin d → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ PadicInt.toZMod (MvPolynomial.eval c F) = 0 := by
  classical
  replace hom := hom.map (PadicInt.toZMod (p := l))
  have z0 : MvPolynomial.eval (0 : Fin d → ZMod l) (MvPolynomial.map (PadicInt.toZMod (p := l)) F) = 0 := by
    rw [MvPolynomial.eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simpa using m0.symm)
  have aux_sym_3308 := char_dvd_card_solutions l (hom.totalDegree_le.trans_lt (h.trans_eq (Fintype.card_fin d).symm))
  obtain ⟨⟨c, hc⟩, c0⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : l.Prime).one_lt.trans_le (Nat.le_of_dvd
    (Fintype.card_pos_iff.2 ⟨⟨0, z0⟩⟩) aux_sym_3308)) ⟨0, z0⟩
  choose c' hc' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c i)
  obtain rfl : (fun i => PadicInt.toZMod (c' i)) = c := funext hc'
  refine ⟨c', fun e => c0 (Subtype.ext e), Eq.trans ?_ hc⟩
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp _ _ _
theorem of_norm_lem_44 {h x y : aux_sym_3583 n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : aux_sym_995 (toLin' (ad L ℚ_[l] h)) x) (b : aux_sym_995 (toLin' (ad L ℚ_[l] h)) y) :
    aux_sym_995 (toLin' (ad L ℚ_[l] h)) (ad L ℚ_[l] x *ᵥ y) := by simpa using of_norm_lem_39 n1 (c := 0) (by simp) a (by simpa using b)

set_option maxHeartbeats 1000000 in
theorem aux_lem_17511 : detNormDef_5 := by
  rintro n L l _ ⟨J, aux_sym_5952⟩ ln u1 π V h
  induction hd : finrank ℚ_[l] V using Nat.strong_induction_on generalizing π V with
  | _ d ih =>
  intro aux_sym_2268
  by_contra no
  have u := det_ne_zero_lem_7 (R := ℚ_[l]) aux_sym_5952
  obtain ⟨V', hV'⟩ : ∃ V', V' = Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b} := ⟨_, rfl⟩
  have le : V' ≤ V := hV' ▸ Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact h.2.2.2.2 a p b q)
  have aux_sym_1028 : ∀ a ∈ V, ∀ b ∈ V, ad L ℚ_[l] a *ᵥ b ∈ V' := fun a p b q => hV' ▸ Submodule.subset_span ⟨a, p, b, q, rfl⟩
  obtain ⟨P, rfl⟩ := aux_eq_lem_9077 ((aux_sym_8874 zero_le_one).1 h.1)
  obtain ⟨j, hj⟩ : ∃ j : aux_sym_3583 n ℤ_[l] →ₗ[ℤ_[l]] aux_sym_3583 n ℚ_[l], ∀ x, j x = fun i => algebraMap ℤ_[l] ℚ_[l] (x i) :=
    ⟨(Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft _, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[l] (aux_sym_3583 n ℤ_[l]), ∀ x, x ∈ N ↔ j x ∈ V' := ⟨(V'.restrictScalars _).comap j, fun _ => Iff.rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[ℤ_[l]] End ℤ_[l] (aux_sym_3583 n ℤ_[l]), ∀ x, φ x = toLin' (ad L ℤ_[l] x.1 * P) :=
    ⟨(toLin' (R := ℤ_[l]) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ LinearMap.mulRight _ P ∘ₗ aux_sym_5248 L ℤ_[l] ∘ₗ N.subtype, fun _ => rfl⟩
  let b := finBasis ℤ_[l] N
  have ev : ∀ c i, MvPolynomial.eval c ((φ.polyCharpoly b).coeff i) = (ad L ℤ_[l] (b.equivFun.symm c).1 * P).charpoly.coeff i :=
    fun c i => by
    have := φ.polyCharpoly_coeff_eval b (b.equivFun.symm c) i
    rwa [hφ, charpoly_toLin', ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  have gen : ∀ c₀, ∃ c, finrank ℚ_[l] (LinearMap.ker (toLin' (ad L ℚ_[l] (j (b.equivFun.symm (c₀ + (l : ℤ_[l]) ^ 3 • c)).1) * up P))) ≤
      φ.nilRank := fun c₀ => by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero b (MvPolynomial.funext_set (fun i => Set.range fun t => c₀ i + (l : ℤ_[l]) ^ 3 * t)
      (fun i => Set.infinite_range_of_injective fun s t e => mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2
        (Fact.out : l.Prime).ne_zero)) (add_left_cancel e)) fun x m => ?_)
    choose c hc using fun i => m i trivial
    obtain rfl : c₀ + (l : ℤ_[l]) ^ 3 • c = x := funext hc
    rw [map_zero, ev]
    refine by_contra fun k => (z c).not_ge (aux_lem_27477 ?_)
    rw [hj, ← aux_eq_lem_10227, ← map_mul, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map]
    exact fun e => k (Subtype.val_injective e)
  have rk : finrank ℚ_[l] V' ≤ finrank ℤ_[l] N := (Submodule.finrank_mono (t := Submodule.span ℚ_[l] (Set.range fun i => j (b i).1))
    fun x m => by
      obtain ⟨k, hk⟩ := (aux_decl_442 (l := l) ‖x‖ one_pos).exists
      obtain ⟨y, hy⟩ := alg_hom_eq_of_norm_lem (x := (l : ℚ_[l]) ^ k • x) (by rw [norm_smul, norm_pow]; exact hk.le)
      rw [← hj] at hy
      have := congrArg (j ∘ₗ N.subtype) (b.sum_repr ⟨y, (hN y).2 (hy ▸ V'.smul_mem _ m)⟩)
      rw [map_sum] at this
      refine (Submodule.smul_mem_iff _ (pow_ne_zero k (aux_sym_7933 (l := l)))).1 ((this.trans hy) ▸ sum_mem fun i _ => ?_)
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have dg : n - φ.nilRank < finrank ℤ_[l] N := by
    obtain ⟨c, hc⟩ := gen 0
    have aux_sym_4537 := (hN _).1 (b.equivFun.symm (0 + (l : ℤ_[l]) ^ 3 • c)).2
    generalize j _ = x at hc aux_sym_4537
    have e := (toLin' (ad L ℚ_[l] x * up P)).finrank_range_add_finrank_ker
    have lt := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.range (toLin' (ad L ℚ_[l] x * up P))) (t := V') (lt_of_le_not_ge
      (by rintro _ ⟨w, rfl⟩; rw [toLin'_apply, ← mulVec_mulVec]; exact aux_sym_1028 x (le aux_sym_4537) _ (aux_sym_2526 h w)) fun ge => by
        obtain ⟨w, hw⟩ := ge aux_sym_4537
        rw [toLin'_apply, ← mulVec_mulVec] at hw
        refine no ⟨x, le aux_sym_4537, _, aux_sym_2526 h w, fun z => ?_, hw.symm ▸ aux_lem_33231 ((aux_eq_lem_5927 x _).symm.trans (congrArg _ hw))⟩
        obtain ⟨a, p, q⟩ := aux_sym_2268
        refine q fun b' r => ?_
        obtain ⟨w', hw'⟩ := ge (aux_sym_1028 a p b' r)
        rw [← hw, z, aux_eq_zero_lem_1359, zero_mul, map_zero] at hw'
        exact hw'.symm)
    rw [finrank_fin_fun] at e
    have d0 : 0 < finrank ℤ_[l] N := (Nat.zero_le _).trans_lt (lt.trans_le rk)
    exact (Nat.sub_lt_iff_lt_add' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))).2
      (e.symm.trans_lt ((Nat.add_lt_add_of_lt_of_le (lt.trans_le rk) hc).trans_eq (add_comm _ _)))
  have hom := (φ.polyCharpoly_coeff_isHomogeneous b φ.nilRank (n - φ.nilRank) (by
    rw [finrank_fin_fun]; exact Nat.add_sub_cancel' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))))
  obtain ⟨c, c0, hc⟩ : ∃ c : _ → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ (φ.nilRank = n ∨
      PadicInt.toZMod (MvPolynomial.eval c ((φ.polyCharpoly b).coeff φ.nilRank)) = 0) := by
    by_cases z : n - φ.nilRank = 0
    · exact ⟨1, fun e => one_ne_zero ((map_one _).symm.trans (congrFun e ⟨0, z ▸ dg⟩)), .inl (le_antisymm
        (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _)) (Nat.sub_eq_zero_iff_le.1 z))⟩
    exact (aux_sym_4323 hom z dg).imp fun _ k => ⟨k.1, .inr k.2⟩
  obtain ⟨c', hc'⟩ := gen c
  rw [ev] at hc
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] at hc'
  have lo := φ.nilRank_le_natTrailingDegree_charpoly (b.equivFun.symm c)
  rw [hφ, charpoly_toLin'] at lo
  obtain ⟨⟨w, aux_sym_4542⟩, hw⟩ : ∃ w, w = b.equivFun.symm c' := ⟨_, rfl⟩
  obtain ⟨⟨Y, aux_sym_1612⟩, hY⟩ : ∃ w, w = b.equivFun.symm c := ⟨_, rfl⟩
  rw [← hY] at hc hc' lo
  rw [← hw] at hc'
  have my := (hN Y).1 aux_sym_1612
  have n1 : ‖j Y‖ = 1 := le_antisymm (hj Y ▸ alg_hom_norm_le_lem_2 Y) (not_lt.1 fun lt => c0 (by
    rw [hj] at lt
    have h_step_38456 := (pi_norm_lt_iff one_pos).1 lt
    choose t ht using fun i => (PadicInt.norm_lt_one_iff_dvd (Y i)).1 (h_step_38456 i)
    obtain rfl : Y = (l : ℤ_[l]) • t := funext ht
    rw [map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], V'.smul_mem_iff aux_sym_7933] at my
    have := congrArg b.equivFun (show (l : ℤ_[l]) • (⟨t, (hN t).2 my⟩ : N) = _ from hY)
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact funext fun i => by simp [← this]))
  have aux_sym_7699 : up (ad L ℤ_[l] Y) = ad L ℚ_[l] (j Y) := hj Y ▸ aux_eq_lem_10227 _ Y
  generalize j Y = y at *
  have ny := (aux_lem_11114 (L := L) y).trans n1.le
  have aux_sym_1371 := eq_of_det_lem_9 u h (h.2.2.2.2 y (le my))
  obtain ⟨Q, h_step_46465, mQ, aux_sym_5078, id, ⟨k, hk⟩, cl⟩ := aux_sym_1480 ((aux_sym_1545 ny _).trans ny)
  have c2 : Commute (ad L ℚ_[l] y * ad L ℚ_[l] y) (up P) := Commute.mul_left aux_sym_1371 aux_sym_1371
  have aux_sym_6792 : Commute Q (up P) := (mQ (aux_sym_8611 (up P) 0).toSubmodule fun k => ⟨c2.pow_left k, mul_zero _⟩).1
  have aux_sym_4960 : (ad L ℚ_[l] y * ad L ℚ_[l] y)ᵀ * aux_sym_9261 L ℚ_[l] = aux_sym_9261 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) := by
    rw [transpose_mul, mul_assoc, aux_eq_lem_351, mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, mul_assoc]
  have sQ : Qᵀ * aux_sym_9261 L ℚ_[l] = aux_sym_9261 L ℚ_[l] * Q := mQ (LinearMap.eqLocus (LinearMap.mulRight _ (aux_sym_9261 L ℚ_[l]) ∘ₗ
    (transposeLinearEquiv _ _ _ _).toLinearMap) (LinearMap.mulLeft _ (aux_sym_9261 L ℚ_[l]))) fun k =>
      show ((ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k)ᵀ * aux_sym_9261 L ℚ_[l] = aux_sym_9261 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k by
        rw [transpose_pow]
        exact (SemiconjBy.pow_right (a := aux_sym_9261 L ℚ_[l]) (x := ad L ℚ_[l] y * ad L ℚ_[l] y) aux_sym_4960.symm k).eq.symm
  have h_step_55972 : ∀ x, (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) *ᵥ x = 0 ↔ aux_sym_995 (toLin' (ad L ℚ_[l] y)) x := fun x => (cl x).trans (by
    rw [toLin'_mul]
    exact ⟨fun a => aux_lem_23215 (m := 2) (of_norm_lem_15 n1.le) (by rw [pow_two]; exact a), fun a => a.mul (Commute.refl _) (of_norm_lem_15 n1.le)⟩)
  have sU : (ad L ℚ_[l] y * ad L ℚ_[l] y * Q)ᵀ * aux_sym_9261 L ℚ_[l] = aux_sym_9261 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) := by
    rw [transpose_mul, mul_assoc, aux_sym_4960, ← mul_assoc, sQ, mul_assoc, ← aux_sym_5078]
  have h_step_24890 := c2.mul_left aux_sym_6792
  obtain ⟨U, hU⟩ := aux_eq_lem_9077 ((aux_sym_1545 ((aux_sym_1545 ny _).trans ny) Q).trans h_step_46465)
  have aux_sym_5336 : ∀ x, ad L ℚ_[l] y *ᵥ x = 0 → up U *ᵥ x = 0 := fun x e => by
    rw [hU, aux_sym_5078, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
  have aux_sym_5555 : ∀ x, ad L ℚ_[l] y *ᵥ (ad L ℚ_[l] y * Q) *ᵥ x = up U *ᵥ x := fun x => by rw [hU, mulVec_mulVec, mul_assoc]
  have sz : ∀ x ∈ V, (ad L ℚ_[l] y * Q) *ᵥ x ∈ V := fun x m => by
    rw [← aux_eq_lem_4312 h m, mulVec_mulVec, (Commute.mul_left aux_sym_1371 aux_sym_6792).eq, ← mulVec_mulVec]; exact aux_sym_2526 h _
  rw [← hU] at id hk h_step_55972 sU h_step_24890
  obtain ⟨E, hE⟩ : ∃ E : aux_sym_6650 n ℚ_[l], ∀ x, x ∈ E ↔ x ∈ V ∧ up U *ᵥ x = 0 := ⟨V ⊓ LinearMap.ker (up U).mulVecLin, fun _ => Iff.rfl⟩
  have aux_sym_6829 : ∀ x ∈ V, x - up U *ᵥ x ∈ E := fun x m => (hE _).2 ⟨sub_mem m (aux_sym_5555 x ▸ h.2.2.2.2 y (le my) _ (sz x m)), by
    rw [mulVec_sub, mulVec_mulVec, id, sub_self]⟩
  by_cases all : V ≤ E
  · obtain ⟨k, hk⟩ := norm_lt_of_submodule_lem ln n1.le (hV' ▸ my) fun x m => (h_step_55972 x).1 ((hE x).1 (all m)).2
    exact no (ne_zero_of_det_norm_lem ln u1 h (le my) n1 hk)
  have aux_sym_6202 : E ≤ V := fun x m => ((hE x).1 m).1
  by_cases aux_sym_1303 : ∃ x ∈ E, ¬ E ≤ aux_sym_6806 L x
  · have c1 : Commute (1 - up U) (up P) := (Commute.one_left _).sub_left h_step_24890
    obtain ⟨x, p, z, q, r⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge aux_sym_6202 all)) ((1 - up U) * up P) E
      ⟨(aux_sym_8874 zero_le_one).2 ((aux_sym_1545 (aux_sym_3742 aux_sym_6671.E.AuxNs4262.aux_decl_242 (padic_norm_iff_lem_2.2 fun i j => (U i j).2)) _).trans ((aux_sym_8874 zero_le_one).1 h.1)),
        IsIdempotentElem.mul_of_commute c1 (IsIdempotentElem.one_sub id) h.2.1,
        by rw [transpose_mul, mul_assoc, transpose_sub, transpose_one, sub_mul, one_mul, sU, ← mul_one_sub, ← mul_assoc, h.2.2.1,
          mul_assoc, c1.eq], le_antisymm (by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec]; exact aux_sym_6829 _ (aux_sym_2526 h x)) fun x m => ⟨x, by
          rw [mulVecLin_apply, ← mulVec_mulVec, aux_eq_lem_4312 h (aux_sym_6202 m), sub_mulVec, one_mulVec, ((hE x).1 m).2, sub_zero]⟩,
        fun a p a' q => (hE _).2 ⟨h.2.2.2.2 a (aux_sym_6202 p) a' (aux_sym_6202 q), (h_step_55972 _).2
          (of_norm_lem_44 n1.le ((h_step_55972 a).1 ((hE a).1 p).2) ((h_step_55972 a').1 ((hE a').1 q).2))⟩⟩ rfl aux_sym_1303
    exact no ⟨x, aux_sym_6202 p, z, aux_sym_6202 q, r⟩
  push Not at aux_sym_1303
  have aux_sym_801 : V ⊓ aux_sym_6806 L y = E := le_antisymm (fun x m => (hE x).2 ⟨m.1, aux_sym_5336 x m.2⟩) (le_inf aux_sym_6202 (aux_sym_1303 y ((hE y).2 ⟨le my, aux_sym_5336 y (aux_sym_6513 y)⟩)))
  obtain ⟨v, ⟨aux_sym_6589, ev⟩, -⟩ := norm_le_lem_16 (b := 1) (le my) (add_mem (le my) (V.smul_of_tower_mem ((l : ℤ_[l]) ^ 3) (le ((hN w).1 aux_sym_4542)))) h.2.2.2.2
    le_rfl n1.le (aux_sym_801.symm ▸ aux_sym_1303) (fun x m => ⟨_, sz x m, (norm_le_lem_24 ((aux_sym_1545 ny Q).trans h_step_46465) x).trans_eq (one_mul _).symm,
      aux_sym_5555 x ▸ (aux_sym_801.ge (aux_sym_6829 x m)).2⟩) (by
      rw [one_pow, one_mul, add_sub_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
        Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hj w ▸ alg_hom_norm_le_lem_2 w))
  have aux_sym_3836 := (aux_lem_18617 (π' := 0) aux_sym_6589 fun x m => ⟨eq_of_det_lem_9 u h (h.2.2.2.2 x m), mul_zero _⟩).2.1
  have aux_sym_9722 : finrank ℚ_[l] (LinearMap.ker (toLin' (up (U * P)))) ≤ φ.nilRank := ((aux_sym_6457 (f := v) fun x _ e =>
    norm_le_zero_iff.1 ((norm_le_lem_127 aux_sym_6589 x).trans_eq (by rw [e, norm_zero]))).symm.trans_le (Submodule.finrank_mono (by
      rintro _ ⟨x, m, rfl⟩
      have := (ev.le ⟨_, aux_sym_801.ge ((hE _).2 ⟨aux_sym_2526 h x, (mulVec_mulVec _ _ _).trans (map_mul up U P ▸ m)⟩), rfl⟩).2
      rw [mulVecLin_apply, mulVec_mulVec, aux_sym_3836, ← mulVec_mulVec] at this
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      exact aux_iff_lem_1028.1 this))).trans hc'
  have aux_sym_8404 : U * P * (U * P) = U * P := aux_lem_5275 (by
    simp only [map_mul]; exact IsIdempotentElem.mul_of_commute h_step_24890 id h.2.1)
  have a2 : aux_sym_9054 (ad L ℤ_[l] Y * P) ^ (2 * k + 1 + 1) = aux_sym_9054 (U * P) := by
    rw [← map_pow]
    refine aux_eq_lem_9345 ?_
    rw [map_pow, map_mul, map_mul, aux_sym_7699, Commute.mul_pow aux_sym_1371, IsIdempotentElem.pow_succ_eq _ h.2.1, ← sub_mul,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, pow_mul, pow_two]
    exact (aux_sym_10648 ((aux_sym_8874 zero_le_one).1 h.1) _).trans_lt hk
  have co : ∀ i < φ.nilRank, (aux_sym_9054 (ad L ℤ_[l] Y * P)).charpoly.coeff i = 0 := fun i m => by
    rw [RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (m.trans_le lo),
      map_zero]
  rcases hc with hc | hc
  · obtain ⟨x, p, q⟩ := SetLike.not_le_iff_exists.1 all
    have n0 : n ≠ 0 := by rintro rfl; exact q (Subsingleton.elim 0 x ▸ zero_mem E)
    have lt := finrank_linear_map_lt_of_coeff_lem ln aux_sym_8404 a2 (ρ := n - 1) fun i m => co i (by omega)
    have := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (toLin' (up (U * P)))) (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_fin_fun]; exact (by omega : n ≤ n - 1 + 1).trans lt))
    exact q ((hE x).2 ⟨p, by rw [← aux_eq_lem_4312 h p, mulVec_mulVec, ← map_mul]; exact this.ge (x := x) trivial⟩)
  · exact (finrank_linear_map_lt_of_coeff_lem ln aux_sym_8404 a2 fun i m => m.eq_or_lt.elim (fun e => by
      rw [e, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, hc]) (co i)).not_ge aux_sym_9722

end aux_sym_6671.aux_sym_3065.A
