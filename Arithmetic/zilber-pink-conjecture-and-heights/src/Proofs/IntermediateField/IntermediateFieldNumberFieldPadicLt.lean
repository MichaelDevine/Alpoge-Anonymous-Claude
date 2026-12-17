import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq14
import Proofs.Matrix.MatrixDetTrace56
import Proofs.Padic.PadicMatrixDet11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
open aux_sym_6929 (AuxNs5577 AuxNs30 aux_sym_10453)
section
variable {n n' : ℕ} {a b : Type}
theorem complex_lt_lem_24 {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ aux_sym_10136 ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem aux_sym_10894 {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem of_coprime_complex_lem {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem complex_of_matrix_lem_62 [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : AuxNs5577 M A) (q : aux_sym_10136 ((N : ℂ) • x)) :
    aux_sym_10136 (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem aux_lem_22009 (A : aux_sym_5046 n ℤ) : AuxNs5577 1 (aux_sym_9701 (aux_sym_3395 A)) := fun i j => by simpa [aux_sym_9701, aux_sym_3395] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem of_complex_lem_159 (aux_sym_3843 : aux_sym_6929.auxDef_3310) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : aux_sym_10136 ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : aux_sym_6929.AuxNs34 v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (aux_sym_3843 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem aux_decl_110 {δ : aux_sym_5046 n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {aux_sym_9701 δ}, π * π = π → AuxNs5577 N π := by
  classical
  have aux_sym_1403 := minpoly.monic (Matrix.isIntegral (aux_sym_9701 δ))
  have aux_sym_3308 : minpoly ℂ (aux_sym_9701 δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (aux_sym_9701 δ)).roots.toFinset = T
  have aux_sym_638 : ∀ z ∈ T, ∀ {P}, minpoly ℂ (aux_sym_9701 δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (aux_sym_638 z m aux_sym_3308)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (aux_sym_9701 δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (aux_sym_9701 δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := complex_lt_lem_24 (z := fun i : T × _ × _ => aeval (aux_sym_9701 δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (aux_sym_9701 δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (aux_sym_9701 δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (aux_sym_9701 δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ aux_sym_1403).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd aux_sym_3308)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree aux_sym_1403.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := aux_sym_638 z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : aux_sym_5046 n ℂ}
theorem aux_lem_2822 (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ AuxNs5577 N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := complex_lt_lem_24 (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem aux_sym_9727 (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.aux_sym_2268.apply_natCast_le_one (by simp) (by simp)
theorem aux_sym_6827 {v : Val ℂ} {W G π : aux_sym_5046 n ℂ} {π' : aux_sym_5046 n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (aux_sym_6612 : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : aux_sym_8736 v s ψ) (b : aux_sym_8736 v s π) (c : aux_sym_8736 v r (W - G)) (f : aux_sym_8736 v 1 ((d : ℂ) • π')) (p : aux_sym_6929.AuxNs34 v s u)
    (q : aux_sym_6929.AuxNs34 v 1 (ψ *ᵥ G *ᵥ u)) : aux_sym_6929.AuxNs34 v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, aux_sym_6929.AuxNs34 v (s * s) u → aux_sym_6929.AuxNs34 v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.aux_sym_317 (c.aux_sym_317 p aux_sym_6612 (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine aux_sym_6929.AuxNs34.add (one_mul (1 : ℝ) ▸ f.aux_sym_317 (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (aux_sym_9727 v d)).trans (t (b.aux_sym_317 p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {L' : MatrixSumStruct n'}
theorem of_ring_hom_complex_lem_20 (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : aux_sym_1633 p w W) (o : ∀ j, AuxNs34 p (3 * l ^ j))
    (c : ∀ M, AuxNs34 p M → Commute (aux_sym_9701 (aux_sym_3395 (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : aux_sym_5046 n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (aux_sym_5046 n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => aux_sym_274 (aux_sym_3395 (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (norm_le_lem_221 (dvd_mul_left _ _))
theorem matrix_eq_lem_163 {g : aux_sym_5046 n ℚ_[l]} {g' : aux_sym_5046 n' ℚ_[l]} (p : ∃ A, aux_sym_5128 L g A) (q : ∃ A, aux_sym_5128 L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', aux_sym_5128 L g A ∧ aux_sym_5128 L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, aux_sym_3336, q⟩ := And.intro p q
  have p := tendsto_nhds_lem_169 (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := tendsto_nhds_lem_169 (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← aux_sym_8511] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open aux_sym_6929.AuxNs5395 (inj aux_sym_9551 aux_lem_23168)
open aux_sym_2639.R (aux_lem_19479 exists_of_matrix_complex_lem_9)
section
variable {D : AuxStruct54} {U 𝔱 : aux_sym_5898 D.n} {y x : aux_sym_3583 D.n ℝ}
theorem aux_le_lem_7646 (aux_sym_5655 : F.AuxNs5713) (t : D.AuxNs458 U y) (u : U ≤ D.aux_decl_364 y) : aux_sym_9307 D.L (D.aux_decl_364 y) ≤ aux_sym_9307 D.L U := fun a p => by
  have b : D.aux_decl_364 y ≤ aux_sym_9307 D.L U := sInf_le ⟨fun x p x' q => aux_iff_lem_794.2 fun b r => by
    rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (aux_iff_lem_794.1 p _ (aux_iff_lem_794.1 q b r)) (aux_iff_lem_794.1 q _ (aux_iff_lem_794.1 p b r)), aux_lem_33201.2 fun φ => aux_iff_lem_794.2
      ((aux_sym_2639.R.aux_iff_lem_1782.1 t.1).2.2 φ)⟩
  refine aux_iff_lem_794.2 (((aux_sym_5655 D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (aux_iff_lem_794.1 (b (aux_iff_lem_794.1 p x (u q))) x' r) (neg_mem (aux_iff_lem_794.1 (b (aux_iff_lem_794.1 p x' (u r))) x q))
  rwa [← aux_eq_lem_10312, ← aux_sym_211] at this
theorem aux_lem_4254 {α β : aux_sym_5046 D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨aux_sym_10576.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem finrank_iff_lem_2 {A A' : aux_sym_5046 D.n ℤ} {δ : aux_sym_5046 D.n ℚ} {N : ℕ} (h : D.Hom D (aux_sym_3395 A)) (h' : D.Hom D (aux_sym_3395 A')) (e : aux_sym_3395 A * aux_sym_3395 A' = 1)
    (t : D.aux_sym_7570 𝔱 x ∧ D.aux_sym_5619 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : aux_sym_10647 N δ) {h_step_6848 δ'} (p : 𝔱.map (aux_sym_3395 A).mulVecLin = h_step_6848)
    (q : aux_sym_3395 A * δ * aux_sym_3395 A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.aux_sym_7570 h_step_6848 (aux_sym_4062 (aux_sym_3395 A) *ᵥ x) ∧ D.aux_sym_5619 h_step_6848 = h_step_6848 ∧ ∀ a, a ∈ h_step_6848 ↔ δ' *ᵥ a = a) ∧
      aux_sym_10647 N δ' ∧ finrank ℚ 𝔱 = finrank ℚ h_step_6848 := by
  subst p q
  obtain ⟨aux_sym_3759, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, aux_sym_3395 (A * X * A') = aux_sym_3395 A * aux_sym_3395 X * aux_sym_3395 A' := fun X => (aux_sym_6929.AuxNs6770.aux_lem_29046 ℚ _ _).trans (congrArg (· * _) (aux_sym_6929.AuxNs6770.aux_lem_29046 ℚ _ _))
  generalize aux_sym_3395 A = g, aux_sym_3395 A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (aux_sym_5046 _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (aux_sym_10576.aux_sym_1028 h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (aux_lem_7492 g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (aux_iff_lem_1823.2 fun z w => j ?_)), fun u => aux_iff_lem_1823.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨aux_sym_3759, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [aux_sym_10576.aux_sym_1028 h.1, v, mulVec_zero]; exact aux_iff_lem_1823.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), aux_sym_10576.aux_sym_1028 h'.1, aux_iff_lem_1823.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem aux_iff_lem_1438 {n : ℕ} {A : aux_sym_5046 n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem aux_sym_4779 (wf : AuxNs406) {e K} (s : aux_sym_6929.aux_sym_10453 D.L e) (c : aux_sym_7490 D.L e (aux_sym_4369 e 𝔱)) (f : aux_decl_960 D.L e (aux_sym_4369 e 𝔱) K) {g : aux_sym_5046 D.n ℚ} (h : aux_sym_10576 D.L g)
    (o : IsUnit (aux_sym_9701 g)) (k : Commute (aux_sym_9701 g) e) : auxDef_5201 D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 h_step_5294 sp a u₀ => by
  have on := (aux_lem_4604 (W := 𝔱.map g.mulVecLin) (S := (aux_sym_13 𝔱).map (aux_sym_9701 g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, aux_lem_15541 u, eq_of_matrix_lem_336 g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ aux_sym_9701 g *ᵥ b = aux_sym_9701 g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ aux_sym_273 D.L e (aux_sym_4369 e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, aux_sym_3389, q⟩ := aux_iff_lem_1438.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right aux_sym_3389).trans Rat.cast_zero.symm⟩
    refine sp z (aux_iff_lem_1438.2 ⟨aux_sym_9701 g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((aux_lem_29620 (Rat.castHom ℂ) h).aux_sym_1028 _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (aux_sym_9701 g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (det_ne_zero_lem_7 D.mem) s c).2.1 ν n.1 (fun r => h_step_5294 (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, aux_iff_lem_440.1 t1, ((aux_eq_lem_12904 τ _ ν).trans (by rw [eq_of_matrix_lem_406, this]; rfl)).symm⟩
end
theorem aux_sym_249 {S : aux_sym_10109} (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (aux_sym_3681 : auxDef_11946) (val : auxDef_663) (aux_sym_7536 : primeDef_80) (log : auxDef_13449) (wf : AuxNs406) (ta : aux_sym_9778) (aux_sym_9828 : auxDef_11408) (aux_sym_5615 : auxDef_11148)
    (gen : aux_sym_8992) (aux_sym_3843 : aux_sym_6929.auxDef_3310) : auxDef_12926 S := fun aux_sym_4428 ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex aux_sym_8248 ev ⟨aux_sym_838, r₀, γ, c, f, δ₁, mk, aux_sym_3262, -, aux_sym_6682, aux_sym_4640, -⟩ aux_sym_4002 aux_sym_7974 m0 H M aux_sym_2908
  rw [ev] at mk
  rw [pow_one]
  have h_step_23122 := gp.aux_sym_3986.1.1
  obtain ⟨aux_sym_10448, ae, ce, -, aux_sym_8995, ge⟩ := (aux_sym_5615 D U y h_step_23122).2.2 e aux_sym_8248.fac.1
  obtain ⟨_, aux_sym_10007⟩ := gen D
  obtain ⟨g1, -, g2, aux_sym_8244⟩ := aux_sym_10007 y U t B gp (ty D U y gp.aux_sym_3986.1).1
  have aux_sym_1771 : D.aux_sym_5619 𝔱 = 𝔱 := Submodule.ext fun b => aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm
  obtain ⟨N, aux_sym_7388, aux_sym_9054⟩ := aux_sym_3262.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N aux_sym_3262.tor.1 aux_sym_1771 aux_sym_3262.reg.1 aux_sym_9054 aux_sym_3262.tor.2.2
  obtain ⟨⟨aux_sym_9152⟩, aux_sym_1814, -⟩ := aux_sym_9828 D U y e 𝔱 _ _ _ _ h_step_23122 aux_sym_8248.fac.1 T (aux_sym_6682.trans (sup_le_sup_left inf_le_left _))
  clear aux_sym_10007 tt T
  have aux_sym_6886 := aux_lem_23168 aux_sym_8248 h_step_23122.1.2.1 (aux_lem_19479 aux_sym_5655 h_step_23122) (aux_lem_19479 aux_sym_5655 ex.1)
  have hw : ∀ γ ∈ D.aux_sym_5807 3, D.Hom D (aux_sym_3395 γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have aux_sym_4323 : ∀ M, AuxNs34 p M → Commute (aux_sym_9701 (aux_sym_3395 (w M).1)) e := fun M u => ge _ (aux_sym_3262.aux_sym_6375 M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.aux_sym_1508 _).comap (aux_sym_3395 (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, aux_sym_8753, rfl⟩
      exact Submodule.subset_span ⟨_, (aux_sym_4640 M u).2 a u1, _, (aux_sym_4640 M u).2 b aux_sym_8753, aux_sym_10576.aux_sym_1028 (hw _ (aux_sym_3262.aux_sym_6375 M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : aux_sym_360 l), l ≠ p → ∃ W : aux_sym_5046 D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, AuxNs34 p M → aux_sym_8736 u.toVal (u.ν M) (W - aux_sym_9701 (aux_sym_3395 (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {aux_sym_9701 δ}, π * π = π →
        ∃ π' : aux_sym_5046 D'.n ℂ, aux_sym_8736 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := aux_sym_7536 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ aux_sym_838 mk aux_sym_3262 l lp
    have aux_sym_6360 := log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := matrix_eq_lem_163 aux_sym_6360.1 (log _ _ l _ ⟨_, D'.mem⟩ (aux_sym_5702 R' l σ)).1 m0
    obtain ⟨id, aux_sym_5923⟩ := aux_sym_7974.2 l u A' lp a2
    replace aux_sym_5923 := aux_sym_5923 U' ex
    have cm := of_ring_hom_complex_lem_20 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 aux_sym_838.ne).mul_left ((cp l lp).pow_left j)⟩) aux_sym_4323
    have hm := aux_lem_29620 u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, aux_sym_9307 D.L (D.aux_decl_364 y) ≤ aux_sym_9307 D.L V → u.κ ∘ A ∈ aux_sym_9307 D.L (aux_sym_13 V) := fun h => iff_of_complex_lem_50.2 (Submodule.span_mono (Set.image_mono h)
      (iff_of_complex_lem_50.1 (aux_iff_lem_794.2 (aux_eq_lem_10227 u.κ A ▸ aux_mem_lem_1918 (aux_decl_445 (aux_decl_43 R mk) (aux_sym_4428 D _ y γ _ mk (aux_lem_32166 h_step_23122.1.1)) u.κ) (aux_mem_lem_1247 u.κ (aux_sym_6360.2 A a1).1)))))
    have aux_sym_8407 : ∀ a ∈ aux_sym_13 U, ad D'.L ℂ (u.κ ∘ A') *ᵥ aux_sym_9701 β *ᵥ a = aux_sym_9701 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (aux_lem_4604 (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (aux_sym_9701 β).mulVecLin).eqLocus ((aux_sym_9701 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (aux_sym_7848 β) (aux_sym_9275 a) fun j => (congrArg (_ *ᵥ ·) (aux_sym_6929.AuxNs1318.aux_eq_lem_91 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [aux_sym_6929.AuxNs1318.aux_eq_lem_91, aux_eq_lem_10227, eq_of_ring_hom_complex_lem_74, show (aux_sym_7848 β).map u.κ = aux_sym_9701 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have aux_sym_6691 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := aux_sym_8995.ge ⟨z, rfl⟩
      have aux_sym_6544 := ce _ (n0 (aux_lem_6213 aux_sym_5655 h_step_23122 gp.aux_sym_3986.1.2.1))
      rw [← aux_sym_9551 aux_sym_8248.psi.1 q, aux_sym_8248.psi.2 a h, mulVec_mulVec, ((aux_sym_5615 D' U' y' ex.1).2.2 e' aux_sym_8248.fac.2).2.2.1 _ aux_sym_5923.1, ← mulVec_mulVec, aux_sym_8407 a h,
        ← aux_sym_8248.psi.2 _ (aux_iff_lem_794.1 (n0 (aux_le_lem_7646 aux_sym_5655 h_step_23122 gp.aux_sym_3986.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact aux_sym_9551 aux_sym_8248.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← aux_sym_6544, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (aux_sym_3681 _ _ D.L D'.L _ aux_sym_9152 e e' (ψ * W.map u.κ) (aux_sym_9701 δ) _ (det_ne_zero_lem_7 D.mem)
      ⟨aux_sym_10448, aux_sym_6886.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (aux_iff_lem_794.2 (aux_mem_lem_556 (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, aux_sym_6682 u, b, le_sup_left (a := aux_sym_251 D U) v, rfl⟩)) s hs)), (aux_lem_4604 (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (eq_of_matrix_lem_336 δ a).trans (congrArg _ ((aux_sym_3262.tor.2.2 a).1 h))) hs, aux_sym_5923.2.2 _ (aux_sym_8248.fac.2.2.2.prop.2.1 (aux_sym_6886.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (aux_lem_29620 (Rat.castHom ℂ) aux_sym_3262.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← eq_of_ring_hom_prime_lem_2 u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, aux_sym_8248.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), aux_sym_6886.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, aux_sym_6886.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine aux_sym_6691 _ ((mulVec_mulVec _ _ _).trans (aux_lem_7480 (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← eq_of_ring_hom_complex_lem_74 u.κ, ← aux_sym_6929.AuxNs1318.aux_eq_lem_91]
    exact (complex_iff_of_ring_hom_lem_5 _).2 (aux_eq_zero_lem_1374 a1 (fx a h))
  obtain ⟨N₁, n1, aux_sym_7014⟩ := aux_decl_110 aux_sym_3262.sep.1
  obtain ⟨N₂, aux_sym_6544, _, aux_sym_619⟩ := exists_of_matrix_complex_lem_9 aux_sym_5655 h_step_23122 ex.1 aux_sym_8248 1
  rw [one_pow, mul_one] at aux_sym_619
  obtain ⟨X, N₃, hX, aux_sym_1186, aux_sym_2634⟩ := aux_lem_2822 (inj aux_sym_6886) (fun i j => aux_sym_10894 aux_sym_6544 (aux_sym_619 i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, aux_sym_8077⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have aux_sym_3979 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have h_step_49172 : AuxNs34 p (M * M₁) := ⟨mul_pos aux_sym_2908.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), aux_sym_2908.2.1.mul_right _, aux_sym_2908.2.2.mul_left aux_sym_3979⟩
  obtain ⟨hg, cg, st, aux_sym_4640, lc⟩ := And.intro (aux_sym_3262.aux_sym_6375 _ h_step_49172).1 (And.intro (aux_sym_4323 _ h_step_49172) (And.intro (aux_sym_3262.step _ h_step_49172) (And.intro (aux_sym_4640 _ h_step_49172).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ h_step_49172))))))
  clear loc aux_sym_4323
  generalize w (M * M₁) = g at *
  have e1 : aux_sym_3395 g.1 * aux_sym_3395 g⁻¹.1 = 1 := (aux_eq_lem_10532 g).1
  have mm : ∀ A B : aux_sym_5046 D.n ℚ, aux_sym_9701 (A * B) = aux_sym_9701 A * aux_sym_9701 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have aux_sym_7858 : aux_sym_9701 (aux_sym_3395 g.1) * aux_sym_9701 (aux_sym_3395 g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have aux_sym_10248 := IsUnit.of_mul_eq_one _ aux_sym_7858
  obtain ⟨mp, t1, t2, aux_sym_9222⟩ := finrank_iff_lem_2 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨aux_sym_3262.tor.1, aux_sym_1771, aux_sym_3262.tor.2.2⟩ aux_sym_9054 rfl rfl
  have aux_sym_8367 : 𝔱.map (aux_sym_3395 g.1).mulVecLin ≤ aux_sym_251 D U ⊔ aux_sym_6077 D U t := Submodule.map_le_iff_le_comap.2 fun a h => aux_sym_4640 a (aux_sym_6682 h)
  rw [← aux_sym_122.aux_eq_lem_9447] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨aux_lem_4254 (aux_lem_4254 (hw _ hg) aux_sym_3262.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ aux_sym_9222 ▸ aux_sym_3262.sep⟩,
    aux_sym_8244 _ ⟨t1.1.1, g1.1.2.1, aux_sym_2070.2 aux_sym_8367 t1.1.2.2⟩, aux_sym_8367⟩, ⟨d, by omega, aux_sym_7974.1, j, fun π hπ e2 a aux_sym_3384 i => ?_⟩,
    aux_sym_4779 wf aux_sym_10448 aux_sym_1814 aux_sym_4002 (hw _ hg).1 aux_sym_10248 cg, aux_lem_13978 st.2 (by omega) (dvd_mul_right _ _), aux_lem_13978 st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := mem_of_subalgebra_lem_12 (W := aux_sym_9701 (aux_sym_3395 g.1)) (𝒜 := Algebra.adjoin ℂ {aux_sym_9701 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 aux_sym_7858, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := aux_sym_10248.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have aux_sym_9717 := complex_of_matrix_lem_62 (aux_lem_22009 g⁻¹.1) (complex_of_matrix_lem_62 (N := 1) aux_sym_2634 (by rwa [Nat.cast_one, one_smul]))
  have aux_sym_2279 := hn ▸ complex_of_matrix_lem_62 aux_sym_619 (complex_of_matrix_lem_62 (aux_lem_22009 g.1) (complex_of_matrix_lem_62 (aux_sym_7014 π₀ h0 e0) aux_sym_9717)) i
  have aux_sym_5270 : aux_sym_9701 (aux_sym_3395 g.1) *ᵥ aux_sym_9701 (aux_sym_3395 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, aux_sym_7858, one_mulVec, mulVec_mulVec, hX]
  generalize aux_sym_9701 (aux_sym_3395 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, aux_sym_9701 (aux_sym_3395 g.1) = G at aux_sym_9717 aux_sym_2279 aux_sym_5270 sc aux_sym_10248 cg lc
  have aux_sym_5336 : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (aux_sym_3843 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u aux_sym_838.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, aux_sym_8248.psi.1])
    have r : e * π * e = e * π := aux_sym_10248.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact aux_sym_9551 aux_sym_8248.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, aux_sym_5270, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', aux_sym_5621⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (aux_sym_10894 n0 aux_sym_2279)) fun l _ u lp => by
    obtain ⟨W, -, -, aux_sym_10648, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, aux_sym_8077, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (aux_sym_9727 u.toVal _) (u.ν.nonneg _)
    refine aux_sym_6827 q ((one_le_inv₀ s0).2 (aux_sym_9727 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => of_complex_lem_159 aux_sym_3843 _ (aux_sym_619 i) ⟨_, hn⟩ n0)
      (fun i => of_complex_lem_159 aux_sym_3843 _ (aux_sym_7014 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) aux_sym_10648 a1 (of_complex_lem_159 aux_sym_3843 _ aux_sym_9717 ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (aux_sym_3843 3).2.1 _ _ (by rw [aux_sym_5270, mulVec_mulVec, aux_sym_8248.psi.1]; exact aux_sym_3384 i)) i
    field_simp
    exact s1
  rw [aux_sym_5336]
  simp only [Pi.smul_apply, smul_eq_mul] at aux_sym_2279 aux_sym_5621 ⊢
  refine of_coprime_complex_lem (aux_sym_3979.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul aux_sym_2279 using 1
    have := congrArg (Nat.cast : ℕ → ℂ) aux_sym_8077
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul aux_sym_5621 using 1
    push_cast
    ring
end aux_sym_6671.aux_sym_3065.aux_sym_6115
