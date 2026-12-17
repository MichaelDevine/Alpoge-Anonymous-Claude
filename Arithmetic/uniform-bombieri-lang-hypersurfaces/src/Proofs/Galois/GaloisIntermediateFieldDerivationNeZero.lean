import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero5
import Proofs.IntermediateField.IntermediateFieldPolyMatrix3
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [AuxNs699 k Φ]
  [Field E] [Algebra k E] [AuxNs699 k E] [Field L] [Algebra k L] [AuxNs699 k L]

theorem linear_map_alg_hom_ne_zero_lem [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : aux_sym_9762 k L) (w : L), w ≠ 0 → v.aux_sym_61 w = 0 →
    (∀ v', v' ≠ v → aux_sym_81 (IsScalarTower.toAlgHom k E L) v' = aux_sym_81 (IsScalarTower.toAlgHom k E L) v → v'.aux_sym_10637 w 1) →
      T w ≠ 0 ∧ v.aux_sym_61 (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = aux_sym_332 (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ lt_of_alg_hom_lem_17 _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : AuxNs699 k M := by
    obtain ⟨t, h1, -⟩ := AuxNs699.out (k := k) (Φ := E)
    have := (aux_le_lem_2555 (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, aux_lem_3628 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact aux_le_lem_2555.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w aux_sym_6643 h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.aux_lem_9818 ((aux_lem_1161 v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.aux_iff_lem_29 aux_sym_6643] at hc
    omega
  obtain ⟨W, rfl⟩ := aux_surjective_lem_26 (ψ 1) v
  have h1 := aux_sym_9762.aux_sym_10637.aux_sym_39 (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if aux_sym_81 (ψ σ) W = aux_sym_81 (ψ 1) W then c else 0))) fun σ _ => (iff_of_alg_hom_lem_34 _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← aux_eq_lem_2257, ← aux_eq_lem_2257, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, iff_of_alg_hom_lem_34, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => aux_sym_81 (ψ σ) W = aux_sym_81 (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ aux_sym_9762.aux_sym_61 _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (aux_sym_81 (ψ 1) W).aux_sym_10637 (algebraMap E L t) 1 := fun e => 
    h3 ((aux_sym_81 (ψ 1) W).alg_hom_iff_lem_12.1 (by simpa only [sub_sub_cancel] using e.aux_sym_60 h1))
  have h5 := (aux_lem_1161 _ le_rfl).1 (IntermediateFieldDerivationNs41.of_alg_hom_lem_112 h1)
  rw [aux_sym_9762.aux_sym_6017, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : aux_sym_9762 k Φ} {a b x : Φ}
theorem aux_sym_27 (hb : b ≠ 0) (h : O.aux_sym_10637 a (O.aux_sym_61 b)) : ∃ c : k, O.aux_sym_10637 (a - c • b) (O.aux_sym_61 b + 1) := by
  obtain ⟨α, hα⟩ := O.aux_lem_9818 (u := a * b⁻¹) (by simpa using h.mul (O.aux_lem_9524 b⁻¹))
  have h2 := hα.mul (O.aux_lem_9524 b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem aux_sym_8954.le (h : aux_sym_8954 O a) : O.aux_sym_61 a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_8954.mul (h : aux_sym_8954 O a) (h' : aux_sym_8954 O b) : aux_sym_8954 O (a * b) := fun v aux_sym_6589 => (h v aux_sym_6589).mul (h' v aux_sym_6589)
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_8954.pow (h : aux_sym_8954 O a) (n : ℕ) : aux_sym_8954 O (a ^ n) := fun v aux_sym_6589 => by simpa using (h v aux_sym_6589).pow n
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_567.aux_sym_60 (h : aux_sym_567 O x) (c : k) : aux_sym_567 O (x - algebraMap k Φ c) ∧ O.aux_sym_61 (x - algebraMap k Φ c) = O.aux_sym_61 x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.aux_sym_3151 one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem aux_sym_567.clear (h : aux_sym_567 O x) (u : Φ) : ∃ p, p ≠ 0 ∧ aux_sym_8954 O p ∧ aux_sym_8954 O (p * u) ∧ O.aux_sym_61 x ∣ O.aux_sym_61 p := by
  classical
  choose! c hc using fun v (aux_sym_6589 : v ≠ O) => v.aux_lem_9818 (h.reg v aux_sym_6589)
  have aux_sym_5270 := fun v => pow_ne_zero (-v.aux_sym_61 u).toNat (h.aux_sym_60 (c v)).2.2
  have aux_sym_5336 : ∀ (s : Finset (aux_sym_9762 k Φ)), aux_sym_8954 O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.aux_sym_61 u).toNat) := fun s v aux_sym_6589 => by
    simpa using aux_sym_9762.aux_sym_10637.aux_decl_100 (s := s) (n := fun _ => 0) fun w _ => (h.aux_sym_60 (c w)).1.reg.pow _ v aux_sym_6589
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => aux_sym_5270 v, aux_sym_5336 (aux_ne_zero_lem_172 u).toFinset, fun v aux_sym_6589 => ?_, ?_⟩
  · by_cases e : v.aux_sym_61 u = 0
    · exact (aux_sym_5336 _ v aux_sym_6589).mul ((aux_lem_1161 v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((aux_ne_zero_lem_172 u).mem_toFinset.2 e)]
    exact ((((hc v aux_sym_6589).pow _).mul (aux_sym_5336 _ v aux_sym_6589)).mul (v.aux_lem_9524 u)).mono (by omega)
  · rw [O.prod_of_finset_lem_6 _ _ fun v _ => aux_sym_5270 v]
    exact Finset.dvd_sum fun v _ => by rw [O.aux_lem_108, (h.aux_sym_60 _).2.1]; exact dvd_mul_left _ _
theorem aux_sym_567.aux_sym_4111 (h : aux_sym_567 O x) {v : aux_sym_9762 k Φ} (aux_sym_6589 : v ≠ O) {u : Φ} (hu : v.aux_sym_10637 u 0) :
    ∃ s, s ≠ 0 ∧ v.aux_sym_61 s = 0 ∧ aux_sym_8954 O s ∧ aux_sym_8954 O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.aux_lem_11850 (O.aux_lem_29045 h.neg.ne) (h.reg v aux_sym_6589) hu
  have h4 : aux_sym_8954 O s := fun w hw => w.aux_lem_10932 (h.reg w hw) h2
  have h5 : ¬ v.aux_sym_10637 s 1 := fun e => by simpa [aux_sym_9762.aux_sym_6017] using e.aux_sym_60 h3
  have aux_sym_10106 := (aux_lem_1161 v le_rfl).1 (h4 v aux_sym_6589)
  rw [aux_sym_9762.aux_sym_6017, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.aux_lem_10932 (h.reg w hw) h1⟩
theorem aux_sym_567.aux_sym_7138 (h : aux_sym_567 O x) {v : aux_sym_9762 k Φ} (aux_sym_6589 : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (aux_sym_9762 k Φ)) :
    ∃ b, b ≠ 0 ∧ aux_sym_8954 O b ∧ v.aux_sym_61 b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.aux_sym_10637 (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.aux_sym_4111 aux_sym_6589 ((v.aux_lem_9524 v.aux_sym_4795).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.aux_ne_zero_lem_451 a1), a3.pow n,
      by simp [v.aux_lem_136 v.aux_ne_zero_lem_451 a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, aux_sym_5404⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.aux_sym_10637 t 0 ∧ ¬ w.aux_sym_10637 t 0 := by_contra fun n =>
      e.2 (aux_sym_9762.aux_eq_lem_154 fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, aux_sym_6438⟩ := h.aux_sym_4111 aux_sym_6589 t1
    have aux_sym_6135 : w.aux_sym_10637 r 1 := aux_sym_9762.aux_sym_10637.aux_lem_43 (m := -1) (aux_sym_6438 w e.1) t2
    refine ⟨_, mul_ne_zero aux_sym_3389 (pow_ne_zero (-w.aux_sym_61 (u * b)).toNat a1), aux_sym_8407.mul (a3.pow _),
      by rw [v.aux_lem_136 aux_sym_3389 (pow_ne_zero _ a1), v.aux_lem_108, a2, aux_sym_6691, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.aux_lem_9524 _).mul (aux_sym_6135.pow _)).mono (by omega)
    · exact (aux_sym_5404 z hz p q).mul (a3.pow _ z p)

theorem aux_sym_567.derivation_aux (h : aux_sym_567 O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.derivation_aux D = 1 - O.aux_sym_61 x ∧
    ∀ (v : aux_sym_9762 k Φ) (c : k), v.aux_sym_10637 (x - algebraMap k Φ c) 1 → v.derivation_aux D = 1 - v.aux_sym_61 (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := IntermediateFieldDerivationNs41.aux_lem_33268 (O.aux_lem_29045 h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.aux_lem_29044 d0 h.neg.ne).2
    rw [d1, O.aux_lem_603] at this
    omega
  · rw [v.aux_iff_lem_29 (h.aux_sym_60 c).2.2] at e
    have := (v.aux_lem_29044 d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.aux_lem_603] at this
    omega

theorem aux_sym_10411 (h : aux_sym_567 O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → aux_sym_8954 O a → O.aux_sym_61 a ≠ -l) : aux_sym_4076 k Φ ≤ 1 - l := by
  classical
  have aux_sym_4382 := O.aux_lem_29045 h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := aux_lem_3407 aux_sym_4382
  haveI : AuxNs699 k k⟮x⟯ := aux_lem_11441 (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 aux_sym_4382) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.aux_sym_61 x = -m := ⟨(-O.aux_sym_61 x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.aux_lem_15331
    unfold aux_sym_377 at this
    omega
  obtain ⟨T, hT⟩ := linear_map_alg_hom_ne_zero_lem (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ aux_sym_8954 O ω ∧ ((O.aux_sym_61 ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ aux_sym_8954 O a ∧ ((O.aux_sym_61 a : ℤ) : ZMod m) = j → O.aux_sym_61 a ≤ O.aux_sym_61 ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.aux_sym_4795 ^ n)
    have u0 := zpow_ne_zero n O.aux_ne_zero_lem_451
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ aux_sym_8954 O a ∧ ((O.aux_sym_61 a : ℤ) : ZMod m) = n) ∧ O.aux_sym_61 a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.aux_lem_136 p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω aux_sym_3055 aux_sym_2416 using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.aux_sym_61 (ω j) → ∃ r : ℕ, O.aux_sym_61 (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (aux_sym_3055 j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.aux_lem_136 (pow_ne_zero _ x0) (aux_sym_3055 j).1, O.aux_lem_108, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.aux_sym_61 w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.aux_sym_61 (algebraMap F Φ (T w)) = O.aux_sym_61 w := by
    intro w aux_sym_6643 e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 aux_sym_6643)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.aux_lem_136 z0 aux_sym_6643, O.aux_eq_lem_11419, hm, hr]; ring) fun v aux_sym_6589 e => by
        have a := (iff_of_alg_hom_lem_22 (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v aux_sym_6589 :  v.aux_sym_10637 (algebraMap F Φ g) 0)
        rw [e, ← iff_of_alg_hom_lem_22, aux_lem_1161 _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.aux_sym_61 x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.aux_lem_136 z0 ((map_ne_zero _).2 a3), O.aux_eq_lem_11419, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.aux_sym_61 (algebraMap F Φ (T (u * ω i))) = O.aux_sym_61 u + O.aux_sym_61 (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.aux_sym_61 u : ℤ))) (mul_ne_zero u0 (aux_sym_3055 _).1) (by simp [O.aux_lem_136 u0 (aux_sym_3055 _).1, (aux_sym_3055 _).2.2])
    rwa [O.aux_lem_136 u0 (aux_sym_3055 _).1, show -((O.aux_sym_61 u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, aux_sym_8753⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have aux_sym_10939 := (key u u0 u1).2
  rw [aux_sym_8753, map_one, O.aux_lem_603] at aux_sym_10939
  have u4 : O.aux_sym_61 (ω i) ≤ -l - m := by
    have a : O.aux_sym_61 (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (aux_sym_3055 i).1) ((h.reg.pow r).mul (aux_sym_3055 i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((aux_sym_3055 i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, aux_sym_8954 O b → O.aux_sym_10637 b (1 - N) → aux_sym_8954 O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.aux_sym_6017.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.aux_sym_9741 _
    | succ N ih =>
      intro b r e
      by_cases e' : O.aux_sym_10637 b (1 - N)
      · exact ih b r e'
      rw [aux_sym_9762.aux_sym_6017, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (aux_sym_2416 _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.aux_sym_61 b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := aux_sym_27 (mul_ne_zero (pow_ne_zero n x0) (aux_sym_3055 j).1) (hn ▸ O.aux_lem_9524 b)
      have a := ih _ (fun v aux_sym_6589 => (r v aux_sym_6589).aux_sym_60 (((h.reg.pow n).mul (aux_sym_3055 j).2.1 v aux_sym_6589).smul c))
        (hc.mono (by rw [O.aux_iff_lem_29 e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v aux_sym_6589 => (a v aux_sym_6589).add (((v.aux_sym_1816 c).mul (h.reg.pow n v aux_sym_6589)).mul (n := 0) ?_)
      by_cases aux_sym_9285 : j = i
      · rw [aux_sym_9285, aux_sym_8753, map_one]; exact v.aux_sym_6020
      · rw [u1 j aux_sym_9285, map_zero]; exact v.aux_sym_9741 _
  obtain ⟨D, d0, d1, d2⟩ := h.derivation_aux
  have loc : ∀ v, v ≠ O → v.derivation_aux D ≤ v.aux_sym_61 u := fun v aux_sym_6589 => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.aux_lem_9818 (h.reg v aux_sym_6589)
    have p0 := (h.aux_sym_60 c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h.aux_sym_7138 aux_sym_6589 (-v.aux_sym_61 (x - algebraMap k Φ c) - v.aux_sym_61 u).toNat u (aux_ne_zero_lem_172 u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 aux_sym_3389))
      (by rw [Algebra.smul_def, e, v.aux_lem_136 p0 (mul_ne_zero u0 aux_sym_3389), v.aux_lem_136 u0 aux_sym_3389, aux_sym_6691]; omega) fun w hw q => by
        have a := (iff_of_alg_hom_lem_34 (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.aux_sym_10637 (algebraMap F Φ _) 1)
        rw [← q, ← iff_of_alg_hom_lem_34] at a
        have a' : w.aux_sym_10637 (x - algebraMap k Φ c) 1 := e ▸ a
        have h_step_5050 : w ≠ O := fun z => by
          rw [z, O.aux_iff_lem_29 p0, (h.aux_sym_60 c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.aux_sym_61 u = 0
        · exact ((aux_lem_1161 w le_rfl).2 z.ge).mul (aux_sym_8407 w h_step_5050)
        · exact aux_sym_5404 w ((aux_ne_zero_lem_172 u).mem_toFinset.2 z) h_step_5050 hw
    have a3 := hc.mul (sp (1 - O.aux_sym_61 b).toNat b aux_sym_8407 ((O.aux_lem_9524 b).mono (by omega)) v aux_sym_6589)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.aux_iff_lem_29 ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : aux_sym_9762 k Φ => v.aux_sym_61 u := aux_ne_zero_lem_172 u
  have f2 : Function.HasFiniteSupport fun v : aux_sym_9762 k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v aux_sym_6589 => by_contra fun n => aux_sym_6589 (if_neg n)
  rw [aux_sym_3310 d0]
  refine (finsum_le_finsum' (ne_zero_of_derivation_lem_8 D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.aux_sym_61 u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [sum_eq_zero_lem_40, zero_add, finsum_eq_single _ O fun v aux_sym_6589 => if_neg aux_sym_6589, if_pos rfl])

theorem aux_eq_lem_16386 (h : aux_sym_567 O x) (h1 : O.aux_sym_61 x = -1) : aux_sym_4076 k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.derivation_aux
  rw [aux_sym_3310 d0, finsum_eq_single _ O fun v aux_sym_6589 => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.aux_lem_9818 (h.reg v aux_sym_6589)
  obtain ⟨T, t1, t2⟩ := finset_sum_lem_13 (k := k) (x - algebraMap k Φ c)
  rw [(h.aux_sym_60 c).1.reg.aux_lem_15331, (h.aux_sym_60 c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.aux_iff_lem_29 (h.aux_sym_60 c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end aux_sym_10004.C
