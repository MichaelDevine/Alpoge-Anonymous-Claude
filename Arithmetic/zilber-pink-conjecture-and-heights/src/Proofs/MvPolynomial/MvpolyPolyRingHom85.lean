import Proofs.MvPolynomial.MvpolyPolyRingHom88
import Proofs.Complex.RingHomComplexFinsetLe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.H.aux_sym_3900
open aux_sym_9078.aux_sym_3096 aux_sym_6671.N aux_sym_4729.AuxNs2420
open aux_sym_3620 (E aux_le_lem_6896 aux_eq_lem_9873 aux_le_lem_9176 aux_sym_6058)
attribute [local irreducible] aux_sym_3620.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def aux_sym_10239 (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ aux_sym_10453 x ψ Y) ∧ (∀ b ∈ B, aux_sym_10453 x b Y) ∧
    ∀ a, ∃ t, aux_sym_6157 x Ψ B N a t ∧ ∀ i, aux_sym_10453 t (A * x i) Y
section
open Polynomial
theorem ring_hom_finset_le_lem {x : Fin n → K} {φ : K} (h : aux_sym_10453 x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, aux_sym_10453 x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, aux_sym_1403, e⟩ := h
  have p0 := (aux_sym_1403.1.map (aux_sym_1037 x)).ne_zero
  obtain ⟨s, s1, s2⟩ := aux_sym_676 aux_sym_1403 x
  refine ⟨s, s1, fun r hr => ⟨P, aux_sym_1403, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (aux_sym_1037 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (aux_sym_1037 x) = j.comp (aux_sym_1037 x) from RingHom.ext
      (aux_sym_8037 (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem subring_finset_ne_zero_of_mvpoly_lem {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (aux_sym_849 : F ≠ 0) (hX : aux_sym_6058 X)
    (aux_sym_10766 : n + 1 ≤ X) (hF : aux_sym_787.AuxNs30 F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, aux_sym_10453 (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, aux_sym_10453 x (x' i) (E 5 X)) ∧ aux_sym_10453 x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ aux_sym_10453 x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * aux_sym_1037 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, h_step_5294, hc, hd, dX, hl, hQ, ev⟩ := aux_sym_787.aux_sym_4519 aux_sym_2249.aux_decl_233 AuxNs366.aux_sym_4519 aux_sym_849 hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, aux_sym_787.AuxNs30 (Q.coeff k) (E 1 X) := fun k => aux_sym_787.aux_sym_2248 (hQ k) (aux_decl_150 hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := aux_le_lem_6896 1 X
  have aux_sym_1247 := aux_le_lem_6896 1 (E 1 X)
  have aux_sym_2187 := aux_le_lem_6896 1 (E 1 (E 1 X))
  have aux_sym_10256 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [aux_eq_lem_9873]; rfl
  have aux_sym_3490 : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((aux_le_lem_6896 1 _).trans (aux_le_lem_6896 1 _)).trans aux_sym_10256
  have aux_sym_8599 : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (aux_decl_150 hX)).trans aux_sym_1247
  have h_step_55470 : ν.natAbs ≤ E 1 (E 1 X) := le_trans (aux_sym_787.le_of_mvpoly_lem_169 (hl ▸ hQ _)) (aux_decl_150 h1)
  have c1 := aux_sym_8599 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, aux_sym_10453 x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact aux_lem_19612 h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact aux_lem_9651 h2 i
  have lc : aux_sym_1037 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (aux_sym_1037 fun i => x i - c i * (x 0 / c 0))).roots,
      aux_sym_10453 x' (c 0 ^ aux_sym_787.aux_sym_638 (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => aux_sym_1110 _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have aux_sym_6010 := (card_roots' (Q.map (aux_sym_1037 fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 h_step_5294), lc] at ev
  generalize (Q.map (aux_sym_1037 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev aux_sym_6010
  obtain ⟨M, aux_sym_8077⟩ : ∃ M, M = c 0 ^ aux_sym_787.aux_sym_638 (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := aux_sym_8077 ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero h_step_5294 h_step_5294))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [aux_sym_8077, Int.natAbs_mul]; exact aux_decl_150 h2
  have aux_sym_1090 : M ≤ E 1 (E 1 (E 1 X)) := by rw [aux_sym_8077, Int.natAbs_mul]; exact aux_decl_150 h2
  have hM : (M : K) = c 0 ^ aux_sym_787.aux_sym_638 (E 1 (E 1 X)) * (ν * ν) := by
    rw [aux_sym_8077, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), aux_sym_10453 T a (E 1 (E 1 (E 1 X))) → aux_sym_10453 T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → aux_sym_10453 T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.aux_sym_378 h3 b u v c d).mono aux_sym_10256
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have aux_sym_3759 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 h_step_5294)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, aux_sym_3759, ⟨MX.trans aux_sym_3490, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le aux_sym_6010))).trans
        (le_trans (aux_decl_150 (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (aux_lem_9651 h3 none) (aux_lem_19612 h3) (c1.trans aux_sym_2187) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (aux_lem_9651 h3 (some i)) (aux_lem_9651 h3 none) aux_sym_1090
            ((Int.natAbs_neg _).trans_le ((aux_sym_8599 _).trans aux_sym_2187)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (aux_lem_9651 h3 _) (aux_lem_9651 h3 _) (c1.trans aux_sym_2187) ((aux_sym_8599 _).trans aux_sym_2187) (by rw [hx']; simp; rfl),
    ln M 0 (aux_lem_9651 h3 0) (aux_lem_19612 h3) aux_sym_1090 (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact aux_lem_19612 (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (aux_lem_1971 hx).aux_sym_82 aux_sym_849 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact aux_decl_150 h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (aux_mem_lem_1643 d aux_sym_3759 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (aux_mem_lem_1643 d aux_sym_3759 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, aeval_eq_of_mvpoly_lem_140, ← ev]
    push_cast
    ring

end

theorem of_finset_card_lem_12 {x : Fin n → K} {Φ : Finset K} (hX : aux_sym_6058 X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → aux_sym_787.AuxNs30 F (E 1 (E 1 X)) → aux_sym_10239 x {aux_sym_1037 x F} Y) (h_step_50578 : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ aux_sym_10453 x φ X) : aux_sym_10239 x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => ring_hom_finset_le_lem (hΦ φ h).2
  obtain ⟨F, aux_sym_849, aux_sym_5369, hF'⟩ := aux_sym_148 (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (aux_decl_150 hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').aux_sym_60 hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).aux_decl_318
  obtain ⟨Ψ, B, N, A₁, sub, aux_sym_3759, ⟨aux_sym_2105, aux_sym_7014, aux_sym_619, aux_sym_2634⟩, hΨ, hB, H⟩ := H F aux_sym_849 aux_sym_5369
  have h_step_27990 : X ≤ Y := (((aux_le_lem_6896 1 X).trans (aux_le_lem_6896 1 _)).trans (aux_le_lem_6896 1 _)).trans l
  have aux_sym_2906 := h_step_50578.trans h_step_27990
  have mF := sub (Finset.mem_singleton_self _)
  have h_step_48525 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ aux_sym_10453 x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono h_step_27990)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (aux_sym_1037 x F / ·) _, aux_sym_10453 x b (E 1 Y) := fun b h => aux_sym_10453.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => aux_sym_10453 x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (h_step_48525 ψ h).imp_right aux_sym_10453.aux_decl_318
  have h2 := fun b h => (h2' b h).aux_decl_318
  refine ⟨_, _, N, A₁, Finset.subset_union_right, aux_sym_3759, ⟨aux_sym_2105, aux_sym_7014.trans (aux_le_lem_6896 1 Y), aux_sym_619.trans (aux_le_lem_6896 1 Y),
    (Finset.card_union_le _ _).trans (aux_decl_150 (hX.mono h_step_27990))⟩, h_step_48525, h2', fun a => (H a).imp fun t aux_sym_8248 => ⟨?_, fun i => (aux_sym_8248.2 i).up 1⟩⟩
  replace aux_sym_8248 := aux_sym_8248.1
  have sp : AuxNs4126 x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (aux_sym_1037 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, aux_sym_9404, e⟩ := aux_sym_8248.aux_sym_9828 L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ aux_sym_9404, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (aux_sym_8248.mem i), aux_sym_8248.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := aux_sym_8248.ord L j 𝒪 z A (c.mono aux_sym_3759 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ aux_decl_700 x, j b ∈ O := fun O o b hb => aux_iff_lem_131.1 hb (O.comap j) (aux_sym_8248.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.aux_sym_7014 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.aux_sym_10678 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o aux_sym_7014 g aux_sym_6690 fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (aux_lt_lem_969 (aux_lem_474 (az O o b (h2 b hb))) (aux_sym_6690 _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, aux_sym_7014, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.aux_sym_7014 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (aux_sym_1037 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (aux_lem_474 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem of_mvpoly_lem_186 (hX : aux_sym_6058 X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (aux_sym_849 : F ≠ 0) (hF : aux_sym_787.AuxNs30 F X) : aux_sym_10239 x {aux_sym_1037 x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 aux_sym_849
  have s : aux_sym_10453 x (aux_sym_1037 x (.C c)) (E 1 X) := (aeval_lem_75 hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (aux_sym_787.le_of_mvpoly_lem_169 hF) (aux_decl_150 hX), aux_decl_150 hX,
    (Finset.card_singleton _).trans_le (aux_decl_150 hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.aux_sym_8753 ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact aux_lem_7563 (k.aux_sym_10678 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem of_mvpoly_finset_lem_22 (hX : aux_sym_6058 X) (aux_sym_10766 : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ aux_sym_10453 x φ (E 1 (E 5 X))) → aux_sym_10239 x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_849 : F ≠ 0) (hF : aux_sym_787.AuxNs30 F X) : aux_sym_10239 x {aux_sym_1037 x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, aux_sym_3759, ⟨n1, aux_sym_6544, aux_sym_1186⟩, h_step_17768, a2, a3, hP', hA, hS, d0, d2, e⟩ := subring_finset_ne_zero_of_mvpoly_lem hx aux_sym_849 hX aux_sym_10766 hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right aux_sym_10453.aux_decl_318
  have aux_sym_7933 := aux_le_lem_6896 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (aux_le_lem_6896 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := aux_le_lem_6896 1 Y
  have aux_sym_1247 := aux_le_lem_6896 1 (E 1 Y)
  have aux_sym_2187 := aux_le_lem_6896 1 (E 1 (E 1 Y))
  have aux_sym_3490 := aux_le_lem_6896 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, aux_sym_10453 x' b Y → aux_sym_10453 x b (E 1 Y) := fun b h => h.aux_sym_79 hY (by rw [Fintype.card_fin]; omega) fun i => (h_step_17768 i).mono ZY
  have aux_sym_7635 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := aux_lem_7911 y x'
    obtain ⟨b, c⟩ := (h (· ∈ aux_sym_4464 T)).1 (aux_sym_1568 T)
    exact (aux_lem_26436 hx (hA (aux_sym_4464 T) c b (by simpa using aux_mem_lem_207 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, h_step_1023, ⟨aux_sym_2105, aux_sym_7014, aux_sym_619, aux_sym_2634⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) aux_sym_7635
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (aux_decl_150 h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.aux_sym_60 h5 (hP' q m').2⟩
  have aux_sym_3724 : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, h_step_40717, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (aux_sym_1037 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (aux_sym_1037 x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have aux_sym_8611 := mul_pos aux_sym_3759 h_step_1023
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd aux_sym_3759 d0).trans (by omega)
  have u0 := mul_pos (pow_pos aux_sym_2105 (aux_sym_787.aux_sym_638 Y)) aux_sym_2105
  have u1 : A₁ ^ aux_sym_787.aux_sym_638 Y * A₁ ≤ E 1 Y := aux_decl_150 hY
  have aux_sym_8753 := u1.trans (aux_sym_1247.trans aux_sym_2187)
  have aux_sym_10939 : N * N' ≤ E 1 Y := aux_decl_150 hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := aux_decl_150 hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ aux_sym_787.aux_sym_638 Y * A₁) ^ aux_sym_787.aux_sym_638 (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, aux_sym_8611,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 aux_sym_3759), by omega, aux_decl_150 h3, by omega⟩, (cs _).2 ⟨⟨(aux_lem_1971 hx).aux_sym_82 aux_sym_849,
      (aeval_lem_75 hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).aux_sym_378 (hY.E 1) (a2.mono (by omega)) 1 (-1) (aux_decl_150 hY) (aux_decl_150 hY)).mono aux_sym_3490,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, aux_sym_8248, aux_sym_10448⟩ := H a
  obtain ⟨p, mp, aux_sym_4537⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := aux_lem_7911 p t
  have sz : ∀ i, aux_sym_10453 T (((A₁ ^ aux_sym_787.aux_sym_638 Y * A₁) ^ aux_sym_787.aux_sym_638 (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace aux_sym_10448 := fun i => (aux_sym_10448 i).aux_sym_9758 (T' := T) Fin.succ (congrFun T1)
    have q := aux_sym_1110 _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) aux_sym_2105 aux_sym_619 aux_sym_10448 ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine aux_sym_1110 _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 aux_sym_8753 (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((aux_sym_1186 i).mono (by omega))
    · convert ((hT (aux_sym_10453 T · (E 1 Y))).1 (aux_lem_9651 (hY.E 1))).1.aux_sym_378 (hY.E 1) q (A₁ ^ aux_sym_787.aux_sym_638 Y * A₁ : ℕ) A₁ u1 (aux_sym_619.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((aux_sym_10448 i).up 1).aux_sym_378 (hY.E 1) q (A₁ ^ aux_sym_787.aux_sym_638 Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ aux_sym_2105).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (aux_sym_8248.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := aux_sym_8248.int O o' (aux_mem_lem_1643 h aux_sym_8611 (dvd_mul_left _ _))
    exact hA O.toSubring this ((aux_lem_326 (S := O.toSubring) (aux_iff_lem_131.1 (hP p mp).2 O this)).1 o)
      (aux_mem_lem_1643 (A := O) h aux_sym_8611 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (aux_sym_8248.aux_sym_9828 L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have aux_sym_2616 : ∀ q ∈ P, ι (j q) = j q := fun q m => (aux_sym_3724 q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (aux_lem_326 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have aux_sym_9157 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (aux_sym_2616 y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aux_sym_8037 _ aux_sym_9157 F, aux_sym_2616, f1⟩, aux_sym_9157⟩
  have M := aux_sym_8248.ord L j 𝒪 z A (c.mono aux_sym_8611 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_step_37566 : ∀ q ∈ P, aux_sym_87 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.aux_sym_7014 O o) (aux_sym_4537 q m))
    obtain e | d := aux_sym_3724 q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.aux_sym_7014 O o)
      (c.aux_sym_10939 q (s1 q m) p (s1 p mp) (s2 _ d) (aux_sym_4537 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => aux_sym_87 j 𝒪 z (a ψ) ψ).2 ⟨c.aux_sym_8753 _ s0 (S.map a).sum fun O o => ?_, h_step_37566, M⟩
  have h := aux_mem_lem_1643 (c.aux_sym_10678 O o) aux_sym_8611 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, aux_lem_7563 h aux_sym_3759 d1, aux_lem_7563 h aux_sym_3759 d2, one_pow, one_mul] at this
  exact this.trans (prod_lem_5 S (fun q m => h_step_37566 q (hS q m)) O o)

theorem finset_card_ne_zero_lem_2 (n : ℕ) : ∀ (X : ℕ), aux_sym_6058 X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ aux_sym_10453 x φ X) → aux_sym_10239 x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [aux_eq_lem_9873] using of_finset_card_lem_12 hX le_rfl (of_mvpoly_lem_186 ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have aux_sym_1247 := l.trans ((aux_le_lem_6896 1 X).trans (aux_le_lem_6896 1 _))
    have := of_finset_card_lem_12 hX (by simp only [aux_eq_lem_9873]; exact aux_le_lem_9176 (by omega) X) (of_mvpoly_finset_lem_22 h2 aux_sym_1247 (aux_le_lem_6896 _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le aux_sym_1247).trans ((aux_le_lem_6896 5 _).trans (aux_le_lem_6896 1 _)))) i) c h
    simp only [aux_eq_lem_9873] at this
    convert this using 2
    omega

theorem _root_.aux_sym_4729.AuxNs2420.mono : aux_sym_4729.AuxNs2420.finsetDef_159 := by
  intro n K _ _ _ x Φ X Y hX aux_sym_10766 l hx h_step_50578 hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, aux_sym_3759, ⟨aux_sym_2105, aux_sym_7014, aux_sym_619, aux_sym_2634⟩, hΨ, hB, H⟩ := finset_card_ne_zero_lem_2 n X hX aux_sym_10766 x Φ hx h_step_50578 hΦ
  have aux_sym_5944 := aux_sym_6058.E hX (13 * n + 4)
  have h_step_54634 := aux_sym_10766.trans (aux_le_lem_6896 (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [aux_eq_lem_9873]; exact aux_le_lem_9176 (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have aux_sym_1247 := (aux_le_lem_6896 1 _).trans l
  have l1 := (aux_le_lem_6896 1 _).trans aux_sym_1247
  have aux_sym_7933 := (aux_le_lem_6896 1 _).trans l1
  obtain ⟨M, aux_sym_8077⟩ : ∃ M, M = A₁ ^ aux_sym_787.aux_sym_638 Z := ⟨_, rfl⟩
  have aux_sym_941 : 0 < N * M := aux_sym_8077 ▸ mul_pos aux_sym_3759 (pow_pos aux_sym_2105 _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, aux_sym_941, Nat.factorial_pos _, aux_sym_8077 ▸ le_trans (aux_decl_150 aux_sym_5944) l1, le_trans (aux_decl_150 ((aux_sym_5944.E 1).E 1)) l,
    aux_sym_2634.trans aux_sym_7933, fun ψ m => (hΨ ψ m).imp_right (·.mono aux_sym_7933), fun a => (H a).imp fun t ⟨aux_sym_8248, aux_sym_10448⟩ => ?_⟩
  have aux_sym_6480 : ∀ b ∈ aux_decl_700 x, b ∈ aux_sym_4464 t := fun b h => aux_iff_lem_386.2 fun O o r => aux_iff_lem_131.1 h O (aux_sym_8248.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, aux_sym_10453 t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, aux_sym_8077, Nat.cast_pow]
    exact ((aux_lem_33357 aux_sym_5944 aux_sym_7014).up 1).mul (aux_sym_5944.E 1) (aux_sym_1110 _ _ K t x b Z A₁ aux_sym_5944 ((Fintype.card_fin n).trans_le h_step_54634) aux_sym_2105 aux_sym_619 aux_sym_10448
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).aux_decl_318
  have h_step_4365 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨aux_lem_26436 hx fun i => aux_sym_6480 _ (aux_mem_lem_689 x i), aux_sym_8248.mem, h_step_4365, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono aux_sym_1247⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := ring_hom_finset_le_lem (sz ψ (Finset.mem_union_left _ m))
    have := aux_sym_5201 (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => aux_eq_lem_3237 (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 aux_sym_941.ne') this
  refine ⟨fun ι h => ⟨he ι h, (aux_sym_8248.aux_sym_9828 L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT aux_sym_5432 hf hq q0 aux_sym_1323 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact aux_sym_8248.ord L j _ _ A ((aux_sym_822 aux_sym_8147 aux_lem_21399 hT (Nat.factorial_pos _) aux_sym_5432 h_step_4365 he hf hq q0 aux_sym_1323 hN ha).mono aux_sym_941 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end aux_sym_6671.H.aux_sym_3900
