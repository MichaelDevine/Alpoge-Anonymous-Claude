import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Matrix.MatrixDetLinearMapLe9
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs6154
open aux_sym_6671 Matrix aux_sym_4729.AuxNs924 Submodule
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_6671.LT.M (aux_sym_96 AuxStruct41 aux_sym_6786 aux_sym_10836 aux_eq_lem_3076 linear_map_eq_lem_13 sum_eq_lem_186)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : MatrixSumStruct n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : aux_sym_6424} {h : ι → ℂ} {J : aux_sym_3583 n ℝ}

theorem aux_sym_7392 [Fintype σ] [DecidableEq σ] (g : AuxStruct114 F) (b : aux_sym_6058 R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, aux_sym_1701 R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ aux_sym_8288 (F R) y} := by
  have z := (K.AuxNs366.aux_lem_5573 σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ aux_sym_8288 (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ aux_sym_8288 (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact aux_lem_17504 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (aux_sym_5572 (F := F) g R (k := 1)))) (aux_sym_6691 (aux_sym_8675 (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem aux_sym_713 (g : AuxStruct114 F) (b : aux_sym_6058 R) {q : ℚ} (h : aux_sym_1701 R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.AuxNs366.aux_sym_1298 _ _ (aux_sym_2284 (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_3081 (j := 0) b le_rfl) (AuxNs4961.aux_sym_151 le_rfl)).trans (aux_sym_5572 (F := F) g R))
theorem aux_lem_27109 (ln : aux_sym_556 F) (b : aux_sym_6058 R) (c : n ≤ R) (e : aux_sym_6786 E h ≃ₗ[ℚ] aux_sym_3583 n ℚ) (s : ∀ k, aux_sym_10453 R (e.symm (Pi.single k 1)).1) (N : aux_sym_6786 E h)
    (m : aux_sym_10453 R N.1) : aux_sym_8288 (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : aux_sym_3583 n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← aux_eq_lem_3076 e y]; simp [Θ, aux_sym_10836, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem of_complex_lem_21 (ln : aux_sym_556 F) (b : aux_sym_6058 R) (c : n ≤ R) (Q : aux_sym_96 L J E ι) (s : ∀ k, aux_sym_10453 R (Q.ρ (Pi.single k 1))) {x : aux_sym_3583 n ℂ}
    (m : ∀ σ : aux_sym_5908, aux_sym_10453 R (Q.ρ (σ ∘ x))) : aux_sym_8288 (F R) x := by
  let Θ := of fun (t : aux_sym_5908 × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [sum_eq_lem_186 Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => aux_sym_2284 t.1.toRingHom (s k _ _)) fun t => aux_sym_2284 t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem aux_lem_25597 (g : AuxStruct114 F) (aux_sym_1952 : auxDef_2013 F) (s : aux_sym_9112 R L) {A : aux_sym_3535 r} {U} (P : aux_sym_6671.Lie.AuxNs2409 L J E A U) (i) (h : aux_sym_8288 R (P.e i)) :
    aux_sym_8288 (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.aux_sym_9805 P
  have aux_sym_6682 : aux_sym_8288 R (star (P.e i)) := fun k => aux_sym_2284 (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, aux_sym_6671.L.aux_sym_8511, smul_mulVec, mul_smul]; exact congrArg _ (t.aux_decl_116 i)
  have a := (aux_sym_1952 _ _ (aux_sym_3013 g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (aux_sym_8405 (F := F) g (s.mono (up g R 0 2)) (aux_lem_1749 (F := F) g s h aux_sym_6682)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.aux_sym_65 i) two_ne_zero)]
  exact this ▸ aux_lem_2683 (F := F) g (aux_sym_3013 g s.1 4) (aux_lem_4805 a) (aux_sym_8505 (aux_lem_11234 (F := F) g s.1 (aux_sym_6682 k) (aux_sym_6682 k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : AuxStruct114 F) (b : aux_sym_6058 R) (c : Fintype.card ι ≤ R) (sh : aux_sym_8288 R h) (κ : AuxStruct41 E) (d : κ.d ≤ R) (a : aux_sym_8288 R κ.a)
include g b c sh d a
theorem finrank_le_lem_25 : Module.finrank ℚ (aux_sym_6786 E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : aux_sym_6786 E h | aux_sym_10453 (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have h_step_21080 : ∀ j y, aux_sym_8288 (F^[j] R) y → aux_sym_10453 (F (F^[j] R)) (Φ y) := fun j y s p q => sum_mem_of_finset_lem_21 (F := F) g (aux_sym_3013 g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => aux_sym_2284 (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : aux_sym_6786 E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_255 (j := 0) b c c) (AuxNs4961.aux_sym_151 d)).trans (aux_sym_5572 (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (aux_sym_6786 E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := aux_sym_7392 g (aux_sym_3013 g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := h_step_21080 0 _ (aux_lem_11772 b s)
    have v := sh.mono (aux_sym_4613 (F := F) g R)
    rcases t with _ | p
    · exact aux_sym_8505 (sum_mem_of_finset_lem_30 (F := F) g (aux_sym_8675 (F := F) g b) (c.trans (aux_sym_4613 (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show aux_sym_1701 _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact aux_lem_11234 (F := F) g (aux_sym_3013 g b 2) (aux_lem_2683 (F := F) g (aux_sym_8675 (F := F) g b) (aux_sym_2284 (starRingEnd ℂ) (u _ _)) (v _)) (aux_lem_2683 (F := F) g (aux_sym_8675 (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : aux_sym_6786 E h | aux_sym_10453 (F^[5] R) N.1}).map (aux_sym_6786 E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (h_step_21080 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem linear_map_eq_lem_53 (ln : aux_sym_556 F) : ∃ (n : ℕ) (L : MatrixSumStruct n) (e : aux_sym_6786 E h ≃ₗ[ℚ] aux_sym_3583 n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    aux_sym_9112 (F^[10] R) L ∧ ∀ k, aux_sym_10453 (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := finrank_le_lem_25 g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (aux_sym_6786 E h))) ℚ (aux_sym_6786 E h), ∀ k, aux_sym_10453 (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => aux_lem_2140 (F := F) g (aux_sym_3013 g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => aux_sym_713 (F := F) g (aux_sym_3013 g b 8) (aux_lem_27109 (F := F) ln (aux_sym_3013 g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => aux_lem_21782 (F := F) g (aux_sym_3013 g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, aux_sym_8738⟩ := linear_map_eq_lem_13 (LinearMap.mk₂ ℚ (fun x y : aux_sym_6786 E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨aux_sym_3013 g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [aux_sym_8738]
  show aux_sym_1701 _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact aux_lem_2683 (F := F) g (aux_sym_3013 g b 9) (aux_lem_17504 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((AuxNs4961.aux_sym_3081 (j := 0) (aux_sym_3013 g b 8) le_rfl).trans (aux_sym_5572 (F := F) g _))))
    (aux_sym_6691 (aux_sym_3013 g b 9))) (aux_sym_8505 (s k p q) (up g R 5 9))
end
theorem aux_sym_10450 (h : aux_sym_10637 F G) (ln : aux_sym_556 F) (aux_sym_1952 : auxDef_2013 F) (kt : auxDef_10206 F) (aux_sym_5381 : aux_sym_10158 F) : auxDef_6186 G := fun D E r A P R s cm sp z aux_sym_1303 => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, h_step_24769⟩ := aux_sym_5381 D E r A P R s cm sp aux_sym_1303
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.matrix_eq_lem_316 (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := aux_sym_3013 g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (AuxNs4961.aux_sym_255 (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (aux_sym_6691 (b 1))).trans (aux_sym_5572 (F := F) g _)
  have h' : aux_sym_8288 (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, aux_sym_10453 (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [h_step_24769 k _ _, aux_sym_738 (aux_sym_6691 (b 1))]
  obtain ⟨n, L, e, he, sl, aux_sym_3644⟩ := linear_map_eq_lem_53 g (b 2) c' (h'.mono (aux_sym_4613 (F := F) g _)) κ (d.trans (aux_sym_4613 (F := F) g _)) (a.mono (aux_sym_4613 (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl aux_sym_3644
  obtain ⟨α, pt, aux_sym_4565, P', ⟨aux_sym_4002, mu⟩, Q'', h2, aux_sym_5470, k, v⟩ := Q'.matrix_complex_ne_zero_of_linear_map_lem cm (by omega) z e he
  have aux_sym_4713 := fun x m => (of_complex_lem_21 (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [aux_sym_5470, aux_sym_10836, Fintype.linearCombination_apply_single, one_smul]; exact aux_sym_3644 k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : aux_sym_10453 (F^[13] R) α := fun i l => aux_sym_7484 (Rat.castHom ℂ) Rat.cast_injective (aux_sym_4713 (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.aux_sym_3042 ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.aux_sym_3042 ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have aux_sym_4639 : ∀ i, aux_sym_8288 (F^[13] R) (P'.e i) := fun i => aux_sym_4713 _ fun σ p q => by
    have o : ∀ p q, aux_sym_1701 (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [aux_lem_14744 (b 1), aux_sym_738 (aux_sym_6691 (b 1))]
    rcases aux_sym_96.aux_sym_4177 σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact aux_sym_8505 (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.aux_sym_284 p)).2 (Q''.aux_decl_436 _ p q), h2]
      exact aux_sym_8505 (aux_lem_2683 (F := F) g (b 3) (aux_lem_4805 (aux_sym_8505 (h' p) (up g R 1 3))) (aux_lem_2683 (F := F) g (b 2)
        (aux_lem_2588 (F := F) g (b 1) (aux_sym_2284 (starRingEnd ℂ) (o q p))) (aux_sym_8505 (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact aux_sym_738 (aux_sym_6691 (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, aux_sym_4565, sα.mono (h.aux_sym_333 R 13), aux_iff_lem_965.2 ⟨sl.mono (h.aux_sym_333 R 12), (of_matrix_card_lem_8 (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((aux_iff_lem_965.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.aux_sym_333 R 14))⟩, _, by omega, P', aux_sym_4002, mu, sp.1.mono (h.aux_sym_333 R 0), fun i =>
    ⟨(aux_sym_4639 i).mono (h.aux_sym_333 R 13), (aux_lem_25597 g aux_sym_1952 (sl.mono (up g R 12 13)) P' i (aux_sym_4639 i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.aux_sym_333 R 18))⟩⟩

end aux_sym_4729.aux_sym_5021.AuxNs6154
