import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Matrix.MatrixTraceComplexDefs
import Proofs.Matrix.MatrixTraceSubmodule6
import Proofs.Matrix.MatrixDetRingHom48

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1170
open aux_sym_6671 aux_sym_4729.K Matrix Filter Topology
variable {D : AuxStruct54} {R : ℕ}
theorem aux_sym_4293 : {p : aux_sym_5046 D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (aux_sym_5046 D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : aux_sym_5046 D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : aux_sym_5046 D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := aux_sym_2962.AuxNs4467.aux_sym_9224.aux_lem_290 b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem of_complex_lem_170 (h : aux_sym_2788 D R) {p : aux_sym_5046 D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : aux_sym_1701 (A 4 R) (p i j) := by
  have : aux_sym_9112 (aux_sym_4813 h.1) D.L 0 := ⟨h.2.1⟩
  have d : aux_sym_7604 (A 1 R) fun q : Unit × aux_sym_5046 D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := aux_lem_3209 h.1
  have c : aux_decl_368 ℂ (aux_sym_5046 D.n ℂ) ≤ A 1 R := aux_le_lem_3231 h.1 _
  have r : aux_sym_9152 ℂ (A 2 (A 1 R)) () p := ((AuxNs366.aux_lem_6471 Unit _ _ ((aux_sym_10768 h.1).aux_sym_8675 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 aux_sym_4293).1
  rw [aux_eq_lem_9196] at r
  have t : auxDef_6426 ℂ (A 1 (A 3 R)) p := AuxNs366.aux_sym_8548.1 Unit _ _ ((aux_sym_10768 h.1).aux_sym_8675 3) (Nat.zero_le _) (c.trans (aux_le_lem_6523 (by omega) R)) _ _ (·.elim) r
  rw [aux_eq_lem_9196] at t
  exact t (i, j, ())
theorem of_ring_hom_complex_lem_49 (h : aux_sym_2788 D R) {k : Type} [Field k] (f : k →+* ℂ) {p : aux_sym_5046 D.n k} (c : aux_sym_2962.AuxNs1657.aux_sym_9224 p) (i j) : aux_sym_1701 (A 4 R) (p i j) :=
  P.aux_sym_7484 f (of_complex_lem_170 h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem aux_lem_28495 (aux_sym_8116 : aux_sym_2962.complexEventuallyNhdsDef_17) : auxDef_8686 (A 20) := fun _ R _ h e i j => aux_lem_7231 (of_ring_hom_complex_lem_49 h Complex.ofRealHom (aux_sym_2962.MatrixTraceNs8.aux_sym_119 aux_sym_8116 e) i j) (aux_le_lem_6523 (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : aux_sym_6058 R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, aux_sym_1701 R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, aux_sym_9368⟩, aux_sym_9616⟩ := (AuxNs366.aux_lem_5573 (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.aux_sym_2284 (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at aux_sym_9616
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (aux_sym_9368 o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ aux_sym_9616 ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (aux_sym_9368 none).2
    rw [← hy] at a aux_sym_9616
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 aux_sym_9616))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem submodule_le_of_subgroup_lem {n b : ℕ} {Γ : Subgroup (aux_sym_5527 n)} (nb : n ≤ b) (aux_sym_3389 : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | aux_sym_4990 b γ}) :
    Submodule.span ℚ ((fun γ => aux_sym_5088 γ - 1) '' (Γ : Set (aux_sym_5527 n))) ≤
      Submodule.span ℚ ((fun γ => aux_sym_5088 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (aux_sym_5046 n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => aux_sym_5088 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have aux_sym_1403 : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos aux_sym_3389 aux_sym_3389) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (aux_sym_1403 k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, aux_sym_5088 γ - 1 ∈ W k → aux_sym_5088 (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : aux_sym_5088 s - 1 ∈ W k := aux_sym_1403 k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, aux_sym_5088 (s * γ) - 1 = aux_sym_5088 s * (aux_sym_5088 γ - 1) + (aux_sym_5088 s - 1) := fun γ => by
      rw [show aux_sym_5088 (s * γ) = aux_sym_5088 s * aux_sym_5088 γ from L.aux_eq_lem_4990 _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (aux_sym_5088 s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (aux_sym_5555 ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine aux_sym_1403 aux_sym_5336 (Subgroup.closure_induction_left (p := fun γ _ => aux_sym_5088 γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show aux_sym_5088 (1 : aux_sym_5527 n) = 1 from L.aux_eq_lem_9070, sub_self]
  exact zero_mem _
open aux_sym_2962 in
theorem aux_lem_8799 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_2926 : MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (fx : auxDef_10392) (aux_sym_8248 : algHomDef_153) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035)
    (h : aux_sym_2788 D R) (gen : subgroupDef_26 D 3 R) {e} (he : submoduleDef_111 D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ AuxNs3862.AuxNs6001.auxDef_3360 D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := aux_sym_2926 D 3 three_pos dvd_rfl
  obtain ⟨π, p, aux_sym_5923⟩ := AuxNs3862.aux_decl_188 aux_sym_10256 aux_sym_2 aux_sym_8116 he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => aux_sym_5088 γ - 1) '' {γ ∈ D.aux_sym_5807 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have h_step_34343 := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (submodule_le_of_subgroup_lem h.2.1.1 r1 gen.1 (sp _ (aux_sym_5923 (Pi.single i 1)))))
  have aux_sym_2765 := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => aux_sym_5088 γ - 1) '' {γ ∈ D.aux_sym_5807 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ h_step_37974 h_step_44019 using g1
  have : aux_sym_9112 (aux_sym_4813 h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := aux_le_lem_3231 h.1 _
  have aux_sym_6544 : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := aux_le_lem_3231 h.1 _
  have aux_sym_1186 : aux_sym_1701 (A 1 R) (aux_sym_9261 D.L ℂ).det := aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 h.1) 99 (b := (aux_sym_9261 D.L ℂ).det) (by decide) ()) (aux_le_lem_1210 h.1 99)
  have aux_sym_9322 : ∀ (S : Type) [CommRing S], (aux_sym_9261 D.L S).det = ((aux_sym_9261 D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 D.L ℤ)).symm
  have aux_sym_9071 := ((AuxNs366.aux_sym_1298 _ _ aux_sym_1186).2.2.2.2.2.2 ((aux_sym_9261 D.L ℤ).det : ℤ) ((aux_sym_9322 ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at aux_sym_9071
  have aux_sym_9087 : aux_sym_6058 (A 4 R) := (aux_sym_10768 h.1).aux_sym_8675 4
  have aux_sym_9878 : ∀ i a b, aux_sym_1701 (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : aux_sym_9112 (aux_sym_4813 aux_sym_9087) D.L 0 := ⟨(aux_sym_9924 h (aux_le_lem_2368 4 R)).2.1⟩
    have : aux_sym_8737 ℚ (aux_sym_4813 aux_sym_9087) π 0 := .aux_sym_273 (of_ring_hom_complex_lem_49 h (Rat.castHom ℂ) p.ce)
    exact aux_lem_7231 (K.aux_sym_13 (K := ℚ) (aux_sym_4813 aux_sym_9087) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((aux_le_lem_1210 aux_sym_9087 99).trans_eq (aux_eq_lem_9196 1 4 R))
  have aux_sym_6223 : ∀ j a b, aux_sym_1701 (A 5 R) (g j a b) := fun j a b => by
    have aux_sym_8407 : aux_sym_6058 (A 1 R) := (aux_sym_10768 h.1).aux_sym_8675 1
    have : ∀ x y, aux_sym_2733 (aux_sym_4813 aux_sym_8407) ((γ j).1 x y).natAbs 0 := fun x y => .aux_lem_90 (((h_step_37974 j).2 x y).trans (Int.ofNat_le.2 aux_sym_6544))
    have : aux_sym_2733 (aux_sym_4813 aux_sym_8407) D.n 0 := ⟨h.2.1.1.trans (aux_le_lem_2368 1 R)⟩
    rw [← h_step_44019]
    exact aux_lem_7231 (K.aux_sym_13 (K := ℚ) (aux_sym_4813 aux_sym_8407) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : aux_sym_5046 D.n ℚ)) (by decide) (a, b, ()))
      (((aux_le_lem_1210 aux_sym_8407 99).trans_eq (aux_eq_lem_9196 1 1 R)).trans (aux_le_lem_6523 (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := h_step_34343 i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((aux_sym_10768 h.1).aux_sym_8675 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ aux_sym_2765).trans (n1.trans (aux_le_lem_6523 (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (aux_sym_9878 i _ _) fun j => aux_sym_6223 j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [aux_eq_lem_9196] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (aux_sym_9261 D.L ℚ).det ≠ 0 := L.det_ne_zero_lem_7 D.mem
  have aux_sym_3759 : 0 < (A 6 R).factorial * ((aux_sym_9261 D.L ℤ).det.natAbs * (aux_sym_9261 D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (aux_sym_9322 ℚ ▸ d0))))
  refine ⟨_, aux_sym_3759, ?_, AuxNs3862.AuxNs6001.of_sum_lem_40 aux_sym_2 aux_sym_8116 el fx aux_sym_8248 aux_sym_5655 aux_sym_1033 t s p aux_sym_5923 (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (h_step_37974 j).1)
    (fun _ => h_step_44019) aux_sym_3759 (C := fun i j => (z i j * (aux_sym_9261 D.L ℤ).det) • (aux_sym_9261 D.L ℤ).adjugate) fun i j => ?_⟩
  · have aux_sym_4226 : aux_sym_6058 (A 6 R) := (aux_sym_10768 h.1).aux_sym_8675 6
    have : aux_sym_2733 (aux_sym_4813 aux_sym_4226) (aux_sym_9261 D.L ℤ).det.natAbs 0 := .aux_lem_90 (aux_sym_9071.trans (Int.ofNat_le.2 (aux_le_lem_6523 (j := 1) (k := 6) (by omega) R)))
    exact (aux_le_lem_3231 aux_sym_4226 _).trans_eq (aux_eq_lem_9196 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← aux_sym_9322 ℚ]
    congr 1
    field_simp

end aux_sym_4729.aux_sym_6445.AuxNs1170
