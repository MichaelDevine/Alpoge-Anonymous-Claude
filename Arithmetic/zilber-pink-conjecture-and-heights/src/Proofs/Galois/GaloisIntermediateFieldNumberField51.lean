import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Galois.GaloisNumberFieldPlaceNeZero6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs4807
open aux_sym_6671 aux_sym_6671.AuxNs465 aux_sym_6671.AuxNs465.AuxNs4807 aux_sym_4729.K.AuxNs4807 NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance h_step_38484 (b : ℕ) : NumberField (aux_sym_10787 b) := {}
theorem aux_lem_9323 (b : ℕ) : Normal ℚ (aux_sym_10787 b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(aux_lem_1861 h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance h_step_501 (b : ℕ) : @IsGalois ℚ _ (aux_sym_10787 b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (aux_sym_10787 b) _ DivisionRing.toRatAlgebra _ (aux_lem_9323 b)
theorem aux_exists_lem_181 (aux_sym_7933 : l ≠ 0) (h : l ≤ b) : ∃ ζ : aux_sym_10787 b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l aux_sym_7933
  ⟨⟨_, aux_mem_lem_1024 ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero aux_sym_7933) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (aux_sym_10787 b).val) r Subtype.val_injective⟩
theorem aux_lem_9053 (h : 4 ≤ b) : IsTotallyComplex (aux_sym_10787 b) := (aux_exists_lem_181 four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem finrank_lem_5 (h : 4 ≤ b) : K.AuxNs4807.AuxNs34 b 6 (finrank ℚ (aux_sym_10787 b)) ∧ K.AuxNs4807.AuxNs34 b 151 (aux_sym_9404 (aux_sym_10787 b)) := by
  have := (aux_sym_216 K.AuxNs366.aux_sym_1298 h (aux_lem_8175 b).toFinset fun z => (aux_lem_8175 b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.AuxNs4807.AuxNs34 b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).aux_decl_157 (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem aux_lem_27098 {i j c x : ℕ} (h : K.AuxNs4807.AuxNs34 b j c) (k : K.AuxNs4807.AuxNs34 c i x) : K.AuxNs4807.AuxNs34 b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem aux_decl_178 (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.AuxNs4807.AuxNs34 b (700 * e) b' ∧ ∃ i φ, aux_sym_5412 (aux_sym_9773 (aux_sym_10787 b) b) (aux_sym_9773 (aux_sym_10787 b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, aux_lem_26674 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have aux_sym_8738 := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := aux_exists_lem_181 p.ne_zero lb
    have := aux_lem_9053 h
    obtain ⟨d, m⟩ := finrank_lem_5 h
    have o : K.AuxNs4807.AuxNs34 b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.aux_decl_157 lb))).add ((((((m.mul (o.add m).aux_sym_111).add (o.aux_decl_157 (b := 1) (by omega))).pow (o.aux_decl_157 lb)).pow d)).mul (d.pow d))
    generalize hc : b + aux_sym_9404 (aux_sym_10787 b) + _ + _ = c at t
    obtain ⟨i, φ, aux_sym_1112⟩ := exists_of_galois_ring_hom_lem (K := aux_sym_10787 c) (n := b + aux_sym_9404 (aux_sym_10787 b)) (k := k) (inclusion (aux_le_lem_9066 (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : aux_sym_10787 b) : ℂ) p.pos
        obtain ⟨m1, aux_sym_1112⟩ := aux_decl_78 γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, aux_mem_lem_1024 ⟨expand ℤ l (minpoly ℤ (γ : aux_sym_10787 b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((aux_sym_10787 b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(aux_sym_1112 _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, aux_sym_9946⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (aux_lem_27098 t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((aux_lem_26674 (aux_subset_lem_35 (by omega))).comp aux_sym_1112).comp (aux_lem_26674 (aux_subset_lem_35 (by omega)))).comp aux_sym_9946⟩

theorem aux_sym_7026 (g : AuxStruct114 F) : auxDef_8298 F := by
  intro R L _ _ m aux_sym_7269 le z aux_sym_6506 p q lt V _ h s w aux_sym_10673 aux_sym_9569
  have aux_sym_7269 : 65536 ≤ R := aux_sym_7269
  obtain ⟨e, e0, e1, k⟩ := aux_lem_25851 L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := aux_sym_10787 (R + e)) (n := R + e) (k := k) (inclusion (le.trans (aux_le_lem_9066 (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, aux_sym_1112⟩ := aux_decl_178 e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := finrank_lem_5 (b := R) (by omega)
  obtain ⟨d', n'⟩ := finrank_le_of_ring_hom_lem_3 (inclusion le).toRingHom
  have o : K.AuxNs4807.AuxNs34 R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.aux_decl_157 aux_sym_6506).pow (d.aux_decl_157 d')).mul ((o.aux_decl_157 (b := 2) (by omega)).pow ((n.aux_decl_157 n').aux_sym_111.pow (d.aux_decl_157 d')))).aux_decl_157 e1
  have y := (o.add ((o.aux_decl_157 (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((aux_lem_27098 (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.aux_sym_7235 (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp aux_sym_1112) q (u.trans_lt lt) (aux_lem_16233 (aux_sym_10787 b).val.toRingHom q ⟨V, h⟩ fun a => aux_lem_1314 s u a a.2)
    ⟨w, aux_sym_10673.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le aux_sym_9569)))⟩ aux_sym_9569

theorem tor (g : AuxStruct114 F) (aux_sym_1168 : aux_sym_10087 F) : auxDef_11570 (aux_sym_8270 F) := by
  intro D c 𝔱 m R aux_sym_8675 z aux_sym_6506 p q lt V h _ s
  obtain ⟨e, al, he⟩ := aux_sym_1168 D c 𝔱 R aux_sym_8675
  have ch := g.aux_sym_78 aux_sym_8675.1.1
  have n := aux_sym_8675.1.2.1.1
  have := aux_lem_9053 (b := F R) (by omega)
  let j := (aux_sym_10787 (F R)).val.toRingHom
  have ii : ∀ {a} {x : aux_sym_10787 (F R)}, aux_sym_1701 a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.AuxNs366.aux_sym_1298 _ _ (K.P.aux_sym_2284 j k)).2.2.2.2.1
  have aux_sym_9054 : ∀ {x : aux_sym_10787 (F R)}, aux_sym_1701 (F R) x.1 → aux_sym_1701 (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have aux_sym_2778 := g.aux_sym_111 (F (F (F R))) le_rfl
  have y2 := g.mul _ aux_sym_2778 aux_sym_2778
  have h_step_28263 := g.mul _ (show m ≤ _ by omega) y2
  refine aux_sym_2461 aux_sym_8675.2.1 z e he j (.of fun a i => ⟨e i a, aux_mem_lem_1024 (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (ne_of_galois_ideal_lem j q h (fun v => aux_sym_7026 g _ (aux_sym_10787 (F R)) _ (show 65536 ≤ _ by omega) (aux_le_lem_9066 (by omega)) (by positivity) h_step_28263 p q (by omega) V h h
      (aux_lem_1314 s (by omega)) _ v.isMaximal) (fun a => aux_lem_1314 s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.aux_lem_31527 ((aux_sym_9054 (al i a)).up (by omega)) (g.aux_lem_18589 (fun a i => aux_sym_9054 (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : aux_sym_10787 (F R), aux_sym_1701 (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, aux_sym_9054 a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, aux_eq_lem_7309 (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ AuxNs924.aux_lem_17504 (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.aux_sym_111 _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact aux_eq_lem_7309 (K.P.aux_sym_2284 j (g.aux_lem_13541 (K.P.aux_sym_2284 (σ : aux_sym_10787 (F R) →+* aux_sym_10787 (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end aux_sym_4729.M.AuxNs4807
