import Proofs.General.AuxModule9

namespace AuxNs5712

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 IntermediateField

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L]

open AuxNs5077 in
theorem number_field_finrank_iff_of_finset_lem {C : Type} [AddCommGroup C] (w : AuxNs181 K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset aux_sym_4014, ∀ γ : AuxNs181 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : AuxStruct297) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : AuxNs181 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  obtain ⟨G, -, h2, h3, h4⟩ := subgroup_iff_lem_3 w hf hc
  have h1 : subgroupFinsetDef_9 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (aux_sym_1506 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, galois_eq_of_number_field_subgroup_lem_2 h1,
      Subgroup.index_map_of_injective _ (aux_injective_lem_268 K), galois_eq_lem_2, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (aux_sym_1506 K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (aux_sym_1506 K γ)).symm.trans ?_
  rw [galois_eq_of_number_field_subgroup_lem_2 h1, Subgroup.mem_map_iff_mem (aux_injective_lem_268 K)]

theorem number_field_finrank_le_lem_18 {ζ : aux_sym_4014} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : AuxStruct297) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : AuxNs181 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : aux_sym_4014 →+* aux_sym_4014).eqLocusField (RingHom.id aux_sym_4014)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

theorem aux_lem_5303 (z : aux_sym_3254 X π W φ l) (le : K ≤ L) (f : ∀ γ : AuxNs181 L, aux_sym_10258 ε π φ (AuxNs1944.aux_sym_81 le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : AuxNs181 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : AuxNs372.AuxStruct92 A), ¬ p ∣ N → N • P = 0 → AuxNs1944.aux_sym_81 le γ • P = P) → ∀ N, ¬ p ∣ N → aux_decl_496 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, aux_sym_5355, law⟩ := z.aux_decl_3
  let w : AuxNs181 L →* AddMonoid.End (AuxNs372.AuxStruct92 A) :=
    (DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le)
  let ρ : ι → aux_sym_9092 n →+ AuxNs372.AuxStruct92 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N aux_sym_3759
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ aux_sym_1701.AuxStruct291 n := z.low
  have up : ∀ a ∈ aux_sym_1701.AuxStruct291 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_8208 w ρ (aux_sym_1701.AuxStruct291 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, aux_sym_3308⟩ := aux_sym_2950.T.MvpolyMatrixNs24.aux_decl_365 (r := 2) l z.iso.ne
  have fx : ∀ γ : AuxNs181 L, (∀ (j : ℕ) (P : AuxNs372.AuxStruct92 A), 2 ^ j • P = 0 → AuxNs1944.aux_sym_81 le γ • P = P) →
      ∀ j, aux_decl_496 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem_2 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := aux_sym_3308
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have aux_sym_7835 : aux_sym_3574 ε θ Φ := by
    refine of_complex_lem_636 aux_sym_5355 ⟨fun γ N aux_sym_3759 => ?_, fun N aux_sym_3759 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N aux_sym_3759
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : aux_sym_6119 n N × ι => aux_sym_4240.aux_sym_4831.finset_eq_lem_59 (ρ x.2 (aux_sym_9366 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := aux_sym_1701.MvpolyMatrixNs52.aux_mem_lem_2344 aux_sym_3759 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AuxNs1944.aux_sym_81 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.aux_sym_8675.aux_sym_4978.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, aux_sym_7835, aux_sym_5355⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n) = x • (p ^ s • a : aux_sym_9092 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end AuxNs5712
