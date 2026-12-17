module
public import Proofs.WittVector.WittMvpolyAlgHomEq2
public import Proofs.MvPolynomial.MvpolyIdealRingHom8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs60.AuxNs299

theorem of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → aux_sym_3628 p (idealDef_68.θ ⊕ idealDef_68.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    idealDef_68.WittPrimeCoeffStruct x g w fun _ => rename (aux_decl_236 idealDef_68) (X (.inl ()) ^ w) where
  homogeneous _ := of_mvpoly_lem_346 p <| by
    simpa [Cone.aux_sym_257] using (isWeightedHomogeneous_X k idealDef_68.aux_sym_257 (.inl ())).pow w
  aux_sym_10940 _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (of_mvpoly_lem_36 _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (coeff_aeval_eq_of_mvpoly_lem_11 (𝒞 := idealDef_68) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (coeff_aeval_eq_of_mvpoly_lem_11 (𝒞 := idealDef_68) _ _).trans
      (Eq.trans ?_ (coeff_aeval_eq_of_mvpoly_lem_11 (𝒞 := idealDef_68) y _).symm)
    simp only [coeff_eq_of_witt_lem_39 ht]

theorem aux_lem_23422 : idealDef_68.AuxNs597 1 := by
  have aux_sym_3753 : ∀ a, |(1 : MvPolynomial (idealDef_68.θ ⊕ idealDef_68.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, aux_sym_3753⟩, fun _ => ⟨by simp, aux_sym_3753⟩,
    fun _ i => by simp⟩

theorem aux_lem_25582 (g : ℕ) : idealDef_68.wittMvpolyPrimeDef_17 g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := of_prime_coeff_lem x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.aux_sym_10940 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem aux_lem_15192 (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ idealDef_68.wittMvpolyPrimeDef_17 g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, aux_sym_8036, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := aux_sym_8036 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : aux_sym_384 idealDef_68.depth =>
      (0 : WittVector p (aux_sym_1256.aux_sym_7932 p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end aux_sym_5167.aux_sym_6953.AuxNs3439
