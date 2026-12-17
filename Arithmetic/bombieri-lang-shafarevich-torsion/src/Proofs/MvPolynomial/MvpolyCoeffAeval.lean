module

public import Proofs.MvPolynomial.MvpolyPolyPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def aux_sym_2463 (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem aux_lem_22030 (c : 𝒞.θ → k) :
    (aux_sym_2463 c).IsWeightedHomogeneous 𝒞.aux_sym_257 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.aux_sym_257 (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.aux_sym_257 (.inl a))
    rw [zero_add] at h
    exact h

private theorem aeval_lem_17 {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (aux_sym_2463 c) = ∑ a, c a • z (.inl a) := by
  simp [aux_sym_2463, Algebra.smul_def]

theorem aux_lem_14175 : auxDef_8473 := by
  intro h_step_37850 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := h_step_37850 k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (aux_decl_236 𝒞) (aux_sym_2463 c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [coeff_aeval_eq_of_mvpoly_lem_11, aeval_lem_17]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((of_mvpoly_lem_346 p
      (aux_lem_22030 c)).pow m).mul (hP.homogeneous f)
  · exact (le_of_mvpoly_lem_151
      (by simpa using (of_mvpoly_lem_36 _).pow m) _).trans
      (hP.aux_sym_10940 f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, coeff_eq_of_witt_lem_39 ht, hP.scale S y hy f t ht]

end aux_sym_5167.aux_sym_6953.AuxNs3439
