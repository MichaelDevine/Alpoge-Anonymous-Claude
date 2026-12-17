import Proofs.MvPolynomial.MvpolyDetLinearMap4

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

section
variable {d n : ℕ}

private theorem aux_injective_lem_373 (l : Fin d) : Function.Injective (aux_sym_6013 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, aux_sym_6589⟩ h
  have hj : j = j' := congrArg (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem aux_injective_lem_318 (l : Fin d) (b : aux_sym_87 (auxDef_2553 d n)) :
    Function.Injective fun I : aux_sym_87 (auxDef_2553 1 n) => b + mapDomain (aux_sym_6013 l) I :=
  (add_right_injective b).comp (mapDomain_injective (aux_injective_lem_373 l))

private theorem aux_eq_zero_lem_2108 {l : Fin d} (I : aux_sym_87 (auxDef_2553 1 n)) {v : aux_sym_384 (auxDef_2553 d n)}
    (aux_sym_6589 : v.1.1 ≠ l) :
    mapDomain (aux_sym_6013 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => aux_sym_6589 (hu ▸ rfl)

private theorem aux_iff_lem_2047 {l : Fin d} {e b : aux_sym_87 (auxDef_2553 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : aux_sym_87 (auxDef_2553 1 n)} :
    e + mapDomain (aux_sym_6013 l) J = b + mapDomain (aux_sym_6013 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : aux_sym_87 (auxDef_2553 d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (aux_sym_6013 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have aux_sym_5952 : J = I := by
    ext u
    have := DFunLike.congr_fun h (aux_sym_6013 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (aux_injective_lem_373 l)] using this
  subst aux_sym_5952
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_eq_lem_106 {K : Type} [Field K] {l : Fin d} {e b : aux_sym_87 (auxDef_2553 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : AuxStruct4 K (auxDef_2553 1 n))
    (I : aux_sym_87 (auxDef_2553 1 n)) :
    (monomial e r * rename (aux_sym_6013 l) R).coeff (b + mapDomain (aux_sym_6013 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum,
      coeff_monomial,
    aux_iff_lem_2047 he hb]
  by_cases h_step_42796 : e = b
  · simp only [h_step_42796, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_step_42796]

private theorem aux_ne_lem_34 (l : Fin d) (a : aux_sym_87 (auxDef_2553 d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (aux_sym_6013 l) (comapDomain (aux_sym_6013 l) a (aux_injective_lem_373 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases aux_sym_6589 : v.1.1 = l
  · let u : aux_sym_384 (auxDef_2553 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : aux_sym_6013 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at aux_sym_6589
      subst aux_sym_6589
      rfl
    simp only [aux_sym_6589, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (aux_injective_lem_373 l), comapDomain_apply]
  · simp only [aux_sym_6589, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [aux_eq_zero_lem_2108 _ aux_sym_6589, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem aux_eq_lem_3165 {l : Fin d} (z : ℤ) {v : aux_sym_384 (auxDef_2553 d n)} (aux_sym_6589 : v.1.1 ≠ l) :
    aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) (X v) = X v := by
  rw [aux_sym_79, aux_lem_23598, Pi.add_apply, aux_sym_3628.eq_of_ring_hom_lem_69, wittDef_21, Pi.single_eq_of_ne aux_sym_6589, Int.cast_zero, zero_add, aux_sym_3790,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem aux_eq_lem_11034 {l : Fin d} (z : ℤ) {e : aux_sym_87 (auxDef_2553 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v aux_sym_6589 => by rw [map_pow, aux_eq_lem_3165 z (he v aux_sym_6589)]

private theorem aux_lem_24361 (l : Fin d) (z : ℤ) (R : AuxStruct4 K (auxDef_2553 1 n)) :
    aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) (rename (aux_sym_6013 l) R) =
      rename (aux_sym_6013 l) (aux_sym_79 _ K (wittDef_21 p K fun _ => z) R) := by
  have key : (aux_sym_79 (auxDef_2553 d n) K (wittDef_21 p K (Pi.single l z))).comp (rename (aux_sym_6013 (n := n) l)) =
      (rename (aux_sym_6013 (n := n) l)).comp (aux_sym_79 (auxDef_2553 1 n) K (wittDef_21 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_79, aux_sym_79, aux_lem_23598, aux_lem_23598]
    have hw : WittVector.map (rename (aux_sym_6013 (n := n) l) :
        AuxStruct4 K (auxDef_2553 1 n) →ₐ[K] AuxStruct4 K (auxDef_2553 d n)).toRingHom
        ((aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_2553 1 n)) (wittDef_21 p K fun _ => z) + aux_sym_3790 p (auxDef_2553 1 n) K :
            aux_sym_3628 p (Fin 1) _) u.1.1) =
        (aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_2553 d n)) (wittDef_21 p K (Pi.single l z)) + aux_sym_3790 p (auxDef_2553 d n) K :
            aux_sym_3628 p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, aux_sym_3628.eq_of_ring_hom_lem_69, aux_sym_3628.eq_of_ring_hom_lem_69, wittDef_21, wittDef_21, map_intCast,
          Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, aux_sym_3790, aux_sym_3790, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (aux_sym_6013 l) _
      · exact map_zero (rename (aux_sym_6013 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem aux_lem_21810 : linearMapPrimeCoeffDef := by
  intro p _ K _ d n l b hb
  let c : AuxStruct4 K (auxDef_2553 d n) →ₗ[K] AuxStruct4 K (auxDef_2553 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : aux_sym_87 (auxDef_2553 1 n) => b + mapDomain (aux_sym_6013 l) I)
          (aux_injective_lem_318 l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : aux_sym_87 (auxDef_2553 d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : AuxStruct4 K (auxDef_2553 1 n)),
      c (monomial e r * rename (aux_sym_6013 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (aux_sym_6013 l) R).coeff (b + mapDomain (aux_sym_6013 l) I) = _
    rw [coeff_eq_lem_106 he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := aux_ne_lem_34 l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v aux_sym_6589
      rw [support_filter, Finset.mem_filter] at aux_sym_6589
      exact aux_sym_6589.2
    have h_step_16576 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (aux_sym_6013 l) (monomial (comapDomain (aux_sym_6013 l) a (aux_injective_lem_373 l).injOn)
            1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_step_16576, map_mul, aux_eq_lem_11034 z hoff, aux_lem_24361, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem aux_eq_zero_lem_398 {Q : AuxStruct4 K (auxDef_2553 1 n)} {y : aux_sym_3628 p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ submoduleDef_45 p _ K 1 0) (hy : Q ∈ submoduleComapDef _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra aux_sym_6589
    have h1 := aux_sym_6919.1 hQ a ha
    have h2 : (a v : ℝ) * aux_sym_3308 p v ≤ aux_sym_377 p 1 a := by
      rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 aux_sym_6589
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * aux_sym_3308 p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (aux_lt_lem_377 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * aux_sym_3308 p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero aux_sym_6589)) (aux_lt_lem_377 v)
    linarith
  have h0 := (aux_iff_lem_394.1 hy) 0 (by simpa [aux_sym_377] using hθ.le)
  rw [aux_lem_13119, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem aux_mem_lem_748 {ι : Type} {dep : ι → ℕ} {Q : AuxStruct4 K dep} {γ : ℝ}
    (h : Q ∈ submoduleDef_45 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ submoduleDef_45 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact aux_sym_3570 ih h

private theorem aux_mem_lem_2313 {ι : Type} {dep : ι → ℕ} {Q : AuxStruct4 K dep} {θ : ℝ}
    (h : Q ∈ submoduleDef_80 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ submoduleDef_80 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact aux_mem_lem_1528 ih (aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_549.1 h a ha).le)

theorem aux_lem_17739 : auxDef_2860 := by
  intro aux_sym_5944 hI hL n M p _ hB K _ _ _ θ Q hθ hQ h_step_27836
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ aux_sym_9927 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (aux_sym_384 (auxDef_2553 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine aux_eq_zero_lem_398 hθ (aux_sym_6919.2 fun a _ => ?_) (h_step_27836 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [aux_sym_377]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact aux_eq_zero_lem_398 hθ (by simpa using hQ) (h_step_27836 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra h_step_17208
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have aux_sym_6804 : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ aux_sym_6804, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have h_step_21100 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have h_step_12524 : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have h_step_17883 : x - 1 < δ := Nat.sub_one_lt_floor x
  have h_step_33313 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have h_step_49831 : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have h_step_36383 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast h_step_12524.trans (h1.trans (h_step_21100.le.trans (h2.trans h_step_33313)))
  have h_step_34342 : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left h_step_17883 (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← h_step_21100]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : aux_sym_9927 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [aux_sym_9927, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ submoduleDef_45 p _ K 1 (γ : ℝ) := by
    refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (aux_mem_lem_748 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := h_step_33313
  obtain ⟨ρ, R, hρ, h_step_12408, hRs, h_step_26250, h_step_51560⟩ :=
    aux_sym_5944 p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ h_step_17208) hQi hδ1 h_step_36383 h_step_34342 hp
  refine h_step_12408 (hL p K m (aux_sym_9927 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h_step_51560 a ha).trans ?_
    have h_step_42916 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ aux_sym_9927 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (auxDef_2553 1 (m + 1)) (wittDef_21 p K ω)) with hq
    have h_step_27854 : Q ^ i ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact aux_mem_lem_2313 (Submodule.mem_comap.1 (h_step_27836 ω hω)) hi1
    have h_step_26455 : ∀ c : ℝ, c ≤ i * θ → aux_sym_7393 p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((aux_iff_lem_394.1 h_step_27854) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left h_step_12524 aux_sym_6804.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := h_step_21100
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (h_step_26455 _ hc) h_step_26250
    exact aux_iff_lem_394.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end aux_sym_5167.aux_sym_9444

end

end
