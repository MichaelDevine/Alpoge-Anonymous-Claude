import Proofs.WittVector.WittMvpolyPolyMono
import Proofs.MvPolynomial.MvpolySubmoduleFinsuppMem

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] (x : η → WittVector p S)

private theorem mvpoly_aeval_mem_of_coeff_lem {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submoduleDef_114 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_step_20824 | h_step_20824
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (hcard ▸ h_step_20824)]
    simp
  have aux_sym_8200 : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
    rw [hs, Multiset.map_map]; rfl
  have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
  rw [aux_sym_8200, hcard, Nat.sub_sub_self h_step_20824] at hc
  obtain ⟨l, hl⟩ := he (N - b) (by omega)
  have aux_sym_8090 : s.esymm b = (((-1) ^ b : ℤ) : S) * (x l).coeff 0 := by
    rw [← hl, hc, ← mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
      Even.neg_one_pow ⟨b, rfl⟩, one_mul]
  rw [aux_sym_8090]
  exact aux_mem_lem_1123 _ (by simpa [aux_sym_3308] using coeff_mem_lem_59 K x ⟨(l, 0), hn⟩)

private theorem sum_mem_of_coeff_prod_lem {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submoduleDef_114 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  suffices key : MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submoduleDef_114 p K n x (a * ((p : ℝ) / p ^ n)) by
    simpa [MvPolynomial.psum] using key
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [MvPolynomial.psum] using aux_mem_lem_1123 (N : ℤ) (aux_mem_lem_2056 p K n x)
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
  · have h := aux_mem_lem_1123 ((-1) ^ (a + 1) * a) (mvpoly_aeval_mem_of_coeff_lem (K := K) x e hn he ha)
    push_cast at h
    refine aux_lem_8859 p K n x ?_ h
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · obtain ⟨hc1, aux_sym_514⟩ := Finset.mem_filter.1 hc
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
    have h_step_41168 : 0 < c.1 ∧ c.1 < a := by simpa using aux_sym_514
    have h := aux_mem_lem_1123 ((-1) ^ c.1)
      (aux_mem_lem_1003 (mvpoly_aeval_mem_of_coeff_lem (K := K) x e hn he h_step_41168.1) (ih c.2 (by omega)))
    push_cast at h
    rw [← mul_assoc] at h
    refine aux_lem_8859 p K n x ?_ h
    have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]

variable (K n) in
private def submoduleDef_148 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submoduleDef_114 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

private theorem aux_mono_lem_54 {N : ℕ} (e : Fin N → S) : Monotone (submoduleDef_148 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, aux_lem_8859 p K n x (by linarith) hs, rfl⟩

private theorem aux_mem_lem_729 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submoduleDef_148 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using aux_mem_lem_2056 p K n x, by funext i; simp⟩

private theorem aux_mem_lem_2611 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submoduleDef_148 K n x e a) (hg : g ∈ submoduleDef_148 K n x e b) :
    f * g ∈ submoduleDef_148 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [submoduleDef_148, submoduleDef_148, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, aux_lem_8859 p K n x (le_of_eq ?_)
    (aux_mem_lem_1003 hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

private theorem sum_mem_of_coeff_prod_lem_2 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submoduleDef_148 K n x e γ) : ∑ i, f i ∈ submoduleDef_114 p K n x γ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, s, hs, rfl⟩ := hf
    have h := aux_mem_lem_1003 (sum_mem_of_coeff_prod_lem x e hn he a) hs
    rw [add_sub_cancel, Finset.sum_mul] at h
    exact h
  | zero => simp
  | add f g _ _ hf hg => simpa [Finset.sum_add_distrib] using add_mem hf hg
  | smul c f _ hf => simpa [Finset.smul_sum] using Submodule.smul_mem _ c hf

end Roots

theorem sum_mem_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n N : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) {k : ℝ}
    (hn : 0 < n) (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {y : Fin N → S}
    (hy : y ∈ submoduleDef_114 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k) :
    ∑ i, y i ∈ submoduleDef_114 p K n x k := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_mem_of_coeff_prod_lem_2 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine AuxNs2057.mvpoly_aeval_mem_of_submodule_lem (submoduleDef_148 K n x e) (aux_mono_lem_54 x e)
    (aux_mem_lem_729 x e) (fun _ _ _ _ => aux_mem_lem_2611 x e)
    (fun v => (1 : Option η → ℝ) v.1.1 * aux_sym_3308 p v) _ ?_ Q k fun m hm => aux_sym_6919.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, aux_lem_8859 p K n x (le_of_eq (by simp [aux_sym_3308]))
        (aux_mem_lem_2056 p K n x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [aux_sym_3308] using coeff_mem_lem_59 K x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end aux_sym_4781.aux_sym_5760
