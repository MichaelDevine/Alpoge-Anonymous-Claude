import Proofs.WittVector.WittMvpolyRingHom40

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem aux_eq_lem_16365 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => τ l + δ) a = aux_sym_377 p τ a + δ * aux_sym_377 p 1 a := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem aux_eq_lem_8218 {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : aux_sym_3628 p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem aux_lem_20775 {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : aux_sym_3628 p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem mem_of_witt_lem_19 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : AuxStruct4 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ submoduleDef_52 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ × Fin d => n) K 1 k) :
    wittRingHomAlgHomDef_4 p K κ d n e P ∈
      submoduleDef_52 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := mem_of_witt_prime_lem_4 p K κ d n e (fun _ => 1) a
  rw [submoduleDef_85, mem_restrictSupport_iff] at hd
  have aux_sym_8921 : ∀ b ∈ (wittRingHomAlgHomDef_4 p K κ d n e (monomial a 1)).support,
      aux_sym_377 p (1 : κ × Fin d → ℝ) b = aux_sym_377 p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ aux_sym_377 p 1 b
    exact (aux_sym_8921 b hb).ge.trans' (h1 ha)
  · change aux_sym_377 p 1 b ≤ k
    exact (aux_sym_8921 b hb).le.trans (h2 ha)

theorem le_of_submodule_alg_hom_lem (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : AuxStruct4 K (fun _ : ν => n) →ₐ[K] AuxStruct4 K (fun _ : ν => n)}
    {r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ν => n)} {r' : aux_sym_3628 p κ' (AuxStruct4 K fun _ : ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → AuxStruct4 K fun _ : ν => n}
    (hD : (submoduleDef_45 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDef_45 p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (submoduleDef_45 p (fun _ : ν => n) K 1 k ⊓ submoduleDef_45 p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ submoduleDef_45 p (fun _ : ν => n) K 1 k' ⊓ submoduleDef_45 p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (aux_sym_5167.aux_sym_8787 p K n k r).map ψ.toLinearMap ≤ aux_sym_5167.aux_sym_8787 p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (aux_sym_5167.null p K n k r τ γ U s).map ψ.toLinearMap ≤ aux_sym_5167.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (aux_sym_5167.null p K n k r τ γ U j).map ψ.toLinearMap ≤ aux_sym_5167.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [aux_sym_5167.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [aux_sym_5167.null, aux_sym_5167.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have h_step_26873 : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup h_step_26873 h0) ih) hD

theorem le_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    submoduleDef_45 p (fun _ : ν => n) K 1 k ⊓ submoduleDef_45 p (fun _ : ν => n) K τ γ ≤
      submoduleDef_45 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [aux_sym_6919] at h1 h2 ⊢
  intro a ha
  rw [aux_eq_lem_16365]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem le_of_witt_ring_hom_lem (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : AuxStruct4 K (fun _ : ν => n) →ₐ[K] AuxStruct4 K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : aux_sym_3628 p (κ × Fin d) (AuxStruct4 K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (aux_sym_5167.aux_sym_8787 p K n k r).map ψ.toLinearMap ≤ aux_sym_5167.aux_sym_8787 p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittRingHomAlgHomDef_4 p K κ d n e P, mem_of_witt_lem_19 p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, witt_alg_hom_of_prime_lem, ← AlgHom.comp_apply, aux_lem_20775]
  refine DFunLike.congr_fun (aux_eq_lem_8218 n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end aux_sym_4781.AuxNs4956
