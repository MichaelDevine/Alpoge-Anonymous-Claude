module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32

open MvPolynomial Module

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, h0⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, h0⟩

private theorem iff_of_ring_hom_lem_31 {τ K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')
    (hφ : Function.Injective φ) {y : τ → K} {y' : τ → K'} (hy : ∀ i, φ (y i) = y' i) (x : K)
    {g : ℕ} : aux_sym_9536 g y' (φ x) ↔ aux_sym_9536 g y x := by
  have key (H : MvPolynomial (Option τ) ℤ) : aeval (fun o : Option τ => o.elim (φ x) y') H =
      φ (aeval (fun o : Option τ => o.elim x y) H) := by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => cases i <;> simp [hp, hy]
  refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [key, map_eq_zero_iff φ hφ]

private theorem aux_sym_6781 {K τ : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {L : IntermediateField ℚ K} (hyL : ∀ i, y i ∈ L) {g : ℕ}
    {x : K} (hx : aux_sym_9536 g y x) : IsAlgebraic L x := by
  obtain ⟨H, hH, -, h_step_39941⟩ := hx
  have h_step_32633 : ¬ AlgebraicIndependent ℚ (fun o : Option τ => o.elim x y) := fun h => by
    have h0 := h.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H)
      (by rw [aeval_map_algebraMap]; exact h_step_39941)
    exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  have hadj : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x :=
    not_not.1 fun ht => h_step_32633 ((hy.option_iff_transcendental x).2 ht)
  exact hadj.tower_top_of_subalgebra_le (B := L.toSubalgebra)
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyL i))

private theorem eq_zero_of_lin_indep_alg_hom_lem {L F Ω : Type} [Field L] [Field F] [Field Ω]
    [Algebra L F] [Algebra L Ω] [FiniteDimensional L F] [Algebra.IsSeparable L F] [IsAlgClosed Ω]
    {κ : Type} [Fintype κ] {z : κ → F} (hz : LinearIndependent L z) {d : κ → Ω}
    (h : ∀ σ : F →ₐ[L] Ω, ∑ k, d k * σ (z k) = 0) : d = 0 := by
  classical
  have : Nonempty (F →ₐ[L] Ω) := ⟨IsAlgClosed.lift⟩
  let Λ : (F →ₗ[L] Ω) →ₗ[Ω] Ω :=
    { toFun := fun ψ => ∑ k, d k * ψ (z k)
      map_add' := fun ψ χ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by simp [Finset.mul_sum, mul_left_comm] }
  have h_step_26873 : Submodule.span Ω (Set.range (AlgHom.toLinearMap : (F →ₐ[L] Ω) → F →ₗ[L] Ω)) = ⊤ :=
    (linearIndependent_toLinearMap L F Ω).span_eq_top_of_card_eq_finrank
      (by rw [AlgHom.card, finrank_linearMap_self])
  have aux_sym_5181 : ⊤ ≤ LinearMap.ker Λ :=
    h_step_26873 ▸ Submodule.span_le.2 (by rintro _ ⟨σ, rfl⟩; exact h σ)
  ext k₀
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Basis.span hz).coord k₀)
  have hfz (k : κ) : f (z k) = if k = k₀ then 1 else 0 := by
    simpa [Basis.span_apply, Finsupp.single_apply] using congrArg (· (Basis.span hz k)) hf
  simpa [Λ, hfz] using aux_sym_5181 (Submodule.mem_top (x := (Algebra.linearMap L Ω) ∘ₗ f))

private theorem of_intermediate_field_lin_indep_lem {G : ℕ → ℕ} (h_step_2826 : AuxNs1834 G) {E : AuxNs1828} {g : ℕ}
    {L : IntermediateField ℚ E.K} (hyL : ∀ i, E.y i ∈ L) {κ : Type} [Fintype κ] {w : κ → E.K}
    (hw : E.AuxStruct302 g w) (hli : LinearIndependent L w) {x : E.K} (hx : aux_sym_9536 g E.y x)
    {c : κ → L} (hc : ∑ k, c k • w k = x) (k : κ) : aux_sym_9536 (G g) E.y (c k : E.K) := by
  classical
  let Ω := AlgebraicClosure E.K
  have hind : AlgebraicIndependent ℚ (algebraMap E.K Ω ∘ E.y) :=
    E.indep.map' (f := IsScalarTower.toAlgHom ℚ E.K Ω) (algebraMap E.K Ω).injective
  let E' : AuxNs1828 := { K := Ω, τ := E.τ, y := algebraMap E.K Ω ∘ E.y, indep := hind }
  let : Algebra L Ω := ((algebraMap E.K Ω).comp (algebraMap L E.K)).toAlgebra
  let F := IntermediateField.adjoin L (Set.range w)
  have : FiniteDimensional L F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨k, rfl⟩
    exact (aux_sym_6781 E.indep hyL (hw.2.2 k)).isIntegral)
  let aux_sym_5996 (k : κ) : F := ⟨w k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let aux_sym_7006 (i : E.τ) : F := algebraMap L F ⟨E.y i, hyL i⟩
  have hσ (σ : F →ₐ[L] Ω) (f : F) (hf : aux_sym_9536 g E.y (f : E.K)) : aux_sym_9536 g E'.y (σ f) :=
    (iff_of_ring_hom_lem_31 σ.toRingHom σ.toRingHom.injective (y := aux_sym_7006) (fun i => σ.commutes _) f).2
      ((iff_of_ring_hom_lem_31 (algebraMap F E.K) (algebraMap F E.K).injective (y := aux_sym_7006)
        (fun i => rfl) f).1 hf)
  let aux_sym_10451 : F := ∑ k, c k • aux_sym_5996 k
  have hxF : (aux_sym_10451 : E.K) = x := by simp [aux_sym_10451, aux_sym_5996, ← hc]
  have hc' (σ : F →ₐ[L] Ω) : ∑ k, σ (aux_sym_5996 k) * algebraMap L Ω (c k) = σ aux_sym_10451 := by
    simp [aux_sym_10451, map_sum, Algebra.smul_def, mul_comm]
  obtain ⟨d, hd, h_step_2799⟩ := h_step_2826 E' g ⊤ (F →ₐ[L] Ω) κ (fun σ k => σ (aux_sym_5996 k)) (fun σ => σ aux_sym_10451) hw.2.1
    (fun σ => ⟨⟨trivial, hσ σ aux_sym_10451 (hxF ▸ hx)⟩, fun k => ⟨trivial, hσ σ (aux_sym_5996 k) (hw.2.2 k)⟩⟩)
    ⟨fun k => algebraMap L Ω (c k), hc'⟩
  have hdc : d = fun k => algebraMap L Ω (c k) := by
    refine sub_eq_zero.1 (eq_zero_of_lin_indep_alg_hom_lem (F := F) (z := aux_sym_5996)
      (LinearIndependent.of_comp F.val.toLinearMap hli) fun σ => ?_)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    simp_rw [mul_comm _ (σ _)]
    rw [h_step_2799 σ, hc' σ]
  have hk := (hd k).2
  rw [hdc] at hk
  exact (iff_of_ring_hom_lem_31 (algebraMap E.K Ω) (algebraMap E.K Ω).injective (fun i => rfl) _).1 hk

theorem aux_lem_23174 : auxDef_7725 := by
  intro G G' hGG' h_step_32240 h_step_2826 E g L ι _ z x hyL hz hx hxz
  classical
  have aux_sym_8526 : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hGG'.1.2 b))
  have h_step_35702 : G g ≤ G' g := by
    refine le_trans ?_ (hGG'.2 g)
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' L z
  have : Fintype κ := Fintype.ofInjective a ha
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (by rwa [← h_step_26873] at hxz)
  have hsize := of_intermediate_field_lin_indep_lem h_step_2826 hyL
    ⟨hz.1, (Fintype.card_le_of_injective a ha).trans hz.2.1, fun k => hz.2.2 (a k)⟩ hli hx hc
  refine ⟨Function.extend a (fun k => (c k : E.K)) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [ha.extend_apply]
      exact ⟨(c k).2, aux_sym_10705 h_step_35702 (hsize k)⟩
    · rw [Function.extend_apply' _ _ _ hj]
      refine ⟨zero_mem L, aux_sym_10705 h_step_35702 ?_⟩
      simpa using (h_step_32240 E g x x hx hx).2.2.2.2.2 0 (by simp)
  · rw [← hc]
    refine Fintype.sum_of_injective a ha _ _ (fun j hj => ?_) fun k => ?_
    · rw [Function.extend_apply' _ _ _ (by simpa using hj), Pi.zero_apply, zero_mul]
    · rw [ha.extend_apply]
      simp [Algebra.smul_def]

end aux_sym_5167.V.aux_sym_7037.AuxNs32
