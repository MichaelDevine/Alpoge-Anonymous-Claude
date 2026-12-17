module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3388
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem det_mem_of_matrix_lem_4 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  rw [Matrix.det_apply]
  refine sum_mem fun π _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, h0⟩

theorem sum_eq_of_intermediate_field_submodule_lem {G : ℕ → ℕ} (hG : AuxNs32.AuxNs263 G) (h_step_2695 : aux_sym_8606 G) {K : Type} [Field K] [CharZero K]
    {τ : Type} [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (L : IntermediateField ℚ K)
    {ι : Type} [Fintype ι] {d q : ℕ} (V : ι → Fin d → K) (hn : Fintype.card ι ≤ m) (hV : ∀ t a, V t a ∈ L ∧ aux_sym_9536 m y (V t a))
    (e : Fin q → Fin d → K) (σ : Fin q → Fin d) (he : ∀ s, e s ∈ Submodule.span K (Set.range V))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_step_26873 : ∀ v ∈ Submodule.span K (Set.range V), v = ∑ s, v (σ s) • e s) :
    (∀ s, ∃ c : ι → K, (∀ t, c t ∈ L) ∧ e s = ∑ t, c t • V t) ∧
      ∀ s a, e s a ∈ L ∧ aux_sym_9536 (G^[3] m) y (e s a) := by
  classical
  let E : AuxNs1828 := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨h_step_32240, h_step_50180, -⟩ := hG
  let p : ι → Fin q → K := fun t k => V t (σ k)
  have hp : Submodule.span K (Set.range p) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← (Pi.basisFun K (Fin q)).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := LinearMap.funLeft K K σ) (he s)
    rw [Submodule.map_span, ← Set.range_comp] at hm
    have hbs : (Pi.basisFun K (Fin q)) s = LinearMap.funLeft K K σ (e s) := by
      funext k
      simp [LinearMap.funLeft_apply, hδ, Pi.single_apply, eq_comm]
    have hr : (⇑(LinearMap.funLeft K K σ) ∘ V) = p := rfl
    rw [hr] at hm
    show _ ∈ Submodule.span K (Set.range p)
    rw [hbs]
    exact hm
  obtain ⟨κ, a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' K p
  let b : Module.Basis κ K (Fin q → K) := Module.Basis.mk hli (by rw [aux_sym_2720, hp])
  let f : Fin q ≃ κ := (Pi.basisFun K (Fin q)).indexEquiv b
  let t : Fin q → ι := a ∘ f
  have ht : Function.Injective t := ha.comp f.injective
  have hqm : Fintype.card (Fin q) ≤ m := (Fintype.card_le_of_injective t ht).trans hn
  let N : Matrix (Fin q) (Fin q) K := Matrix.of fun j k => V (t j) (σ k)
  have h_step_3933 : IsUnit N := Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp f f.injective)
  have h_step_3918 : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 h_step_3933
  have h_step_10567 : ∀ j k, N j k ∈ L := fun j k => (hV _ _).1
  have h_step_25647 : N.det ∈ L := det_mem_of_matrix_lem_4 L N h_step_10567
  have hinv : ∀ s j, N⁻¹ s j = N.det⁻¹ * N.adjugate s j := fun s j => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have h_step_15495 : ∀ s j, N⁻¹ s j ∈ L := fun s j => by
    rw [hinv, Matrix.adjugate_apply]
    refine mul_mem (inv_mem h_step_25647) (det_mem_of_matrix_lem_4 L _ fun i k => ?_)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _]
    · exact h_step_10567 _ _
  have hrep : ∀ s, e s = ∑ j, N⁻¹ s j • V (t j) := fun s => by
    have hw : ∑ j, N⁻¹ s j • V (t j) ∈ Submodule.span K (Set.range V) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t j, rfl⟩)
    rw [h_step_26873 _ hw]
    have aux_sym_1515 : ∀ s', (∑ j, N⁻¹ s j • V (t j)) (σ s') = if s = s' then 1 else 0 := fun s' => by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul N h_step_3918) s) s'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [Finset.sum_apply, N] using this
    simp [aux_sym_1515]
  refine ⟨fun s => ⟨fun i => ∑ j, if t j = i then N⁻¹ s j else 0,
    fun i => sum_mem fun j _ => ?_, ?_⟩, fun s c => ?_⟩
  · split_ifs
    exacts [h_step_15495 s j, zero_mem _]
  · rw [hrep s]
    simp only [ite_smul, zero_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp
  let u : Fin q → K := fun j => V (t j) c
  have h_step_1308 : e s c = N.det⁻¹ * (N.updateCol s u).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hrep s, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hinv, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, u]
  have h_step_43070 : G m ≤ G (G m) :=
    h_step_2695.1 ((Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (h_step_2695.2 m)))
  have hD : aux_sym_9536 (G m) y N.det := (h_step_50180 E m (Fin q)).2 N hqm fun j k => (hV _ _).2
  have hD' : aux_sym_9536 (G m) y (N.updateCol s u).det := (h_step_50180 E m (Fin q)).2 _ hqm fun j k => by
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [(hV _ _).2, (hV _ _).2]
  have h_step_44711 : aux_sym_9536 (G (G m)) y N.det⁻¹ := (h_step_32240 E (G m) _ _ hD hD).2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [h_step_1308]
    refine mul_mem (inv_mem h_step_25647) (det_mem_of_matrix_lem_4 L _ fun j k => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [(hV _ _).1, h_step_10567 _ _]
  · rw [h_step_1308]
    exact (h_step_32240 E (G (G m)) _ _ h_step_44711 (aux_sym_10705 h_step_43070 hD')).2.1

end AuxNs3019.AuxNs3294.AuxNs3388
