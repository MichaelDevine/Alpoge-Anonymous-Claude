module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private theorem eq_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (h_step_41361 : ringHomPrimeSumDef) {f : σ → B} {W : B}
    (F : AuxNs1260 ℤ f W) (π : B →+* R) {δ : B → R} (hδ : AuxNs1965 p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, AuxNs1965 p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, aux_sym_11019, hbf, hpf, -⟩ := h_step_41361 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.ringHomSumDef_5 p π δ b + ∑ i, t i * F.ringHomDef_48 p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (AuxNs1965.aux_sym_39 Finset.univ t (fun _ => 0) _ fun i _ => aux_sym_11019 i)).aux_lem_188
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem aux_lem_14171 : auxDef_11847 := by
  intro h_step_41361 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.aux_sym_3970.injective p
  obtain ⟨δ₀, h_step_16134, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, h_step_26526⟩ := eq_of_ring_hom_prime_lem h_step_41361 (M.aux_sym_9004 f) M.aux_sym_3970.base hδ₀
    (by rwa [M.alg_hom_fld_30]) fun i => algebraMap k R (t i)
  obtain ⟨h_step_43885, h_step_615⟩ := hFE p _ _ _ _ _ _ _ _ M.aux_sym_3970 1 δ hδ
  have aux_sym_398 := hE p 𝒮.dim 𝒮.order 𝒮.aux_sym_10907 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.aux_sym_3970 M.aux_sym_3970
    (.aux_sym_169 _) M.aux_sym_9223 M.aux_sym_9223 1 1 _ _ (M.aux_sym_9004 f) δ₀ (h_step_16134 f) (ϖ f) δ h_step_43885 l.1 l.2
    M.aux_sym_10019 ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [aux_sym_2482.AuxStruct202.aux_eq_lem_13195, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [aux_sym_2482.AuxStruct202.aux_sym_169, RingHom.id_comp]) h_step_615.aux_sym_169
  have hq := hQ δ h_step_43885 hδ h_step_615
  simp only [h_step_26526] at hq aux_sym_398
  simp only [aux_sym_2482.AuxStruct202.aux_sym_169, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.alg_hom_fld_30] at aux_sym_398
  rw [hq, eval_mul, eval_C, mul_assoc, ← aux_sym_398]
  rfl

end aux_sym_5167.aux_sym_6953.AuxNs60
