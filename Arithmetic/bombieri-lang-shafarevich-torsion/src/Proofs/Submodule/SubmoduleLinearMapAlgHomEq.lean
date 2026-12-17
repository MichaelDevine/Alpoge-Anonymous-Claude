module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

private theorem sum_eq_of_linear_map_lem {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, linearMapDef_110 B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linearMapDef_110, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem aux_lem_17875 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : AuxNs4083 R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : AuxNs4935 F B) (i : Fin g) : IsUnit (π.aux_sym_257 i) := by
  unfold AuxNs4935.aux_sym_257 auxDef_9852
  split_ifs
  exacts [isUnit_one, π.fld_1266]

theorem aux_lem_23730 : auxDef_6955 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_52168 h_step_33362 hμ
  classical
  obtain ⟨-, -, -, h_step_206, h_step_52772, -, -⟩ := h_step_33362
  obtain ⟨s, hs⟩ := π.sum_fld_4
  have h_step_6366 : ∀ z, z ∈ 𝒟.aux_decl_58 (F.order + 2) ↔
      z ∈ LinearMap.range (auxDef_11666 F B T (F.order + 2)) := fun z => by
    rw [← (h_step_52168.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.aux_sym_7565 c) ↔ _
    simp only [h_step_52772, h_step_206]
  have h_step_39156 : ∀ ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord,
      ω ∈ 𝒟.aux_sym_4531 ↔ ∀ i, ω i ∈ LinearMap.range (auxDef_11666 F B T (F.order + 2)) := fun ω => by
    simp [aux_sym_2482.aux_sym_4531, Submodule.mem_pi, h_step_6366]
  have h_step_19501 := (hF B K _ _ g F.coord π.fld_1200 π.injective).2.2.1 π.base
  have aux_sym_4336 : ∀ (ω : 𝒟.aux_sym_4531) j l t, auxDef_11666 F B T _ t =
      algebraMap B T (π.aux_sym_257 j) • (ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) j →
      μ.form (π.base, j, l) ω = linearMapDef_110 B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [AuxNs4935.aux_decl_4]
      · intro i _ hij
        simp [AuxNs4935.aux_decl_4, h_step_19501, hij]
      · simp
  let c : Fin g → T := fun j => ((((aux_lem_17875 π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.aux_sym_257 j) = 1 := fun j =>
    ((aux_lem_17875 π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] aux_sym_2433 B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] aux_sym_2624 B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ auxDef_11666 F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.aux_sym_4531 := fun j t => (h_step_39156 _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.fld_1262) × Fin g × F.AuxNs781 → 𝒟.aux_sym_4531 := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, auxDef_11666 F B T _ t =
      algebraMap B T (π.aux_sym_257 j) • (η : Fin g → T ⊗[B] aux_sym_2624 B F.coord) j := fun j =>
    (h_step_39156 _).1 (𝒟.aux_sym_4531.smul_mem (algebraMap B T (π.aux_sym_257 j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] aux_sym_2624 B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, aux_sym_4336 η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← sum_eq_of_linear_map_lem _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end aux_sym_5167.aux_sym_6953.AuxNs1443
