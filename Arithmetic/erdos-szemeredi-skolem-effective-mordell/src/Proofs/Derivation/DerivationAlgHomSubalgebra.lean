module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def auxDef_1304 (p : ℕ) (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem of_alg_hom_prime_lem_3 [hp : Fact p.Prime] [CharP K p] (h_step_49203 : derivationPrimeDef_5)
    (𝒟 : aux_sym_2482 g n n' ι B S R K) {ε : R} {δ' : S → K}
    (aux_sym_5513 : AuxNs1965 p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    AuxNs1965 p 𝒟.red 0 (auxDef_1304 p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := h_step_49203 p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [auxDef_1304, map_add, aux_sym_5513.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have aux_sym_5406 : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [auxDef_1304, map_mul, aux_sym_5513.map_mul, map_add, Derivation.leibniz, aux_sym_5406,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem alg_hom_eq_zero_lem_14 (𝒟 : aux_sym_2482 g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (aux_sym_5513 : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : auxDef_1304 p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [auxDef_1304, 𝒟.aux_sym_6228, aux_sym_5513]

private theorem aux_mem_lem_2570 (𝒟 : aux_sym_2482 g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (aux_sym_5513 : 𝒟.AuxNs1031 p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (aux_sym_6589 : v ∈ 𝒟.aux_sym_4269 c) : 𝒟.pole c ^ n' * auxDef_1304 p 𝒟 ε δ' b v ∈ 𝒟.aux_sym_7565 c := by
  have hx := 𝒟.aux_sym_9511 c v aux_sym_6589
  rw [auxDef_1304, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.aux_sym_622 c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.fld_2992 b c _ hx)))
    (𝒟.aux_mem_lem_2242 b c (aux_sym_5513.fld_1015 c v aux_sym_6589))

theorem aux_lem_29302 : auxDef_3526 := by
  intro h_step_49203 aux_sym_4200 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' aux_sym_5513
  choose γ hγ h_step_35907 using fun b => aux_sym_4200 p g n n' ι B S R K K 𝒟 𝒟.red
    (auxDef_1304 p 𝒟 ε δ' b) (of_alg_hom_prime_lem_3 h_step_49203 𝒟 aux_sym_5513.alg_hom_fld_31 b)
    (alg_hom_eq_zero_lem_14 𝒟 aux_sym_5513.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.aux_decl_58 n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [h_step_35907 b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.aux_sym_9511 c _ (huv i).1) p)
      (aux_mem_lem_2570 𝒟 aux_sym_5513 b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', aux_sym_5513, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.fld_181]

end aux_sym_5167.aux_sym_6953.AuxNs60
