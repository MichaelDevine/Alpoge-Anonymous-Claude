module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open aux_sym_2482

variable {p g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

private theorem eq_of_derivation_prime_lem_2 [Fact p.Prime] [CharP K' p] (D : Derivation R' K' K')
    (x y : K') : D (x ^ p * y) = x ^ p * D y := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K',
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero, smul_eq_mul]

private theorem alg_hom_eq_of_derivation_lem_19 (D : Derivation R' K' K') (r : R') (x : K') :
    D (algebraMap R' K' r * x) = algebraMap R' K' r * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private theorem sum_eq_lem_614 {α β T : Type} [CommRing T] [Fintype α] [Fintype β]
    (f : α → T) (x : β → T) (q : α → β → T) :
    ∑ i, f i * ∑ a, x a * q i a = ∑ a, x a * ∑ i, f i * q i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {𝒟 : aux_sym_2482 g n n' ι B S R K} {h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K'}

private theorem alg_hom_sum_of_prime_lem_2 [Fact p.Prime] [CharP K' p] (φ : 𝒟.AuxStruct202 h_step_43268) (c : Fin g)
    (z : K) : h_step_43268.field c (φ.onFun z) ^ p =
      ∑ a, algebraMap R' K' (φ.matrix c a) ^ p * φ.onFun (𝒟.field a z) ^ p := by
  rw [φ.sum_fld_2, sum_pow_char]
  simp [Algebra.smul_def, mul_pow]

private theorem eq_zero_of_sum_lem_5 [Fact p.Prime] [CharP K' p] (𝒟 : aux_sym_2482 g n n' ι B S R K)
    (ρ : S →+* K') (X : Fin g → K') (hX : ∀ v, ∑ a, ρ (𝒟.derivation_fld a v) ^ p * X a = 0)
    (a : Fin g) : X a = 0 := by
  obtain ⟨m, u, v, -, hd⟩ := 𝒟.dual 𝒟.origin a
  have key : X a = ∑ i, ρ (u i) ^ p * ∑ b, ρ (𝒟.derivation_fld b (v i)) ^ p * X b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← mul_pow, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← sum_pow_char, ← map_sum, hd]
    simp [apply_ite ρ, ite_pow, (Fact.out : p.Prime).ne_zero]
  rw [key]
  simp [hX]

theorem aux_lem_19026 : auxDef_13376 := by
  intro h_step_42701 p _ g n n' ι B S R K B' S' R' K' I _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒟 h_step_43268 φ ε δ ϖ ε' δ'
    h_step_43885 t w hϖ hφ hε hδ a
  choose h_step_34975 hlift aux_sym_4336 using hϖ
  obtain ⟨η, hη, h_step_46245, h_step_29019, h_step_40386⟩ := hφ
  let h : S → K' := fun v =>
    algebraMap R' K' w * η v - ∑ i, algebraMap R' K' (t i) * φ.onFun (h_step_34975 i v)
  have h_step_31635 : AuxNs1965 p (φ.onFun.comp 𝒟.red) 0 h := by
    have := (hη.aux_lem_188 (algebraMap R' K' w)).aux_sym_60 (AuxNs1965.aux_sym_39 Finset.univ
      (fun i => algebraMap R' K' (t i)) _ _ fun i _ => (hlift i).alg_hom_fld_31.map φ.onFun)
    convert this using 1
    simp only [φ.alg_hom_fld_15, ← map_mul, ← map_sum, hε, sub_self]
  have hB : ∀ b, h (algebraMap B S b) = 0 := fun b => by
    simp only [h, h_step_46245, (hlift _).map_algebraMap, φ.alg_hom_fld_15, ← map_mul, ← map_sum,
      hδ, sub_self]
  obtain ⟨γ, aux_sym_4200, h_step_36023⟩ := h_step_42701 p g n n' ι B S R K K' 𝒟 (φ.onFun.comp 𝒟.red) h h_step_31635 hB
  have hγ : γ a ∈ h_step_43268.aux_decl_58 n := fun c => by
    obtain ⟨m, u, v, huv, hd⟩ := 𝒟.dual c a
    rw [h_step_36023 a m u v hd, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem (pow_mem (φ.fld_2804 c _ (𝒟.aux_sym_9511 c _ (huv i).1)) p) ?_
    simp only [h, mul_sub, Finset.mul_sum, mul_left_comm (h_step_43268.pole c ^ n)]
    refine sub_mem (mul_mem (algebraMap_mem _ _) (h_step_29019 c _ (huv i).2))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (algebraMap_mem _ _) ?_)
    rw [← φ.fld_1696, ← map_pow, ← map_mul]
    exact φ.fld_2804 c _ ((hlift j).fld_1015 c _ (huv i).2)
  have hx : ∀ v a', φ.onFun.comp 𝒟.red (𝒟.derivation_fld a' v) = φ.onFun (𝒟.field a' (𝒟.red v)) :=
    fun v a' => by rw [RingHom.comp_apply, 𝒟.fld_181]
  have hε' : ∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.aux_sym_9295 (ε i)) =
      algebraMap R' K' w * algebraMap R' K' ε' := by
    simp only [← map_mul, ← map_sum, hε]
  have key : ∀ v b, ∑ a', φ.onFun.comp 𝒟.red (𝒟.derivation_fld a' v) ^ p *
      (algebraMap R' K' w * ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (h_step_43885 c : Fin g → K') b -
        ∑ i, algebraMap R' K' (t i) *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        h_step_43268.field b (γ a')) = 0 := by
    intro v b
    simp only [hx]
    have e1 : h_step_43268.field b (h v) = algebraMap R' K' w * h_step_43268.field b (η v) -
        ∑ i, algebraMap R' K' (t i) * h_step_43268.field b (φ.onFun (h_step_34975 i v)) := by
      simp only [h, map_sub, map_sum, alg_hom_eq_of_derivation_lem_19]
    have e2 : h_step_43268.field b (h v) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p * h_step_43268.field b (γ a') := by
      rw [aux_sym_4200 v, map_sum]
      simp only [eq_of_derivation_prime_lem_2, hx]
    have aux_sym_7858 : ∀ i, h_step_43268.field b (φ.onFun (h_step_34975 i v)) + algebraMap R' K' (φ.aux_sym_9295 (ε i)) *
        φ.onFun (𝒟.red v) ^ (p - 1) * h_step_43268.field b (φ.onFun (𝒟.red v)) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) := by
      intro i
      rw [φ.sum_fld_2, φ.sum_fld_2]
      simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := congrArg φ.onFun (aux_sym_4336 i v d)
      simp only [map_add, map_mul, map_pow, map_sum, φ.alg_hom_fld_15] at this
      simp only [mul_left_comm _ (algebraMap R' K' (φ.matrix b d)), ← Finset.mul_sum]
      linear_combination algebraMap R' K' (φ.matrix b d) * this
    have h_step_25258 : ∑ i, algebraMap R' K' (t i) * h_step_43268.field b (φ.onFun (h_step_34975 i v)) =
        ∑ i, algebraMap R' K' (t i) * ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        (∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.aux_sym_9295 (ε i))) *
          (φ.onFun (𝒟.red v) ^ (p - 1) * h_step_43268.field b (φ.onFun (𝒟.red v))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← aux_sym_7858 i]; ring
    have aux_sym_755 : ∑ c, h_step_43268.field c (φ.onFun (𝒟.red v)) ^ p * (h_step_43885 c : Fin g → K') b =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (h_step_43885 c : Fin g → K') b := by
      simp only [alg_hom_sum_of_prime_lem_2, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have aux_sym_6595 := sum_eq_lem_614 (fun i => algebraMap R' K' (t i))
      (fun a' => φ.onFun (𝒟.field a' (𝒟.red v)) ^ p)
      fun i a' => ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (algebraMap R' K' w),
      ← Finset.mul_sum]
    linear_combination aux_sym_6595 + e2 - e1 + h_step_25258 - (φ.onFun (𝒟.red v) ^ (p - 1) *
      h_step_43268.field b (φ.onFun (𝒟.red v))) * hε' - algebraMap R' K' w * h_step_40386 v b -
      algebraMap R' K' w * aux_sym_755
  refine ⟨⟨γ a, hγ⟩, ?_⟩
  ext b
  have hX := eq_zero_of_sum_lem_5 𝒟 _ _ (key · b) a
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, map_pow,
    Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
    AuxStruct202.push, SetLike.mk_smul_mk, linearMapDef_2, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, Pi.add_apply]
  linear_combination hX

end aux_sym_5167.aux_sym_6953.AuxNs60
