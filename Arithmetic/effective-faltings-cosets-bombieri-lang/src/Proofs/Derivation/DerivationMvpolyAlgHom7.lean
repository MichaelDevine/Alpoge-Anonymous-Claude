module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly100
public import Proofs.Derivation.DerivationAlgHomFinsetEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial

theorem aux_lem_10307 : AuxNs3494 := by
  intro aux_sym_6501 aux_sym_8263 SL aux_sym_8464 k _ _ r ι ρ hρ ω G aux_sym_2720 aux_sym_446 E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he aux_sym_6910 h_step_54970
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, h_step_11317, h_step_28426, hn, h_step_55909, hψ⟩ := aux_sym_6501 k r ι ρ hρ ω G aux_sym_446 E C K o ξ hξ hK hC p lam aux_sym_6910
  obtain ⟨P, hP⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, h_step_29585⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_55909.2.2
    ⟨h_step_11317, h_step_55909.1, by rw [h_step_55909.2.1]; exact one_ne_zero⟩
  obtain ⟨h_step_25589, β, hβ, h_step_6508⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ
    ((n • @id (G.AuxStruct13 K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.AuxStruct13 C) ψ) : G.AuxStruct13 K) : ω.AuxStruct13 K)
  have h_step_35105 : ∀ a (D : Derivation k K K), ω.aux_sym_42 a h_step_25589 β D =
      n • ω.aux_sym_42 a o ξ D - ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) D := by
    intro a D
    rw [← G.aux_lem_11449 hρ a D h_step_6508 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.aux_lem_11449 hρ a D hP hξ]
    exact congrArg _ (G.aux_lem_11449 hρ a D (G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k C K) h_step_29585)
      (AuxNs1690.of_alg_hom_lem_196 (IsScalarTower.toAlgHom k C K) h_step_55909))
  have h_step_10584 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.aux_sym_42 a h_step_25589 β D = 0 := by
    intro D i
    have hB : ∀ a, ω.aux_sym_42 a h_step_25589 β D =
        n • ω.aux_sym_42 a o ξ D - ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) D := fun a =>
      h_step_35105 a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.aux_sym_42 a h_step_25589 β D = n • ∑ a, lam i a • ω.aux_sym_42 a o ξ D -
        ∑ a, lam i a • ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨aux_sym_10237, aux_sym_5144, h_step_32025⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := C) hK
    obtain ⟨Dc, AuxStruct54, v, h_step_21322, hD⟩ := AuxNs3494.derivation_alg_hom_eq_lem_4 h_step_32025 D
    have h_step_7003 : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.aux_sym_42 a o' z D =
        ∑ j, D (algebraMap C K (aux_sym_5144 j)) * ∑ a, lam i a • ω.aux_sym_42 a o' z (AuxStruct54 j) +
          ∑ a, lam i a • ω.aux_sym_42 a o' z v := by
      intro z o'
      have aux_sym_8385 : ∀ a, ω.aux_sym_42 a o' z D =
          ∑ j, D (algebraMap C K (aux_sym_5144 j)) * ω.aux_sym_42 a o' z (AuxStruct54 j) + ω.aux_sym_42 a o' z v := by
        intro a
        simp only [AuxNs3590.aux_sym_42]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [aux_sym_8385, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_step_30256 : ∑ a, lam i a • ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [AuxNs3590.aux_sym_42, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_step_7003, h_step_7003, h_step_30256, aux_sym_6910 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← AuxNs3494.alg_hom_sum_eq_lem ω lam h_step_11317 h_step_28426 (Dc j) (AuxStruct54 j) (h_step_21322 j) i, hψ (AuxStruct54 j) (Dc j) (h_step_21322 j) i,
      mul_smul_comm]
  have h_step_18296 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.aux_sym_42 a h_step_25589 β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, aux_sym_6589⟩ := h_step_54970 j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := h_step_35105 a (((n : K)⁻¹ • v).restrictScalars k)
    have aux_sym_9897 : ∀ (z : Fin (r + 1) → K) o', ω.aux_sym_42 a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.aux_sym_42 a o' z v := by
      intro z o'
      simp only [AuxNs3590.aux_sym_42, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h_step_43690 : ω.aux_sym_42 a h_step_11317 (fun l => algebraMap C K (h_step_28426 l)) v = 0 := by
      simp only [AuxNs3590.aux_sym_42, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have aux_sym_1930 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [aux_sym_9897, aux_sym_9897, h_step_43690, aux_sym_6589 a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, h_step_41578, ζ, hζ, h_step_21185, hcov⟩ := aux_sym_8464 k r ι ρ hρ ω G E K o ξ (P : G.AuxStruct13 K) hξ hP hK
  obtain ⟨q, hq, aux_sym_8119⟩ := SL k r ι ρ hρ ω G aux_sym_2720 E K K₀ m p e lam he h_step_25589 β hβ h_step_10584 h_step_18296 h_step_41578 ζ hζ h_step_21185
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.auxDef_5983 h_step_41578 (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X h_step_41578 - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.aux_sym_42 a h_step_41578 (x j) D = ω.aux_sym_42 a o ξ D := by
    intro j D hDE a
    obtain ⟨h_step_2333, aux_sym_7479, aux_sym_3988, h_step_17762⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ (s j : ω.AuxStruct13 E)
    rw [← G.aux_lem_11449 hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.aux_lem_11449 hρ a D hP hξ,
      G.aux_lem_11449 hρ a D (G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k E K) h_step_17762)
      (AuxNs1690.of_alg_hom_lem_196 (IsScalarTower.toAlgHom k E K) aux_sym_3988)]
    have h0 : ω.aux_sym_42 a h_step_2333 (fun l => (IsScalarTower.toAlgHom k E K) (aux_sym_7479 l)) D = 0 := by
      simp only [AuxNs3590.aux_sym_42, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.auxDef_5983 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.aux_sym_42 a o' y D') = nn • ∑ a, lam i a • ω.aux_sym_42 a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        AuxNs5239 ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have aux_sym_398 : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      AuxNs3494.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨h_step_39265, η, hη, h_step_16440, h_step_15859⟩ := aux_sym_8119 (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [aux_sym_398, (hx j).2.1 q' h, map_zero])
      (by rw [aux_sym_398]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.aux_sym_42 a h_step_41578 (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← aux_sym_6910 v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, h_step_32752, h_step_11107⟩ := AuxNs3494.derivation_alg_hom_lt_lem hρ G aux_sym_2720 aux_sym_8263 hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => h_step_16440 O h1 h2 (by rwa [aux_sym_398])) h_step_15859
    refine ⟨nn, o', y, hnn, hy, fun D D' h_step_39735 i => ?_, h_step_11107⟩
    rw [h_step_32752 D D' h_step_39735 i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy h_step_32752 h_step_11107 using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, h_step_32752 j⟩, fun O hE h_step_28739 => ?_⟩
  obtain ⟨j, h_step_30374, h_step_54392⟩ := hint O hE h_step_28739
  exact ⟨j, h_step_11107 j O hE h_step_30374 h_step_54392⟩

end AuxNs3019.AuxNs3294
