module
public import Proofs.NumberField.NumberFieldDerivationMvpoly39
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEqZero4
public import Proofs.NumberField.NumberFieldKaehlerMvpoly6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389

theorem AuxNs3590.alg_hom_of_intermediate_field_number_field_lem (h_step_52251 : derivationSumDef_7)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ) (hω : ω.aux_sym_223)
    (hD : AuxNs4389.AuxNs4373 g θ _ ω.aux_sym_4606)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_step_49849 : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (m : ℕ)
    (hm : ∀ i ∉ T, aux_sym_5167.V.aux_sym_7037.aux_sym_388 m (aux_sym_6104 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (hxc : ∀ l, x (aux_sym_10735 l) = z l) (h_step_15263 : x h_step_10021 = algebraMap k F θ)
    (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021))
    (Z : AuxNs455 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_step_3807 : Z.o = o) (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l)))
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (aux_sym_7037.auxDef_9762 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I / Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.AuxNs5216 fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have aux_sym_5944 : ω.auxDef_5983 Z.o Z.ξ := ⟨by rw [h_step_3807]; exact hΛ, Z.one, h_step_3592⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.aux_sym_177 ω.aux_sym_4606 I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, aux_sym_5181, h_step_38659⟩ :=
    derivation_matrix_ne_zero_of_intermediate_field_lem_3 (ω := ω.aux_sym_4606) (Z := Z) h_step_52251 (ω.eq_of_derivation_lem_99 hω Z aux_sym_5944) I₀ hI₀ hnot'
  have aux_sym_4336 := alg_hom_eq_of_number_field_mvpoly_lem_3 ω.aux_sym_4606 o Z T w aux_sym_10735 e h_step_3807 h_step_36913 ν h_step_3931
  have hf₀ : matrixDetDef_3 ω.aux_sym_4606 o w aux_sym_10735 ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [alg_hom_eq_of_number_field_mvpoly_lem ω.aux_sym_4606 o Z T w aux_sym_10735 e h_step_3807 h_step_36913 ν h_step_3931, h, map_zero, map_zero]
  have h₀ := ne_zero_of_number_field_mvpoly_lem ω.aux_sym_4606 hD o T aux_sym_6104 x hx m hm hcard hgm aux_sym_10735 h_step_10021 h_step_15263 w hw0
    h_step_41654 hw h_step_9057 hnew ν I₀ hf₀
  have h_step_28292 := fun I => alg_hom_eq_of_number_field_mvpoly_lem_4 ω.aux_sym_4606 o Z T w aux_sym_10735 e h_step_3807 h_step_36913 ν h_step_3931 I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (auxDef_1660 ω.aux_sym_4606 o w aux_sym_10735 ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.aux_sym_177 ω.aux_sym_4606 I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (auxDef_1660 ω.aux_sym_4606 o w aux_sym_10735 ν I₀ (R i))) := by
      ext i j
      exact h_step_3931 _ _ _ (h_step_28292 _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := mvpoly_matrix_ne_zero_of_number_field_lem ω.aux_sym_4606 hD o T aux_sym_6104 x hx m hm hcard hgm aux_sym_10735 h_step_10021
    h_step_15263 w hw0 h_step_41654 hw h_step_9057 hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, h_step_24890, hcU, hV, h_step_3948, h_step_38647⟩ :=
    derivation_mvpoly_eq_zero_of_number_field_lem_3 ω.aux_sym_4606 o Z T aux_sym_6104 x hx w hw0 h_step_41654 hw aux_sym_10735 e ν h_step_3931 I₀ aux_sym_4336 h_step_28292 h₀ R C aux_sym_5181 hμ
  obtain ⟨hcomm, hconst⟩ := h_step_38659 P V h_step_3948 h_step_38647
  have h_step_36023 := mvpoly_sum_of_number_field_lem Z T w aux_sym_10735 e h_step_36913 h_step_10021 hcov x h_step_41654 h_step_9057 V h_step_24890 hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, h_step_24890 j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, h_step_24890 j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := mvpoly_sum_lem_3 h_step_24890 h_step_36023
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, h_step_6692, h_step_20037⟩ := mvpoly_alg_hom_eq_of_derivation_lem_2 U hUc ε
  have h_step_7095 : ∀ i j, ∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (auxDef_1660 ω.aux_sym_4606 o w aux_sym_10735 ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (h_step_28292 _), h_step_3948, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, h_step_24890 j t * aux_sym_7259 ω.aux_sym_4606 o w aux_sym_10735 (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← alg_hom_sum_eq_of_number_field_lem_3 ω.aux_sym_4606 o Z T w aux_sym_10735 e h_step_3807 h_step_36913 (V j) (h_step_24890 j) (hV j), h_step_38647]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, h_step_24890 i t * MvPowerSeries.pderiv t (∑ t', h_step_24890 j t' * aux_sym_7259 ω.aux_sym_4606 o w aux_sym_10735 a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (alg_hom_sum_eq_of_number_field_lem_3 ω.aux_sym_4606 o Z T w aux_sym_10735 e h_step_3807 h_step_36913 (V j) (h_step_24890 j) (hV j) a), hconst,
      map_zero, map_zero]
  have h_step_779 : ∀ i, aeval (fun l => w (aux_sym_10735 l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (aux_sym_10735 l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← h_step_3592 i, h2]
    simp only [h_step_36913]
  have hwo : w (aux_sym_10735 o) = 1 := by
    apply hinj
    rw [map_one, ← h_step_36913, ← h_step_3807, Z.one, map_one]
  exact ω.alg_hom_of_mvpoly_matrix_lem z o h_step_49849 hΛ T aux_sym_6104 x hx aux_sym_10735 h_step_10021 hxc hcov w hw0 h_step_41654 hw h_step_9057 hwo h_step_779 hd (C.trans ν)
    h_step_24890 hcU Φ (fun f => h_step_6692 f) (fun j f => by rw [h_step_20037, hU])
    (fun i => auxDef_1660 ω.aux_sym_4606 o w aux_sym_10735 ν I₀ (R i))
    (fun i => aux_lem_8420 ω.aux_sym_4606 o hx hw0 h_step_41654 hw aux_sym_10735 ν I₀ (R i) h₀) h_step_7095 hμ P hP hκ

end AuxNs3019.AuxNs3294
