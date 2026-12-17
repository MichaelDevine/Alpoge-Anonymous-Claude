module
public import Proofs.NumberField.NumberFieldMvpoly8
public import Proofs.NumberField.NumberFieldMvpolyLe4
public import Proofs.NumberField.NumberFieldPlaceMvpoly77
public import Proofs.General.AuxLeLemmas64
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7
public import Proofs.General.AuxLemmas951
public import Proofs.NumberField.NumberFieldDerivationMvpoly40
public import Proofs.NumberField.NumberFieldDerivationMvpoly32
public import Proofs.NumberField.NumberFieldMvpolyMatrix80
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe16
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq27
public import Proofs.NumberField.NumberFieldMvpolyLocalizationEq
public import Proofs.General.AuxLeLemmas54
public import Proofs.MvPolynomial.MvpolyAlgHomLogEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389

private theorem aeval_of_mvpoly_lem_23 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem finrank_log_le_of_intermediate_field_lem_6 {G : ℕ → ℕ} (h_step_48755 : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G)
    (h_step_4500 : aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 G) (h_step_34781 : aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_17734 : Type} [Fintype h_step_17734]
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs3590 ρ) (hD : AuxNs3294.AuxNs4373 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_step_49849 : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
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
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I /
        Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I₀)) (Z.ξ l)))
    (aux_sym_2099 : ¬ aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G (aux_sym_7037.aux_sym_3567 G m)) fun t : T => x t) :
    logHeight z ≤ auxDef_4840 G m * ω.aux_sym_2182 z +
      aux_sym_7037.auxDef_4850 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have aux_sym_6647 : aeval (fun l => w (aux_sym_10735 l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← AuxNs4389.AuxNs5524.alg_hom_aeval_eq_of_number_field_lem Z e (fun l => w (aux_sym_10735 l)) h_step_36913,
        h_step_3592, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff aux_sym_6647
    rw [aeval_of_mvpoly_lem_23, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.aux_sym_4606.aux_le_lem_9187.trans hgm
  have h_step_39204 : ω.g ≤ m := hD.aux_sym_4606.aux_lem_3013.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have h_step_27605 := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at h_step_27605
    have := Finset.card_le_univ T
    omega
  obtain ⟨aux_sym_4818, N, -, hN, h_step_5654, hDN⟩ :=
    AuxNs4389.AuxNs5524.mvpoly_aeval_ne_zero_of_alg_hom_lem_3 T aux_sym_6104 x hx m hm hcard w h_step_41654 hw
  obtain ⟨P, hP, hPe, hPx⟩ := AuxNs4389.AuxNs5524.mvpoly_localization_eq_of_number_field_lem ω.aux_sym_4606 hD.aux_sym_4606 z o T x m hcard hgm aux_sym_10735 h_step_10021
    hxc h_step_15263 w hw0 h_step_9057 Z e ν h_step_3807 h_step_36913 h_step_3931 aux_sym_4818 N hN hDN
  set Φ := AuxNs4389.AuxNs5524.mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o (AuxNs4389.AuxNs5524.mvpolyFinsetDef_14 w) aux_sym_10735 ν with hΦ
  have h_step_2484 : aeval w aux_sym_4818 ≠ 0 := fun h => h_step_5654 (by
    rw [← AuxNs4389.AuxNs5524.aeval_lem_18 x w hw0, h, map_zero])
  have h_step_5868 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 h_step_2484
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at h_step_5868)
  have h_step_53276 : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x aux_sym_4818 ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ h_step_5654)]
  have h_step_19653 : Fintype.card (Fin Z.n → Fin ω.g) ≤ aux_sym_7037.auxDef_9762 m := by
    simpa [Fintype.card_fun] using AuxNs4389.AuxNs5524.aux_le_lem_7467 h_step_39204 hn
  have h_step_40667 := fun l => AuxNs4389.AuxNs5524.finrank_aeval_le_of_intermediate_field_lem h_step_48755 h_step_4500 ω.aux_sym_4606 z T aux_sym_6104 x hx m hm
    hcard aux_sym_10735 hxc w hw0 h_step_41654 hw Z e h_step_36913 I₀ h_step_19653 aux_sym_4818 h_step_5654 P hP hPe hI₀ hP₀ halg aux_sym_2099 l
  obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hD.aux_sym_4606.aeval_ne_zero_lem_14
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have h_step_9784 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine AuxNs4389.AuxNs5524.finrank_le_of_number_field_mvpoly_lem μ hμ0 h_step_34433 _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, h_step_41775, map_zero]
    have h_step_15236 : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := AuxNs3019.AuxNs3294.AuxNs5524.finrank_alg_hom_le_of_number_field_lem_6 h_step_34781 ω hD z o h_step_49849 ho hz T aux_sym_6104 x hx m hm hcard
    hgm aux_sym_10735 h_step_10021 hxc h_step_15263 hcov (AuxNs4389.AuxNs5524.mvpolyFinsetDef_14 w)
    (AuxNs4389.AuxNs5524.eq_of_alg_hom_finset_lem_6 x w h_step_41654)
    (fun s i hi => AuxNs4389.AuxNs5524.mvpoly_aeval_eq_zero_of_finset_lem_2 aux_sym_6104 x w hw0 hw s i hi)
    (AuxNs4389.AuxNs5524.of_number_field_mvpoly_lem_10 z o h_step_49849 x aux_sym_10735 hxc w hw0 Z e h_step_36913 h_step_3592) ν I₀ h_step_53276 aux_sym_2099
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_le_lem_384 F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (aux_sym_7037.auxDef_10692 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((aux_sym_7037.auxDef_10692 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact h_step_40667 l
      _ = (r + 1) * ((aux_sym_7037.auxDef_10692 G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (aux_sym_7037.auxDef_10692 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [aux_sym_7037.auxDef_4850, auxDef_4840] using AuxNs3019.AuxNs3294.AuxNs5524.aux_le_lem_3537
    (R := aux_sym_7037.auxDef_10692 G m) (C := aux_sym_5167.V.aux_sym_7037.auxDef_4561 G (aux_sym_7037.aux_sym_3567 G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.le_of_number_field_lem_72 z)
    (aux_sym_5167.V.AuxNs1561.sum_le_lem_110 z) hsum hθ
    (by simpa only [aux_sym_7037.aux_sym_3567, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end AuxNs3019.AuxNs3294
