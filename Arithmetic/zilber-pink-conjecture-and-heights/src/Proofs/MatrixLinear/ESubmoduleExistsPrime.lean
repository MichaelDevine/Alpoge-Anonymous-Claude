import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.PolynomialRings.ArtinGaloisNs896MatrixAbsMatrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.E
open Pointwise
theorem submodule_exists_of_prime_lem (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), PureShimuraBounds.ArtinGaloisNs2270.primeDef_254 n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have cont_mem_lem_4 : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have polynomial_rings_le_lem_1280 : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using cont_mem_lem_4 _ (G₂.mul_mem h h')
  have coreArithmeticDef_2748 : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using cont_mem_lem_4 _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, polynomial_rings_le_lem_1280 _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (polynomial_rings_le_lem_1280 g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, mvpolyPolySumDef_62⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have val_iff_lem_160 : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => mvpolyPolySumDef_62 _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, cont_mem_lem_4 _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, cont_mem_lem_4 _ y.out.2⟩ - ⟨_, cont_mem_lem_4 _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, cont_mem_lem_4 _ y.out.2⟩ - ⟨_, cont_mem_lem_4 _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, coreArithmeticDef_2748 g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (cont_mem_lem_4 g h) (map_one ϱ ▸ cont_mem_lem_4 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using val_iff_lem_160 g h)) _ (polynomial_rings_le_lem_1280 g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (val_iff_lem_160 g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end PureShimura.E
namespace PureShimura.ArtinGaloisNs896
open Matrix NumberField Module
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 CoreArithmeticNs3798 PolynomialRingsNs8 MatrixLinearNs932)
theorem card_exists_of_prime_lem_2 (hN : IsAbelianHeightsExistsPred2) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), PureShimuraBounds.ArtinGaloisNs2270.primeDef_124 κ l d s c := by
  have h_step_hyp_44056 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.submodule_exists_of_prime_lem (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_le_hyp_8874 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_lt_hyp_468 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_le_hyp_10708 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_le_hyp_8874
  have h_step_hyp_1538 : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_le_hyp_10708) (matrix_norm_le_lem_22 a b))
  let h_matrix_hyp_30 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_step_hyp_1538 g a b⟩ : ℤ_[l])
  have h_diff_hyp : ∀ g, (h_matrix_hyp_30 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let h_matrix_hyp_60 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := h_matrix_hyp_30
      map_one' := hinj (by
        show (h_matrix_hyp_30 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_diff_hyp, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (h_matrix_hyp_30 (g * h)).map _ = (h_matrix_hyp_30 g * h_matrix_hyp_30 h).map _
        rw [h_diff_hyp, map_mul, Matrix.map_mul, h_diff_hyp, h_diff_hyp]) }
  have IsConvexMeasureExistsPred82 : ∀ g, (h_matrix_hyp_60 g).map PadicInt.Coe.ringHom = ϱ g := h_diff_hyp
  let h_step_hyp_29182 : G →* _ := (matrixCardDef κ (s * d) ℤ_[l]).comp h_matrix_hyp_60
  let h_step_hyp_48196 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp h_step_hyp_29182
  have h_step_hyp_26342 : ∀ g, (h_step_hyp_29182 g).map PadicInt.Coe.ringHom = matrixCardDef κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (matrixCardDef κ (s * d) ℤ_[l] (h_matrix_hyp_60 g)).map _ = _
    rw [polynomial_rings_eq_of_matrix_lem_178, IsConvexMeasureExistsPred82]
  have h_mem_hyp_3336 : ∀ g, h_step_hyp_48196 g = (matrixCardDef κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (h_step_hyp_29182 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_step_hyp_26342, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_step_hyp_48196 g ∈ Algebra.adjoin ℂ {h_step_hyp_48196 g ^ m} := by
    intro g m hm
    rw [h_mem_hyp_3336]
    refine h_step_hyp_44056 _ l i _ (norm_le_of_matrix_prime_lem_10 _ (by positivity) h_le_hyp_10708 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((matrixCardDef κ (s * d) ℚ_[l]).comp ϱ)
  have h_eq_hyp_7032 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = matrixSumMatrixDef_38 W (h_step_hyp_48196 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := mvpoly_poly_matrix_eq_lem_16 (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_mem_hyp_3336, polynomial_rings_eq_of_matrix_lem_178]
    refine h1.trans ?_
    simp only [matrixSumMatrixDef_38]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [matrixCardDef]
  have IsPolyCoeffNatDegLePred6 : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have card_le_lem_1152 : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_le_hyp_2188⟩ := h_eq_hyp_7032 _ (IsPolyCoeffNatDegLePred6 S)
      have hFg : matrixSumMatrixDef_38 WF (h_step_hyp_48196 g) ≠ 0 := by
        rw [← h_le_hyp_2188, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, prop_fld_854, -, -, h_le_hyp_9180⟩ := polynomial_rings_prop_of_matrix_lem_2 hc h_step_hyp_29182 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_step_hyp_28792 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at prop_fld_854
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨CoreArithmeticNs300, h_le_hyp_7042⟩ := h_eq_hyp_7032 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, matrixSumMatrixDef_38 CoreArithmeticNs300 (h_step_hyp_48196 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := polynomial_rings_eq_zero_of_matrix_lem h_step_hyp_48196 hadj CoreArithmeticNs300 N h_step_hyp_28792 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← h_le_hyp_7042] at this
        exact hg' this
      obtain ⟨h, hh, coeff_ne_zero_of_val_lem⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | h_mem_hyp_1524
      · rwa [h_le_hyp_7042]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_le_hyp_2188]
          exact h_le_hyp_9180 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' h_mem_hyp_1524
  obtain ⟨subsetLogPrice, hgs⟩ := card_le_lem_1152 Finset.univ
  obtain ⟨WF, h_le_hyp_2188⟩ := h_eq_hyp_7032 _ (IsPolyCoeffNatDegLePred6 Finset.univ)
  haveI := hG₂
  have h_le_hyp_11646 : ∃ h₀ ∈ G₂, matrixSumMatrixDef_38 WF (h_step_hyp_48196 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := polynomial_rings_eq_zero_of_matrix_lem h_step_hyp_48196 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * subsetLogPrice)
    rw [mul_inv_cancel_left, ← h_le_hyp_2188, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := polynomial_rings_prop_of_matrix_lem_2 hc h_step_hyp_29182 i WF G₂ g₀ hG₂ h_le_hyp_11646
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_step_hyp_47216
    apply h5 g hg
    intro P Q'
    have h_step_hyp_47996 := norm_le_of_matrix_prime_lem_10 (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_le_hyp_8874)
      (ϱ g) (fun a b => (h_step_hyp_47216 a b).le) P Q'
    have hcoe : (((h_step_hyp_29182 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (matrixCardDef κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_step_hyp_26342]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((h_step_hyp_29182 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact h_step_hyp_47996
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_le_hyp_2188]
      exact core_arithmetic_eq_lem_23628 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end PureShimura.ArtinGaloisNs896
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open MvPolynomial (eval)
theorem artin_galois_eq_lem_8888 {c : ℕ} (h : PureShimuraBounds.ArtinGaloisNs2270.primeDef_12 c) (h_step_hyp_24102 : IsDiscrFinrankEqPred) : ∀ (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (A : Subgroup (IsPolynomialRingsEqPred380 k)) (τ : IsPolynomialRingsEqPred380 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → CoreArithmeticNs112 A → ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k) → SchemesCurvesNs752 r A → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p), ∃ g ∈ A, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n abelianHeightsDef_526 ⟨k', _, o⟩ u u' => by
  have := sum_exists_of_lin_indep_lem k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (IsPolynomialRingsEqPred380 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, linear_recurrence_le_lem_58 le_sup_left m⟩, o _ (linear_recurrence_le_lem_58 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) abelianHeightsDef_526
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (h_step_hyp_24102 k).1] using f⟩
theorem MvpolyPolyStruct110 (ne : PureShimuraBounds.ArtinGaloisNs2270.IsCoreArithmeticEqPred1666) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.LinearRecurrenceNs6} {k y} (R : ArtinGaloisNs2828 C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (IsPolynomialRingsEqPred380 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, MatrixLinearNs120 D ε → ∀ τ ∈ K R (l ^ 2), matrixDef_726 i ε (R.ϱ l τ) ≤ matrixDef_726 i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (h_step_hyp_59162 D).2
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := card_exists_of_prime_lem_2 mvpoly_poly_eq_lem_1152 (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := PureShimuraBounds.ArtinGaloisNs2270.card_le_lem_650 a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm primeDef_258 => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), matrixDef_726 i ε (R.ϱ l τ) ≤ matrixDef_726 i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := linear_recurrence_exists_lem_104 (S := K R (l ^ 2)) (fun τ => matrixDef_726 i ε (R.ϱ l τ)) (fun _ => poly_card_ncard_le_lem _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero primeDef_258 τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (linear_recurrence_eq_lem_260 i mvpoly_poly_eq_lem_1152 log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨primeDef_258⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, polynomial_rings_le_lem_1056, e0, polynomial_rings_exists_lem_148, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => prime_norm_iff_lem_2 (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨witt_subspace_eq_lem_336 _ _, g (s.equivFin.symm j), core_arithmetic_exists_lem_182 _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, polynomial_rings_exists_lem_148 _ b.1 fun u v => (prime_norm_iff_lem_2 b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ polynomial_rings_le_lem_1056
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (matrix_linear_ne_zero_lem_334 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end PureShimura.ArtinGaloisNs896.B
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {S : WittSubspaceNs1120}
theorem log_le_of_finrank_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {D : PolynomialRingsNs280} (x : ∃ c ≤ submoduleAbsDef_18, ∃ n ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_176 S D c n) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, ∀ {y k η} (R : ArtinGaloisNs2828 (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).ArtinGaloisNs846 k y →
    (S.C D).PolynomialRingsNs56 k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, SchemesCurvesNs752 r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun {y k η} R N X a b MatrixLinearNs996 p q => ?_⟩
  obtain ⟨r, abelianHeightsDef_526, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_zmod_exists_lem_12 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos abelianHeightsDef_526 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (prime_iff_lem_24 (pow_pos MatrixLinearNs996 j) m).2 (h _ q O σ γ (pow_pos MatrixLinearNs996 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, MatrixLinearNs996.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (linear_recurrence_iff_lem_16.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine abs_le_lem_986 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (card_ne_zero_lem_44 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd MatrixLinearNs996 N.prod_primeFactors_dvd) _)
theorem polynomial_rings_le_lem_1454 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {a a' n n' b b' c : ℕ} (_ : a ≤ PureShimuraBounds.A 9 submoduleAbsDef_18) (_ : a' ≤ PureShimuraBounds.A 9 submoduleAbsDef_18) (_ : n ≤ PureShimuraBounds.A 9 submoduleAbsDef_18) (_ : n' ≤ PureShimuraBounds.A 9 submoduleAbsDef_18)
    (_ : b ≤ PureShimuraBounds.A 9 submoduleAbsDef_18) (_ : b' ≤ PureShimuraBounds.A 9 submoduleAbsDef_18) (_ : c ≤ submoduleAbsDef_18) : ∃ e ≤ PureShimuraBounds.A 29 submoduleAbsDef_18, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => card_ne_zero_lem_44 (abs_le_lem_986 x (abs_le_lem_986 x (linear_recurrence_le_lem_46 x (I.trans (linear_recurrence_le_lem_46 x (linear_recurrence_le_lem_88 x a') (linear_recurrence_le_lem_46 x (linear_recurrence_le_lem_88 x a)
    (linear_recurrence_le_lem_46 x (card_ne_zero_lem_44 N n) (card_ne_zero_lem_44 N n'))))) d) (abs_le_lem_986 x s (abs_le_lem_986 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem matrix_linear_exists_lem_24 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (mvpoly_poly_deriv_eq_lem_24 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.primeDef_12 c) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (ne : PureShimuraBounds.ArtinGaloisNs2270.IsCoreArithmeticEqPred1666) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) {D D' : PolynomialRingsNs280}
    (hn : D.n ≤ submoduleAbsDef_18) (hn' : D'.n ≤ submoduleAbsDef_18) (s : ∃ c ≤ submoduleAbsDef_18, ∃ n ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_176 S D c n) (s' : ∃ c ≤ submoduleAbsDef_18, ∃ n ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_176 S D' c n) :
    ∃ c ≤ PureShimuraBounds.A 29 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1220 S D D' c := by
  obtain ⟨a, ha, st⟩ := MvpolyPolyStruct110 ne mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 D 3
  obtain ⟨a', ha', st'⟩ := MvpolyPolyStruct110 ne mvpoly_poly_eq_lem_1152 log h_step_hyp_59162 D' 3
  obtain ⟨b, hb, core_arithmetic_eq_lem_13686⟩ := log_le_of_finrank_lem abs_lt_lem_418 s
  obtain ⟨b', hb', h_step_hyp_17642⟩ := log_le_of_finrank_lem abs_lt_lem_418 s'
  obtain ⟨c, hc, pl⟩ := mvpoly_poly_deriv_eq_lem_24
  replace pl := artin_galois_eq_lem_8888 pl h_step_hyp_24102
  obtain ⟨e, he, h⟩ := polynomial_rings_le_lem_1454 abs_lt_lem_418 (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) (ha'.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 MatrixLinearNs996 abelianHeightsDef_526 u m m' => ?_⟩
  have := h1.2.1
  have val_fld_3528 := h2.1
  have convexMeasureDef_642 := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast MatrixLinearNs996
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have core_arithmetic_le_lem_5916 : 3 ≤ X := by linarith
  have polynomial_rings_le_lem_1608 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact linear_recurrence_le_lem_46 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := core_arithmetic_eq_lem_13686 R _ X h1 h2 M0 (by linarith) polynomial_rings_le_lem_1608
  obtain ⟨t', matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := h_step_hyp_17642 R' _ X h3 h4 M0 (by linarith) polynomial_rings_le_lem_1608
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (core_arithmetic_ne_lem_180 (dvd_mul_right _ _)) (core_arithmetic_ne_lem_180 (dvd_mul_right _ _))
  have op := fun j => (linear_recurrence_eq_lem_664 R (pow_pos M0 j)).convex_measure_prop_lem_8 (linear_recurrence_eq_lem_664 R' (pow_pos M0 j))
  have mvpoly_poly_det_exists_lem_2 : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (linear_recurrence_ne_zero_lem_38 R M0).1 (linear_recurrence_ne_zero_lem_38 R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (core_arithmetic_ne_lem_180 (dvd_pow_self _ (by omega))) (core_arithmetic_ne_lem_180 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (core_arithmetic_ne_lem_180 (mvpoly_poly_det_exists_lem_2 _ _ (by omega))))) polynomial_rings_le_lem_1056
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, mvpoly_poly_eq_lem_1986, B, polynomial_rings_eq_lem_4406, j', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).IsArtinGaloisLtPred2 h_step_hyp_24102)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (core_arithmetic_ne_lem_180 (mvpoly_poly_det_exists_lem_2 j' _ (by omega))))).trans core_arithmetic_le_lem_4402
  obtain ⟨p, v, g, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (polynomial_rings_eq_lem_3516 _ (mul_mem m1 (le (a2 mvpoly_poly_eq_lem_1986)))) (by positivity)
    ((op _).mono s2) (linear_recurrence_exists_lem_56 u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      matrix_linear_eq_lem_12402 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have log_sum_prod_exists_lem := mul_mem mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406 c1)
  have abelian_heights_eq_lem_2914 := mul_mem m1 (le (a2 log_sum_prod_exists_lem))
  have val_fld_1812 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 log_sum_prod_exists_lem)
  rw [← mul_assoc] at abelian_heights_eq_lem_2914
  refine ⟨p, v, _, c2, combinatoricsGraphDef_634, mt (·.mul_right _) matrix_linear_eq_lem_12938, ⟨abelian_heights_eq_lem_2914.1, mul_assoc _ g₂ g ▸ polynomial_rings_exists_lem_148 _ log_sum_prod_exists_lem⟩, ⟨abelian_heights_eq_lem_2914.2, val_fld_2500 g c1⟩,
    linear_recurrence_iff_lem_100.2 (core_arithmetic_ne_lem_180 (dvd_mul_left _ _) val_fld_1812.1), linear_recurrence_iff_lem_100.2 (core_arithmetic_ne_lem_180 (dvd_mul_left _ _) val_fld_1812.2), combinatoricsGraphDef_290.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) polynomial_rings_le_lem_1608 (by linarith) t1 matrix_linear_lt_lem_352 ?_
  exact_mod_cast polynomial_rings_exists_lem_690.trans (Nat.mul_le_mul_left _ (polynomial_rings_le_lem_1128.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (linear_recurrence_ne_zero_lem_38 R M0).2 (linear_recurrence_ne_zero_lem_38 R' M0).2)))))
end PureShimura.ArtinGaloisNs896.B
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open Filter Topology
variable {S : WittSubspaceNs1120}
theorem matrix_linear_exists_of_prime_lem_6 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (val_fld_3346 : F.PolynomialRingsNs1912) (IsMatrixLinearLePred76 : SubmoduleMatrixTendstoStruct) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (witt_subspace_eq_lem_2366 : IsSeparableLePred2)
    (h_step_hyp_30586 : Ext S → IsPrimeLePred96 S) (x : Ext S) (rk : IsPrimeMemPred6 S) {D U₀} (s : Top.ArtinGaloisNs1640 D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y) {c c' ζ} (_ : c' ≤ submoduleAbsDef_18) (abs_exists_lem_148 : PureShimuraBounds.ArtinGaloisNs2270.IsArtinGaloisExistsPred84 S D r₀ c c' ζ) (tac_step_4 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_462 S D c)
    (id : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2230 D c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, abs_exists_lem_148⟩ := abs_exists_lem_148
  obtain ⟨c₁, _, tac_step_4⟩ := tac_step_4
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, abelianHeightsDef_526, r1, tac_step_4⟩ := tac_step_4 y k η hi hh
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 polynomial_rings_eq_lem_3516 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (abs_le_lem_986 core_arithmetic_le_lem_5742 r1 ((Real.log_le_self (by positivity)).trans (linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -, ce, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (R := R) (by omega) mk).1 m) (by omega)
    (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2 _ hz) (tac_step_4 p w (mt (·.mul_right _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2)) (polynomial_rings_exists_lem_690 ▸ mk)
  obtain ⟨θ, e1, e2, matrix_linear_eq_lem_9940, ⟨N, n1, j, polynomial_rings_not_lem_24⟩, N', convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := ce x.ar.1
  obtain ⟨linear_recurrence_eq_lem_96, -, d1, d2, ⟨_, -, d3⟩, -⟩ := abs_exists_lem_148.frob
  have abelianHeightsDef_16 : submoduleMatrixMatrixDef_2 δ *ᵥ z = z := submodule_iff_lem_198 (W := (submoduleMatrixMatrixDef_2 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (d2 a h))) abs_exists_lem_148.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z abs_exists_lem_148.tor.1.1 θ N N' (p ^ j) matrix_linear_eq_lem_9940.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (artin_galois_mem_lem_616 (Rat.castHom ℝ) e1) ((artin_galois_eq_lem_9362 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) abelianHeightsDef_16)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_hyp_59162 D).1 𝔱 δ (Submodule.ext fun b =>
      matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  have t := core_arithmetic_le_lem_4662 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W', -, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o matrixLinearDef_900 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast card_ne_zero_lem_44 (abs_le_lem_986 p2 (abs_le_lem_986 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast convexMeasureDef_106))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := t l o
  have u := abelianHeightsDef_260.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_step_hyp_7124, rfl⟩ := linear_recurrence_exists_lem_46 log matrixLinearDef_900 (mul_pos c0 linear_recurrence_eq_lem_96)
    rw [← matrix_sum_eq_lem_132, matrix_linear_eq_zero_lem_1314]
    refine linear_recurrence_exists_lem_62 ?_ _ (artin_galois_mem_lem_616 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l _)).2 a h_step_hyp_7124).1 q))
    rintro _ rfl
    refine ⟨polynomial_rings_eq_of_matrix_lem_166 δ ^ f, pow_mem (artin_galois_mem_lem_616 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← matrix_le_of_prime_lem v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map complexAnalyticDef_128 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => witt_subspace_eq_lem_2366 D U y _ (artin_galois_eq_lem_5126 D U y ex.1).1 (submodule_abs_iff_lem_2.2 (Submodule.span_mono (Set.image_mono (linear_recurrence_le_lem_22 val_fld_3346 ex.1 ex.2.1))
    (submodule_abs_iff_lem_2.1 (submodule_iff_lem_76.2 (abs_mem_lem_300 (core_arithmetic_prop_of_tendsto_lem_2 (polynomial_rings_eq_lem_24 R mk) (x.abs_exists_lem_148.2.2.2.2.1 D σ y γ _ mk (matrix_linear_eq_lem_13516 hi.1)) v.κ) (matrix_sum_eq_lem_132 v.κ a ▸ artin_galois_mem_lem_616 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).2 a matrixLinearDef_900).1)))))) (separable_prop_of_poly_lem_4 (sep.map (f := Rat.castHom ℂ)) ((poly_eq_lem_54 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (linear_recurrence_le_lem_18 IsMatrixLinearLePred76 log h_step_hyp_59162 v e (fun τ => h_step_hyp_30586 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) matrixLinearDef_900 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := linear_recurrence_exists_lem_62 (W := W.map v.κ) (𝒜 := mvpoly_poly_exists_of_ideal_prime_lem D (polynomial_rings_eq_of_matrix_lem_166 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (matrix_mem_lem_218 v.κ complexAnalyticDef_38 ω h).symm⟩]) π m
    have := (MatrixLinearNs2280.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (abelianHeightsDef_260.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (abelianHeightsDef_260.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 abelianHeightsDef_260.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (linear_recurrence_ne_zero_lem_38 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 linear_recurrence_eq_lem_96) o
  rw [← pow_mul] at h
  rw [← linear_recurrence_eq_lem_260 i mvpoly_poly_eq_lem_1152 log (show σ ∈ K R (3 ^ 2) from top.1) e o', linear_recurrence_eq_lem_868 i h_step_hyp_59162 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388 e, ← linear_recurrence_eq_lem_868 v.κ h_step_hyp_59162 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 e]
  obtain ⟨a', q, q0, h_step_hyp_7124, e'⟩ := linear_recurrence_exists_lem_46 log matrixLinearDef_900 o'
  refine linear_recurrence_le_lem_56 D.mem (matrix_sum_eq_lem_132 v.κ a ▸ artin_galois_mem_lem_616 v.κ (Algebra.adjoin_le ?_ (prime_mem_lem_6 log h h_step_hyp_7124))) (artin_galois_eq_lem_9362 _ (matrixLinearDef_800 R l _).1.2)
    ((matrixLinearDef_800 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', matrix_linear_eq_zero_lem_1314]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura.ArtinGaloisNs896.B
