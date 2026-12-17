import Proofs.Complex.DetComplexLe
import Proofs.NumberField.NumberFieldPadicMvpoly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.E
open Pointwise
theorem le_of_prime_lem_39 (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), aux_sym_4729.AuxNs4961.primeDef_178 n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have aux_sym_1756 : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have aux_sym_7235 : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using aux_sym_1756 _ (G₂.mul_mem h h')
  have aux_sym_10311 : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using aux_sym_1756 _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, aux_sym_7235 _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (aux_sym_7235 g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, aux_sym_6281⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have aux_sym_3308 : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => aux_sym_6281 _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, aux_sym_1756 _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, aux_sym_1756 _ y.out.2⟩ - ⟨_, aux_sym_1756 _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, aux_sym_1756 _ y.out.2⟩ - ⟨_, aux_sym_1756 _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, aux_sym_10311 g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (aux_sym_1756 g h) (map_one ϱ ▸ aux_sym_1756 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using aux_sym_3308 g h)) _ (aux_sym_7235 g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (aux_sym_3308 g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end aux_sym_6671.E
namespace aux_sym_6671.aux_sym_3065
open Matrix NumberField Module
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10453 AuxNs30 AuxNs2394)
theorem card_le_of_prime_lem_2 (hN : auxDef_146) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), aux_sym_4729.AuxNs4961.primeDef_82 κ l d s c := by
  have h_step_38920 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.le_of_prime_lem_39 (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_step_31800 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_step_12390 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_step_38248 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_step_31800
  have h_step_1308 : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_step_38248) (matrix_norm_le_lem_6 a b))
  let h_step_25162 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_step_1308 g a b⟩ : ℤ_[l])
  have h_step_1054 : ∀ g, (h_step_25162 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let h_step_41662 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := h_step_25162
      map_one' := hinj (by
        show (h_step_25162 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_step_1054, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (h_step_25162 (g * h)).map _ = (h_step_25162 g * h_step_25162 h).map _
        rw [h_step_1054, map_mul, Matrix.map_mul, h_step_1054, h_step_1054]) }
  have aux_sym_5944 : ∀ g, (h_step_41662 g).map PadicInt.Coe.ringHom = ϱ g := h_step_1054
  let h_step_25787 : G →* _ := (matrixCardOptionDef κ (s * d) ℤ_[l]).comp h_step_41662
  let h_step_42640 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp h_step_25787
  have h_step_23285 : ∀ g, (h_step_25787 g).map PadicInt.Coe.ringHom = matrixCardOptionDef κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (matrixCardOptionDef κ (s * d) ℤ_[l] (h_step_41662 g)).map _ = _
    rw [eq_of_matrix_ring_hom_lem_39, aux_sym_5944]
  have h_step_43467 : ∀ g, h_step_42640 g = (matrixCardOptionDef κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (h_step_25787 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_step_23285, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_step_42640 g ∈ Algebra.adjoin ℂ {h_step_42640 g ^ m} := by
    intro g m hm
    rw [h_step_43467]
    refine h_step_38920 _ l i _ (norm_le_of_matrix_prime_lem_6 _ (by positivity) h_step_38248 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((matrixCardOptionDef κ (s * d) ℚ_[l]).comp ϱ)
  have h_step_40344 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = matrixSumDef_19 W (h_step_42640 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := mvpoly_matrix_lem_4 (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_step_43467, eq_of_matrix_ring_hom_lem_39]
    refine h1.trans ?_
    simp only [matrixSumDef_19]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [matrixCardOptionDef]
  have aux_sym_8921 : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have aux_sym_10209 : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_step_8023⟩ := h_step_40344 _ (aux_sym_8921 S)
      have hFg : matrixSumDef_19 WF (h_step_42640 g) ≠ 0 := by
        rw [← h_step_8023, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, aux_sym_4271, -, -, h_step_32709⟩ := padic_subgroup_ne_zero_of_matrix_lem hc h_step_25787 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_step_25440 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at aux_sym_4271
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨aux_sym_532, h_step_25255⟩ := h_step_40344 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, matrixSumDef_19 aux_sym_532 (h_step_42640 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := eq_zero_of_matrix_subgroup_lem h_step_42640 hadj aux_sym_532 N h_step_25440 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← h_step_25255] at this
        exact hg' this
      obtain ⟨h, hh, aux_sym_8036⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | h_step_18835
      · rwa [h_step_25255]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_step_8023]
          exact h_step_32709 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' h_step_18835
  obtain ⟨aux_sym_7356, hgs⟩ := aux_sym_10209 Finset.univ
  obtain ⟨WF, h_step_8023⟩ := h_step_40344 _ (aux_sym_8921 Finset.univ)
  haveI := hG₂
  have h_step_41881 : ∃ h₀ ∈ G₂, matrixSumDef_19 WF (h_step_42640 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := eq_zero_of_matrix_subgroup_lem h_step_42640 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * aux_sym_7356)
    rw [mul_inv_cancel_left, ← h_step_8023, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, aux_sym_10106⟩ := padic_subgroup_ne_zero_of_matrix_lem hc h_step_25787 i WF G₂ g₀ hG₂ h_step_41881
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_step_41736
    apply h5 g hg
    intro P Q'
    have h_step_42453 := norm_le_of_matrix_prime_lem_6 (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_step_31800)
      (ϱ g) (fun a b => (h_step_41736 a b).le) P Q'
    have hcoe : (((h_step_25787 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (matrixCardOptionDef κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_step_23285]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((h_step_25787 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact h_step_42453
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_step_8023]
      exact aux_sym_10106 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end aux_sym_6671.aux_sym_3065
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
open MvPolynomial (eval)
theorem aux_lem_28079 {c : ℕ} (h : aux_sym_4729.AuxNs4961.auxDef_648 c) (h_step_21356 : numberFieldFinrankDef_77) : ∀ (k : AuxStruct297) [FiniteDimensional ℚ k] (A : Subgroup (aux_sym_2949 k)) (τ : aux_sym_2949 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → AuxNs231 A → AuxNs4222 r (aux_sym_2949 k) → aux_sym_8272 r A → ∃ (p : ℕ) (v : AuxNs5604 p), ∃ g ∈ A, AuxNs2424.aux_sym_7783 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n aux_sym_6612 ⟨k', _, o⟩ u u' => by
  have := aux_sym_1319 k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (aux_sym_2949 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, aux_le_lem_4969 le_sup_left m⟩, o _ (aux_le_lem_4969 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) aux_sym_6612
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (h_step_21356 k).1] using f⟩
theorem aux_lem_8764 (ne : aux_sym_4729.AuxNs4961.complexDef_350) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (D : AuxStruct54) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.AuxNs171} {k y} (R : AuxNs6127 C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (aux_sym_2949 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, AuxNs369 D ε → ∀ τ ∈ K R (l ^ 2), aux_sym_8261 i ε (R.ϱ l τ) ≤ aux_sym_8261 i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (h_step_52353 D).2
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := card_le_of_prime_lem_2 aux_sym_4826 (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := aux_sym_4729.AuxNs4961.card_le_of_complex_finset_lem_3 a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm aux_sym_9982 => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), aux_sym_8261 i ε (R.ϱ l τ) ≤ aux_sym_8261 i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := aux_le_lem_8318 (S := K R (l ^ 2)) (fun τ => aux_sym_8261 i ε (R.ϱ l τ)) (fun _ => aux_le_lem_3046 _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero aux_sym_9982 τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (eq_of_log_lem_2 i aux_sym_4826 log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨aux_sym_9982⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, aux_sym_6135, e0, aux_sym_1912, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => norm_of_prime_lem_2 (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨aux_sym_1323 _ _, g (s.equivFin.symm j), aux_sym_1492 _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, aux_sym_1912 _ b.1 fun u v => (norm_of_prime_lem_2 b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ aux_sym_6135
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (aux_sym_4257 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end aux_sym_6671.aux_sym_3065.B
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
variable {S : aux_sym_10109}
theorem aux_lem_6937 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {D : AuxStruct54} (x : ∃ c ≤ aux_sym_6930, ∃ n ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_574 S D c n) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, ∀ {y k η} (R : AuxNs6127 (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).AuxStruct101 k y →
    (S.C D).AuxNs211 k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, aux_sym_8272 r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun {y k η} R N X a b aux_sym_3759 p q => ?_⟩
  obtain ⟨r, aux_sym_6612, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (zmod_card_eq_lem_4 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos aux_sym_6612 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (aux_iff_lem_1104 (pow_pos aux_sym_3759 j) m).2 (h _ q O σ γ (pow_pos aux_sym_3759 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, aux_sym_3759.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (aux_iff_lem_440.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine aux_sym_4811 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (aux_le_lem_5854 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd aux_sym_3759 N.prod_primeFactors_dvd) _)
theorem aux_lem_25059 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {a a' n n' b b' c : ℕ} (_ : a ≤ aux_sym_4729.A 9 aux_sym_6930) (_ : a' ≤ aux_sym_4729.A 9 aux_sym_6930) (_ : n ≤ aux_sym_4729.A 9 aux_sym_6930) (_ : n' ≤ aux_sym_4729.A 9 aux_sym_6930)
    (_ : b ≤ aux_sym_4729.A 9 aux_sym_6930) (_ : b' ≤ aux_sym_4729.A 9 aux_sym_6930) (_ : c ≤ aux_sym_6930) : ∃ e ≤ aux_sym_4729.A 29 aux_sym_6930, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => aux_le_lem_5854 (aux_sym_4811 x (aux_sym_4811 x (aux_le_lem_4120 x (I.trans (aux_le_lem_4120 x (aux_sym_7853 x a') (aux_le_lem_4120 x (aux_sym_7853 x a)
    (aux_le_lem_4120 x (aux_le_lem_5854 N n) (aux_le_lem_5854 N n'))))) d) (aux_sym_4811 x s (aux_sym_4811 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem le_of_log_lem {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1457 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_648 c) (h_step_21356 : numberFieldFinrankDef_77) (ne : aux_sym_4729.AuxNs4961.complexDef_350) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) {D D' : AuxStruct54}
    (hn : D.n ≤ aux_sym_6930) (hn' : D'.n ≤ aux_sym_6930) (s : ∃ c ≤ aux_sym_6930, ∃ n ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_574 S D c n) (s' : ∃ c ≤ aux_sym_6930, ∃ n ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_574 S D' c n) :
    ∃ c ≤ aux_sym_4729.A 29 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_5888 S D D' c := by
  obtain ⟨a, ha, st⟩ := aux_lem_8764 ne aux_sym_4826 log h_step_52353 D 3
  obtain ⟨a', ha', st'⟩ := aux_lem_8764 ne aux_sym_4826 log h_step_52353 D' 3
  obtain ⟨b, hb, aux_sym_5985⟩ := aux_lem_6937 aux_sym_8675 s
  obtain ⟨b', hb', h_step_15555⟩ := aux_lem_6937 aux_sym_8675 s'
  obtain ⟨c, hc, pl⟩ := aux_sym_1457
  replace pl := aux_lem_28079 pl h_step_21356
  obtain ⟨e, he, h⟩ := aux_lem_25059 aux_sym_8675 (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)) (ha'.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 aux_sym_3759 aux_sym_6612 u m m' => ?_⟩
  have := h1.2.1
  have aux_sym_5940 := h2.1
  have aux_sym_7933 := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_3759
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have aux_sym_9616 : 3 ≤ X := by linarith
  have aux_sym_9071 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact aux_le_lem_4120 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := aux_sym_5985 R _ X h1 h2 M0 (by linarith) aux_sym_9071
  obtain ⟨t', aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := h_step_15555 R' _ X h3 h4 M0 (by linarith) aux_sym_9071
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (aux_sym_8480 (dvd_mul_right _ _)) (aux_sym_8480 (dvd_mul_right _ _))
  have op := fun j => (aux_lem_21872 R (pow_pos M0 j)).aux_decl_208 (aux_lem_21872 R' (pow_pos M0 j))
  have aux_sym_4684 : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (aux_ne_zero_lem_1136 R M0).1 (aux_ne_zero_lem_1136 R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (aux_sym_8480 (dvd_pow_self _ (by omega))) (aux_sym_8480 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (aux_sym_8480 (aux_sym_4684 _ _ (by omega))))) aux_sym_6135
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, aux_sym_8407, B, aux_sym_6691, j', aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).aux_sym_204 h_step_21356)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (aux_sym_8480 (aux_sym_4684 j' _ (by omega))))).trans aux_sym_7089
  obtain ⟨p, v, g, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (aux_sym_5404 _ (mul_mem m1 (le (a2 aux_sym_8407)))) (by positivity)
    ((op _).mono s2) (of_subgroup_lem_13 u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      aux_sym_9739 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have aux_sym_1112 := mul_mem aux_sym_8407 (aux_sym_6691 c1)
  have aux_sym_9946 := mul_mem m1 (le (a2 aux_sym_1112))
  have aux_sym_3185 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 aux_sym_1112)
  rw [← mul_assoc] at aux_sym_9946
  refine ⟨p, v, _, c2, aux_sym_10046, mt (·.mul_right _) aux_sym_10146, ⟨aux_sym_9946.1, mul_assoc _ g₂ g ▸ aux_sym_1912 _ aux_sym_1112⟩, ⟨aux_sym_9946.2, aux_sym_4226 g c1⟩,
    aux_iff_lem_1851.2 (aux_sym_8480 (dvd_mul_left _ _) aux_sym_3185.1), aux_iff_lem_1851.2 (aux_sym_8480 (dvd_mul_left _ _) aux_sym_3185.2), aux_sym_4544.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) aux_sym_9071 (by linarith) t1 aux_sym_8421 ?_
  exact_mod_cast aux_sym_9087.trans (Nat.mul_le_mul_left _ (aux_sym_6438.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (aux_ne_zero_lem_1136 R M0).2 (aux_ne_zero_lem_1136 R' M0).2)))))
end aux_sym_6671.aux_sym_3065.B
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
open Filter Topology
variable {S : aux_sym_10109}
theorem le_of_prime_log_lem {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_5655 : F.AuxNs5713) (aux_sym_4537 : matrixSubmoduleSubmonoidDef) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_7536 : primeDef_80) (aux_sym_5615 : auxDef_11148) (aux_sym_7331 : complexDef_296)
    (h_step_26993 : Ext S → primeDef_152 S) (x : Ext S) (rk : primeDef_49 S) {D U₀} (s : Top.AuxNs3660 D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (aux_sym_7269 : ∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y) {c c' ζ} (_ : c' ≤ aux_sym_6930) (aux_sym_3262 : aux_sym_4729.AuxNs4961.auxDef_2196 S D r₀ c c' ζ) (aux_sym_1573 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2140 S D c)
    (id : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10694 D c) : ∃ c ≤ aux_sym_4729.A 12 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, aux_sym_3262⟩ := aux_sym_3262
  obtain ⟨c₁, _, aux_sym_1573⟩ := aux_sym_1573
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, aux_sym_6612, r1, aux_sym_1573⟩ := aux_sym_1573 y k η hi hh
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i aux_sym_6691 aux_sym_9087 aux_sym_5404 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (aux_sym_4811 aux_sym_9368 r1 ((Real.log_le_self (by positivity)).trans (aux_sym_7853 aux_sym_9368 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -, ce, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (R := R) (by omega) mk).1 m) (by omega)
    (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2 _ hz) (aux_sym_1573 p w (mt (·.mul_right _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2)) (aux_sym_9087 ▸ mk)
  obtain ⟨θ, e1, e2, aux_sym_7858, ⟨N, n1, j, aux_sym_6544⟩, N', aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := ce x.ar.1
  obtain ⟨aux_sym_1305, -, d1, d2, ⟨_, -, d3⟩, -⟩ := aux_sym_3262.frob
  have aux_sym_403 : aux_sym_4062 δ *ᵥ z = z := aux_lem_31391 (W := (aux_sym_4062 δ).mulVecLin.eqLocus .id).2 (fun a h => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (d2 a h))) aux_sym_3262.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z aux_sym_3262.tor.1.1 θ N N' (p ^ j) aux_sym_7858.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aux_mem_lem_1247 (Rat.castHom ℝ) e1) ((aux_lem_29620 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) aux_sym_403)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_52353 D).1 𝔱 δ (Submodule.ext fun b =>
      aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) aux_sym_6544 aux_sym_9071 aux_sym_9878
  have t := aux_sym_7536 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W', -, aux_sym_4648, h_step_39768, aux_sym_2875, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o aux_sym_6360 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast aux_le_lem_5854 (aux_sym_4811 p2 (aux_sym_4811 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast aux_sym_1186))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩ := t l o
  have u := aux_sym_3055.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {aux_sym_9701 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_step_6235, rfl⟩ := ne_zero_of_log_lem log aux_sym_6360 (mul_pos c0 aux_sym_1305)
    rw [← aux_eq_lem_10227, aux_sym_8511]
    refine mem_of_subalgebra_lem_12 ?_ _ (aux_mem_lem_1247 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l _)).2 a h_step_6235).1 q))
    rintro _ rfl
    refine ⟨aux_sym_9701 δ ^ f, pow_mem (aux_mem_lem_1247 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← eq_of_ring_hom_prime_lem_2 v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map aux_sym_9490 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => aux_sym_7331 D U y _ (aux_sym_5615 D U y ex.1).1 (iff_of_complex_lem_50.2 (Submodule.span_mono (Set.image_mono (aux_lem_6213 aux_sym_5655 ex.1 ex.2.1))
    (iff_of_complex_lem_50.1 (aux_iff_lem_794.2 (aux_mem_lem_1918 (aux_decl_445 (aux_decl_43 R mk) (x.aux_sym_3262.2.2.2.2.1 D σ y γ _ mk (aux_lem_32166 hi.1)) v.κ) (aux_eq_lem_10227 v.κ a ▸ aux_mem_lem_1247 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).2 a aux_sym_6360).1)))))) (complex_of_poly_aeval_lem_2 (sep.map (f := Rat.castHom ℂ)) ((aeval_eq_of_poly_lem_10 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (complex_le_of_log_lem aux_sym_4537 log h_step_52353 v e (fun τ => h_step_26993 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) aux_sym_6360 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := mem_of_subalgebra_lem_12 (W := W.map v.κ) (𝒜 := aux_sym_299 D (aux_sym_9701 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (aux_sym_8630 v.κ aux_sym_2416 ω h).symm⟩]) π m
    have := (aux_sym_8736.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (aux_sym_3055.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (aux_sym_3055.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 aux_sym_3055.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (aux_ne_zero_lem_1136 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 aux_sym_1305) o
  rw [← pow_mul] at h
  rw [← eq_of_log_lem_2 i aux_sym_4826 log (show σ ∈ K R (3 ^ 2) from top.1) e o', aux_eq_lem_14260 i h_step_52353 aux_sym_4648 h_step_39768 aux_sym_2875 e, ← aux_eq_lem_14260 v.κ h_step_52353 aux_sym_3055 aux_sym_2416 aux_sym_9490 e]
  obtain ⟨a', q, q0, h_step_6235, e'⟩ := ne_zero_of_log_lem log aux_sym_6360 o'
  refine aux_le_lem_4845 D.mem (aux_eq_lem_10227 v.κ a ▸ aux_mem_lem_1247 v.κ (Algebra.adjoin_le ?_ (mem_of_log_lem log h h_step_6235))) (aux_lem_29620 _ (aux_sym_5702 R l _).1.2)
    ((aux_sym_5702 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', aux_sym_8511]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end aux_sym_6671.aux_sym_3065.B
