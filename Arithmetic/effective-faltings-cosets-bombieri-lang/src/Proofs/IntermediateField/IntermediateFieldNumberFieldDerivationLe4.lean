module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation50
public import Proofs.Galois.GaloisIntermediateFieldMvpolyMem2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly100

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488

theorem aux_le_lem_4312 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem aux_le_lem_10398 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => aux_le_lem_4312 aux_sym_5952.1 x) hi b).trans (aux_sym_5952.2 b)

theorem aux_le_lem_10256 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have aux_sym_8526 : id ≤ G := fun x => aux_le_lem_4312 hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem aux_lem_24726 {S : AuxNs1802} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.AuxNs3915 g θ) :
    S.AuxNs3915 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433.mono h, h_step_41775⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem of_finset_lem_41 {S : AuxNs1802} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.AuxStruct13 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.AuxNs3565 g δ o b T) : S.AuxNs3565 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem derivation_mvpoly_ne_zero_of_finset_lem {G G' : ℕ → ℕ} (hAC : AuxNs4208) (hIS : AuxNs5615) (aux_sym_5952 : AuxNs156 1 G G')
    (hT : AuxNs210 G) (hRS : polyCardCoeffDef G) (h_step_10666 : auxDef_4734 G) (h_step_12641 : mvpolyPolyFinsetDef_24 G)
    (S : AuxNs1802) (g : ℕ) (θ : S.k) (hS : S.AuxNs3915 g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (aux_sym_5944 : S.AuxNs3565 g Z h_step_41578 ζ T₀) (h_step_18853 : S.aux_sym_2671 Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.AuxNs5504 g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, aux_sym_388 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.AuxStruct13 S.E) (aux_sym_7479 : Fin (S.r + 1) → S.E), s.AuxNs346 aux_sym_7479 →
        (∀ l, aux_sym_6190 (G^[4] g) fun _ : Unit => aux_sym_7479 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.aux_sym_47 τ s)).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.auxDef_5983 o' y ∧
          (∀ l, aux_sym_9536 (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.aux_sym_42 b o' y D') =
              n • ∑ b, Γ.lam i b • S.derivationDef_128 D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.aux_sym_47 τ s)).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            AuxNs5239 S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := aux_sym_5952.1
  have h_step_50180 : AuxNs32.aux_sym_309 G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, h_step_1351, hA⟩ :=
    derivation_mvpoly_ne_zero_lem_2 hAC hG hT hRS h_step_10666 h_step_12641 S g θ hS K₀ Z h_step_41578 ζ T₀ aux_sym_5944 h_step_18853 Ω C P o ξ Γ
  refine ⟨q, hqb, h_step_1351, fun s aux_sym_7479 hs aux_sym_3988 h_step_52168 => ?_⟩
  obtain ⟨A, h_step_19507, h_step_26132, h_step_6495, h_step_3388, h_step_39024, h_step_16159⟩ := hA s aux_sym_7479 hs aux_sym_3988 h_step_52168
  choose! a' aux_sym_10762 aux_sym_7712 aux_sym_5060 hya h_step_35348 hsa using h_step_3388
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 h_step_19507
  let e := A.equivFin
  have h_step_21265 : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => aux_le_lem_4312 hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, h_step_5275, hzs⟩ := AuxNs1802.sum_exists_lem_3 S h_step_50180 hG (aux_lem_24726 h_step_21265 hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => aux_sym_7712 (e.symm i).1) (fun i => h_step_35348 _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have h_step_8868 : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (aux_sym_5060 _ (e.symm i).2).symm
  have h_step_51609 : (∑ a ∈ A, a).AuxNs346 fun l => algebraMap C Ω (z l) := by
    rw [← h_step_8868]
    exact S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) h_step_5275
  have h_step_36422 : S.ω.auxDef_5983 o' fun l => algebraMap C Ω (z l) :=
    AuxNs1690.of_alg_hom_lem_196 (IsScalarTower.toAlgHom S.k C Ω) hz
  have h_step_46925 := aux_le_lem_10256 hG g
  refine ⟨A.card, o', z, hn, h_step_26132.trans (aux_le_lem_10398 aux_sym_5952 (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact aux_le_lem_10398 aux_sym_5952 (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have aux_sym_8159 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (aux_sym_8159 p) (aux_sym_8159 p')
    apply mem_of_alg_hom_lem_24 (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have h_step_44027 : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have h_step_3546 : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => h_step_6495 σ h_step_44027 a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.aux_lem_266 S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.AuxStruct13 Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.aux_lem_266 S.homogeneous _ h
      rw [h_step_3546] at hs
      have h_step_43610 : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have h_step_604 : (∑ a ∈ A, a).AuxNs346 fun l => σ (algebraMap C Ω (z l)) := by
        rw [← h_step_43610]; exact S.G.aux_lem_17408 S.homogeneous (σ : Ω →ₐ[S.k] Ω) h_step_51609
      obtain ⟨c, -, hc⟩ := h_step_51609.aux_lem_11091 h_step_604
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' h_step_39735 i
    rw [AuxNs3494.alg_hom_sum_eq_lem S.ω Γ.lam o' z D' D h_step_39735 i]
    have aux_sym_6589 : ∀ b, S.ω.aux_sym_42 b o' (fun l => algebraMap C Ω (z l)) D = S.derivationDef_128 D (∑ a ∈ A, a) b := fun b => by
      rw [AuxNs1802.derivationDef_128, S.G.aux_lem_11449 S.homogeneous b (D.restrictScalars S.k) h_step_51609 h_step_36422]
      rfl
    have hsum : ∀ b, S.derivationDef_128 D (∑ a ∈ A, a) b = ∑ a ∈ A, S.derivationDef_128 D a b := fun b => map_sum _ _ _
    simp only [aux_sym_6589, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => h_step_39024 a ha D i
  · intro O hE aux_sym_6778
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ h_step_51609).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := h_step_16159 O hE aux_sym_6778 a ha
    exact (hH a x hx).2 hxI

end AuxNs6488

end AuxNs3019.AuxNs3294
