module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly62
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom24
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq26
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq25
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero12
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq42
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe5
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq3
public import Proofs.MvPolynomial.MvpolyPolyIdealNeZero8
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly82
public import Proofs.General.AlgHomLe
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly104
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly83
public import Proofs.General.AlgHomSubalgebraMem2
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem6
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEqZero
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebraMem
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly87
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs5908
theorem aeval_of_mvpoly_lem_11 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (hG : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, aux_sym_9536 g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : aux_sym_388 g q) : aux_sym_9536 (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, AuxNs32.AuxNs2626.aux_sym_413.mono (Nat.zero_le g), by simp, by simp⟩

theorem of_alg_hom_lem_186 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : AuxNs2546 E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem aux_lem_22119 {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : aux_sym_6190 g fun _ : Unit => c) : aux_sym_9536 g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem aux_le_lem_8570 {y f r1 c1 s S₁ f₁ c2 D₁ aux_sym_10146 L aux_sym_10046 : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (aux_sym_706 : 0 ≤ f)
    (hf : f ≤ aux_sym_10046) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (aux_sym_514 : 0 ≤ c2) (h_step_41229 : D₁ ≤ aux_sym_10146 * L) (hL : 1 ≤ L) :
    y ≤ aux_sym_10046 * (r1 * (c1 * (1 + c2 * (1 + aux_sym_10146)))) * L := by
  have h1 : s ≤ c2 * (1 + aux_sym_10146) * L := by
    have aux_sym_9274 : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + aux_sym_10146 * L) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_514
    have h3 : c2 * (1 + aux_sym_10146 * L) ≤ c2 * (1 + aux_sym_10146) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + aux_sym_10146)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ aux_sym_10046 * (r1 * (c1 * ((1 + c2 * (1 + aux_sym_10146)) * L))) := by
    have aux_sym_10106 : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ aux_sym_10046 * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf aux_sym_10106
      _ ≤ aux_sym_10046 * (r1 * (c1 * ((1 + c2 * (1 + aux_sym_10146)) * L))) := by
        have h_step_8279 : 0 ≤ aux_sym_10046 := aux_sym_706.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = aux_sym_10046 * (r1 * (c1 * (1 + c2 * (1 + aux_sym_10146)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem aux_lem_26685 {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') (hT : AuxNs210 G)
    (h_step_52494 : AuxNs2489 G G') (h_step_39906 : AuxNs3112 G) (aux_sym_3059 : AuxNs1276 G) (hFE : auxDef_4326 G)
    (h_step_14193 : galoisIntermediateFieldFinrankDef_2 G) (h_step_21301 : intermediateFieldFinsetDef_2 G) (h_step_33947 : derivationAlgHomFinsetDef_2 G) (h_step_32104 : numberFieldPlaceDerivationDef_2 G)
    (h_step_109 : intermediateFieldNumberFieldFinrankDef_2 G) (S : AuxNs1802) {g : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.intermediateFieldMvpolyAevalDef o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : AuxNs70 σ)
    (h_step_34880 : ∀ i, AuxNs302 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.AuxStruct13 S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (h_step_20619 : P.aux_sym_7508 σ) (hn : n ≠ 0) (hz : (n • P).AuxNs346 fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.AuxStruct13 S.E)) (Q : S.G.AuxStruct13 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.mvpolyFinsetDef_13 (G'' (g + finrank ℚ F)) H ∧ Q.AuxNs346 (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).aux_sym_7508 σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨hlt, -, -, h_step_25556, hsum, -⟩ := aux_lem_6251 G hG
  set d := finrank ℚ F with h_step_14440
  obtain ⟨o, x, hx, hPx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous P
  have h_step_38859 : ∀ i, aeval x (σ i) = 0 := (hPx.aux_sym_7477 hσ).1 h_step_20619
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_step_44385, hξ, h_step_44027, hbasis, h_step_18957, hspec, h_step_7366⟩ :=
    aux_lem_15065 hG h_step_52494 S hS h_step_34880 hx h_step_38859 (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨aux_sym_1448, h_step_42658⟩ : ∃ aux_sym_1448 : S.G.AuxStruct13 Ω, aux_sym_1448.AuxNs346 ξ :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.AuxNs3565 m aux_sym_1448 o ξ T := ⟨hξ, h_step_42658, hbasis.1, h_step_18957⟩
  have h_step_50624 : S.AuxNs3915 m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have aux_sym_6565 : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => h_step_25556 i j m m hij le_rfl
  have aux_sym_4939 : m ≤ G m := (hlt m).le
  obtain ⟨K₀, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, Z, h_step_41578, h_step_10285, T₀, aux_sym_5944, h_step_18853⟩ := h_step_39906 S m θ h_step_50624 K o₁ ζ hgen
  have h_step_51502 : S.AuxNs87 (G m) θ := ⟨h_step_50624.mono aux_sym_4939, hΛ, K₀, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, Z, h_step_41578, h_step_10285, T₀, aux_sym_5944, h_step_18853⟩
  obtain ⟨Ψ⟩ := hFE S m θ h_step_50624 Ω aux_sym_1448 o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have h_step_23782 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [h_step_23782]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [h_step_23782]
    have h1 : finrank S.k F ≤ d := by
      rw [h_step_14440, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans aux_sym_4939))
  obtain ⟨V, R, hV, h_step_20683, h_step_12408, h_step_31068, h_step_30999⟩ := h_step_14193 S (G m) θ h_step_51502 Ω aux_sym_1448 o ξ T Ψ F₀ inferInstance hF₀
  have h_step_15252 : ∀ e, e ≤ G^[50] m → AuxNs1889 e ξ T x := fun e he => of_mvpoly_finset_lem_15 hspec hbasis.1 fun H hH hW => by
    have h := h_step_7366 (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.aux_sym_47 τ (n • P) = n • P := by
    intro τ hτ
    have h := of_alg_hom_lem_42 S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have h_step_33053 : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.aux_sym_47 τ P - P) ∈ Ψ.H :=
    h_step_30999 P x n hPx (h_step_15252 _ (aux_sym_6565 2 50 (by norm_num))) hn hfix
  have aux_sym_3668 : m ≤ G^[2] m := aux_sym_6565 0 2 (by norm_num)
  obtain ⟨o', aux_sym_444, T', h_step_44216, h_step_11139, h_step_46454⟩ := finset_exists_lem_14 hT aux_sym_3059 hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans aux_sym_3668)) (hSP.mono aux_sym_3668) hbasis h_step_12408 h_step_31068
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (aux_sym_6565 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := h_step_21301 S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • aux_sym_1448) o' aux_sym_444 T' h_step_44216 h_step_11139
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, h_step_39265, y, h_step_41110, hy, hint⟩ := h_step_33947 S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z h_step_41578 h_step_10285 T₀
    (aux_sym_5944.mono (aux_sym_6565 1 5 (by norm_num))) h_step_18853 Ω C (R • aux_sym_1448) o' aux_sym_444 Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', h_step_44216.1.1, by rw [h_step_44216.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_step_13229, h_step_32807, h_step_16251⟩ := derivation_of_intermediate_field_alg_hom_lem S C Γ hN nn h_step_39265 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, h_step_50307, h_step_31833, hunit, hloc⟩ := aux_sym_4632 ξ x hspec
  have h_step_52182 : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → aux_sym_9536 e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => ne_zero_of_mvpoly_alg_hom_lem_7 (h_step_15252 e he) hbasis.1 φ hloc a hs h0
  let EB : AuxNs1828 := ⟨Ω, T, fun t : T => ξ t, (S.aux_iff_lem_1309 _).1 hbasis.1⟩
  have h_step_32240 : AuxNs32.AuxNs2804 G := hT.1.1
  have h_step_34380 : P.AuxNs346 fun l => φ ⟨ξ l, h_step_50307 l⟩ := by
    convert hPx using 1
    exact funext h_step_31833
  obtain ⟨h_step_36764, h_step_39821⟩ := mem_of_alg_hom_subalgebra_lem S φ hunit h_step_50307 h_step_42658 h_step_34380 R h_step_44216.2.1 h_step_44216.1.2.1 fun a l aux_sym_8854 => by
    have aux_sym_8036 : aux_sym_444 l ≠ 0 := right_ne_zero_of_mul_eq_one aux_sym_8854
    have ha : (a : Ω) = (aux_sym_444 l)⁻¹ := eq_inv_of_mul_eq_one_left aux_sym_8854
    refine h_step_52182 a (G^[4] m) (aux_sym_6565 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero aux_sym_8036)
    rw [ha]
    exact ((h_step_32240 EB _ _ _ (h_step_46454 l) (h_step_46454 l)).2.2.2.1 : aux_sym_9536 (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_step_15124, -⟩ := hS
    exact h_step_15124.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => aux_sym_444 t
  let EB' : AuxNs1828 := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) aux_sym_444
  have h_step_1224 : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (aux_sym_6565 5 6 (by norm_num))
  have h_step_20925 : EB'.AuxStruct302 (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := aux_sym_6565 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.alg_hom_lem_173 (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono h_step_1224
  have hquot : ∀ j l, AuxNs6360 (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ h_step_20925 ((aux_lem_27106 _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose aux_sym_4055 aux_sym_5581 hqa hqb h_step_4304 h_step_29398 using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨aux_sym_444 l, h_step_36764 l⟩
  let aux_sym_7915 : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨aux_sym_444 l, h_step_36764 l⟩
  let h_step_12131 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have h_step_40153 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval aux_sym_7915 q : A) : Ω) = aeval W' q := fun q => by
    have h := aeval_of_mvpoly_lem_11 A.val.toRingHom aux_sym_7915 q
    have e : A.val.toRingHom ∘ aux_sym_7915 = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have h_step_10984 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval aux_sym_7915 q) = aeval h_step_12131 q := fun q => by
    have h := aeval_of_mvpoly_lem_11 φ.toRingHom aux_sym_7915 q
    have e : φ.toRingHom ∘ aux_sym_7915 = h_step_12131 := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have h_step_17941 : ∀ l, aux_sym_9536 (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.alg_hom_lem_173 (hS.mono (hgk 7)) _
    · exact (h_step_46454 l).mono (aux_sym_6565 3 7 (by norm_num))
  have h_step_50420 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval aux_sym_7915 q) ≠ 0 := fun q hq h0 =>
    h_step_52182 _ (G^[8] m) (aux_sym_6565 8 50 (by norm_num))
      (by rw [h_step_40153, ← hsucc 7]; exact aeval_of_mvpoly_lem_77 hT.1.2.1 EB W' h_step_17941 q hq) (by rw [h_step_40153]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (h_step_50420 _ (hqb j l) (h_step_4304 j l))
    have hu' : ((u : A) : Ω) = aeval W' (aux_sym_5581 j l) := by rw [hu, h_step_40153]
    have e : algebraMap C Ω (y j l) = ((aeval aux_sym_7915 (aux_sym_4055 j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, h_step_40153, ← h_step_29398 j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval h_step_12131 (aux_sym_4055 j l) / aeval h_step_12131 (aux_sym_5581 j l) := fun j l => by
    have hb := h_step_50420 _ (hqb j l) (h_step_4304 j l)
    rw [h_step_10984] at hb
    rw [eq_div_iff hb, ← h_step_10984, ← h_step_10984, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_step_40153, h_step_40153, mul_comm]
    exact h_step_29398 j l
  let h_step_8937 : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ h_step_8937
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_step_15124, -⟩ := hS
    exact h_step_15124.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : AuxNs6548 (G^[7] m) V₁ := by
    have aux_sym_6910 : AuxNs6548 (G^[6] m) h_step_8937 := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have h_step_11169 : S.ω.g ≤ G^[5] m := hg1.trans (aux_sym_6565 0 5 (by norm_num))
        calc h_step_8937.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp h_step_11169).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.fld_125 ib.1 ib.2).1.mono h_step_1224
    have h_step_37827 : AuxNs6548 (G^[6] m) V := hV.mono (aux_sym_6565 2 6 (by norm_num))
    exact (h_step_37827.aux_lem_9 aux_sym_6910).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨h_step_37795, h_step_24199, h_step_17847⟩ := h_step_109 (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with h_step_32376
  have hH : Ψ.H ≤ S.aux_sym_9847 (R • aux_sym_1448) := aux_le_lem_10583 S Ψ.le Ψ.aux_sym_1817 h_step_12408
  have h_step_44152 : x' o' = 1 := by
    change φ ⟨aux_sym_444 o', h_step_36764 o'⟩ = 1
    rw [show (⟨aux_sym_444 o', h_step_36764 o'⟩ : A) = 1 from Subtype.ext h_step_44216.1.2.1, map_one]
  have h_step_21525 : AuxNs2546 S.E aux_sym_444 x' := of_alg_hom_lem_186 A φ aux_sym_444 h_step_36764
  have h_step_40445 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine mem_of_intermediate_field_alg_hom_lem_4 F₁ fun τ hτ => ?_
    let h_step_37836 : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have h_step_26672 : h_step_37836 ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := h_step_33053 h_step_37836 h_step_26672 fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.aux_sym_47 h_step_37836 (R • P) = R • P + R • (S.aux_sym_47 h_step_37836 P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have h_step_23510 : (R • P + R • (S.aux_sym_47 h_step_37836 P - P)).AuxNs346 fun l => τ (x' l) := by
      rw [← hact]
      exact of_alg_hom_lem_42 S h_step_37836 h_step_39821
    have h_step_9025 : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := h_step_37836.commutes θ
    have h_step_40079 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval h_step_12131 q) := fun q => by
      have h := aeval_of_mvpoly_lem_11 (τ : S.E →+* S.E) h_step_12131 q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ h_step_12131 := funext fun i => by
        rcases i with _ | l
        · exact h_step_9025.symm
        · rfl
      rw [show τ (aeval h_step_12131 q) = (τ : S.E →+* S.E) (aeval h_step_12131 q) from rfl, h, e]
    have hbx : aeval h_step_12131 (aux_sym_5581 j l) ≠ 0 := by rw [← h_step_10984]; exact h_step_50420 _ (hqb j l) (h_step_4304 j l)
    have key := aux_lem_23496 S C Γ hH Ψ.aux_sym_1817 (y j l).2 (by rw [mul_comm]; exact h_step_29398 j l) h_step_39821 h_step_21525
      hs h_step_23510 (by rw [h_step_44152, map_one]) hbx (by rw [h_step_40079]; exact (map_ne_zero _).2 hbx)
    rw [h_step_40079, h_step_40079] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have h_step_44744 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := h_step_1224; omega
    have h2 : N ≤ G^[6] m := h_step_41110.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have h_step_40069 : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (aux_sym_6565 6 7 (by norm_num))
  obtain ⟨hh, h_step_28942, h_step_10539, h_step_8524⟩ := h_step_32104 S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn h_step_39265
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_step_44744 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h_step_40069)
    (fun i => (Γ.fld_125 i.1 i.2).1.mono (h_step_1224.trans (aux_sym_6565 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h_step_40069, (hy j).2.2.1, fun D i => h_step_13229 j D i⟩) h_step_32807
  have h_step_55580 : ∀ j l, aux_sym_9536 (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ h_step_17941 ⟨aux_sym_4055 j l, aux_sym_5581 j l, hqa j l, hqb j l, h_step_4304 j l, h_step_29398 j l⟩
  have h_step_39903 : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have h_step_15887 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, h_step_39903⟩ (Sum.elim (fun ib => ⟨_, h_step_15887 ib.1 ib.2⟩) fun aux_sym_6436 => ⟨_, h_step_40445 aux_sym_6436.1 aux_sym_6436.2⟩)
  let aux_sym_5576 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have h_step_46775 : ∀ i, algebraMap C Ω (aux_sym_5576 i) ∈ A := fun i => by
    rcases i with _ | (ib | aux_sym_6436)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA aux_sym_6436.1 aux_sym_6436.2
  have h_step_3194 : ∀ i, φ ⟨_, h_step_46775 i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | aux_sym_6436)
    · have e : (⟨_, h_step_46775 none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, h_step_46775 (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have h_step_30617 : AuxNs3351 aux_sym_5576 x₁ := by
    intro f hf
    refine aux_sym_1130 A φ (fun i => algebraMap C Ω (aux_sym_5576 i)) h_step_46775 x₁ h_step_3194 f ?_
    have h := aeval_of_mvpoly_lem_11 (algebraMap C Ω) aux_sym_5576 f
    rw [hf, map_zero] at h
    exact h.symm
  have h_step_16960 : ∀ i, aux_sym_9536 (G^[8] m) EB.y (algebraMap C Ω (aux_sym_5576 i)) := fun i => by
    rcases i with _ | (ib | aux_sym_6436)
    · change aux_sym_9536 _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.alg_hom_lem_173 (hS.mono (hgk 8)) _
    · change aux_sym_9536 _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.fld_125 ib.1 ib.2).1
      refine aux_lem_22119 _ ⟨H, h0, hb.mono (h_step_1224.trans (aux_sym_6565 6 8 (by norm_num))), ?_⟩
      have h := aeval_of_mvpoly_lem_11 (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact h_step_55580 aux_sym_6436.1 aux_sym_6436.2
  have h_step_6063 : aeval x₁ hh ≠ 0 := by
    have h_step_54887 : aeval (fun i => algebraMap C Ω (aux_sym_5576 i)) hh ≠ 0 := by
      have h := aeval_of_mvpoly_lem_11 (algebraMap C Ω) aux_sym_5576 hh
      change aeval (algebraMap C Ω ∘ aux_sym_5576) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 h_step_10539
    have hmem : aeval (fun i => algebraMap C Ω (aux_sym_5576 i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (aux_sym_5576 i)) hh = ((aeval (fun i => (⟨_, h_step_46775 i⟩ : A)) hh : A) : Ω) :=
        (aeval_of_mvpoly_lem_11 A.val.toRingHom (fun i => (⟨_, h_step_46775 i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := h_step_52182 ⟨_, hmem⟩ (G^[9] m) (aux_sym_6565 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact aeval_of_mvpoly_lem_77 hT.1.2.1 EB _ h_step_16960 hh (h_step_28942.mono (hsucc 7 ▸ le_rfl))) h_step_54887
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, h_step_46775 i⟩ : A)) hh :=
      Subtype.ext (aeval_of_mvpoly_lem_11 A.val.toRingHom (fun i => (⟨_, h_step_46775 i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := aeval_of_mvpoly_lem_11 φ.toRingHom (fun i => (⟨_, h_step_46775 i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, h_step_46775 i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext h_step_3194
    rw [h2, e2, ← aeval_of_mvpoly_lem_11] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := h_step_8524 F₁ x₁ h_step_30617 h_step_6063 ∅ fun v _ => ⟨⟨0, hN⟩,
    of_number_field_place_lem_25 hΛ v (o := h_step_39265 ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (h_step_39265 ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have h_step_31557 : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have aux_sym_9572 : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (aux_sym_6565 0 7 (by norm_num)))
    have h_step_32709 : N ≤ G^[6] m := h_step_41110.trans (hsucc 5).le
    have h_step_40262 : S.r + 1 ≤ G^[6] m := hr1.trans (aux_sym_6565 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ h_step_32709 h_step_40262).2.1
    have h_step_21241 : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ aux_sym_9572 h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (aux_sym_6565 1 8 (by norm_num))
    exact (hsum 8 m _ _ h_step_21241 h1).1
  choose aux_sym_3505 h_step_28611 h_step_51750 h_step_24145 using fun l => mvpoly_poly_ne_zero_of_intermediate_field_lem hT hG S Ψ h_step_12408 C Γ y h_step_16251 EB.indep h_step_31557
    (fun j l => (h_step_55580 j l).mono (aux_sym_6565 8 9 (by norm_num))) (fun l => (Ψ.aux_sym_10975.2.2 l).mono (aux_sym_6565 1 9 (by norm_num))) l
  obtain ⟨A', h_step_10589, φ', h_step_38662, aux_sym_9549⟩ := alg_hom_subalgebra_le_of_finset_lem (h_step_15252 (G m) (aux_sym_6565 1 50 (by norm_num))) A φ hunit h_step_50307
    h_step_31833 EB.indep Ψ.η Ψ.aux_sym_10975.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, h_step_38662 l⟩
  have h_step_13436 : ∀ l, ξ l ∈ A' := fun l => h_step_10589 (h_step_50307 l)
  have h_step_15294 : ∀ l, φ' ⟨ξ l, h_step_13436 l⟩ = x l := fun l => (aux_sym_9549 ⟨ξ l, h_step_50307 l⟩).trans (h_step_31833 l)
  have h_step_5636 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := of_alg_hom_lem_186 A' φ' Ψ.η h_step_38662 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have h_step_34659 : e o = 1 := by
    have h := h_step_5636 (X o - 1) (by simp [Ψ.aux_sym_10975.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.AuxStruct13 S.E, Q.AuxNs346 e :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous (fun i => h_step_5636 _ (Ψ.aux_sym_10975.1.2.2 i))
      ⟨o, Ψ.aux_sym_10975.1.1, by rw [h_step_34659]; exact one_ne_zero⟩
  have h_step_20270 : P.AuxNs346 fun l => φ' ⟨ξ l, h_step_13436 l⟩ := by
    convert hPx using 1
    exact funext h_step_15294
  obtain ⟨hPQ, h_step_270⟩ := mem_of_mvpoly_alg_hom_lem S φ' h_step_42658 Ψ.aux_sym_10975.2.1 h_step_13436 h_step_38662 Ψ.fld_1642 Ψ.le hσ ((h_step_42658.aux_sym_7477 hσ).2 h_step_44027) h_step_20270 hQ
  let aux_sym_410 : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, h_step_40445 q.1 q.2⟩
  let aux_sym_10926 : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have h_step_17884 : A.val.toRingHom.comp (aeval aux_sym_10926).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [aux_sym_10926])
  have h_step_11650 : φ.toRingHom.comp (aeval aux_sym_10926).toRingHom = (aeval fun q => (aux_sym_410 q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [aux_sym_10926, aux_sym_410, t])
  have h_step_52087 : ∀ l, (aux_sym_3505 l).eval₂ (aeval fun q => (aux_sym_410 q : S.E)).toRingHom (e l) = 0 := fun l => by
    let h_step_1102 : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, h_step_10589 (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval h_step_1102).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [h_step_1102])
    have h2 : φ'.toRingHom.comp (aeval h_step_1102).toRingHom = (aeval fun q => (aux_sym_410 q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact aux_sym_9549 ⟨_, hyA q.1 q.2⟩)
    have h0 : (aux_sym_3505 l).eval₂ (aeval h_step_1102).toRingHom ⟨Ψ.η l, h_step_38662 l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (aux_sym_3505 l) (aeval h_step_1102).toRingHom A'.val.toRingHom ⟨Ψ.η l, h_step_38662 l⟩
      rw [h1] at h
      exact h.trans (h_step_24145 l))
    have h3 := Polynomial.hom_eval₂ (aux_sym_3505 l) (aeval h_step_1102).toRingHom φ'.toRingHom ⟨Ψ.η l, h_step_38662 l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have h_step_19564 : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have h_step_52766 : ∀ l, ∃ k, aeval aux_sym_410 ((aux_sym_3505 l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := h_step_51750 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval aux_sym_10926 ((aux_sym_3505 l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((aux_sym_3505 l).coeff k) := RingHom.congr_fun h_step_17884 _
    have hw : ∀ q : Fin N × Fin (S.r + 1), aux_sym_9536 (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (h_step_55580 q.1 q.2).mono (aux_sym_6565 8 11 (by norm_num))
    have hb : aux_sym_388 (G^[11] m) ((aux_sym_3505 l).coeff k) := ((h_step_28611 l).2 k).mono h_step_19564
    have hsz' := aeval_of_mvpoly_lem_77 hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have aux_sym_2965 : aux_sym_9536 (G^[12] m) EB.y ((aeval aux_sym_10926 ((aux_sym_3505 l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have aux_sym_8036 := h_step_52182 _ (G^[12] m) (aux_sym_6565 12 50 (by norm_num)) aux_sym_2965 (by rw [hc]; exact hk)
    have aux_sym_6589 : φ (aeval aux_sym_10926 ((aux_sym_3505 l).coeff k)) = algebraMap F₁ S.E (aeval aux_sym_410 ((aux_sym_3505 l).coeff k)) := by
      have h := RingHom.congr_fun h_step_11650 ((aux_sym_3505 l).coeff k)
      rw [aeval_of_mvpoly_lem_11 (algebraMap F₁ S.E) aux_sym_410]
      exact h
    rw [aux_sym_6589, h0, map_zero] at aux_sym_8036
    exact aux_sym_8036 rfl
  obtain ⟨F', h_step_29733, aux_sym_5721, hyv, h_step_1748, h_step_23310⟩ := intermediate_field_number_field_le_of_mvpoly_lem hT.2.2.2.2.2.2.1 F₁ aux_sym_410 e aux_sym_3505 h_step_28611 h_step_52766 h_step_52087
  have h_step_40344 : Q.AuxNs346 fun l => (aux_sym_5721 l : S.E) := by
    have h : (fun l => (aux_sym_5721 l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, h_step_23235, -⟩ := aux_lem_6251 G' hJ'.1
  have h_step_28784 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_step_23235 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_step_23235 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((aux_sym_6565 i 50 hi).trans h_step_44385).trans (h_step_28784 _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have h_step_29507 : finrank F F₁ ≤ G^[8] m := h_step_24199.trans (hsucc 7).le
  have h_step_5479 : S.r + 1 ≤ G^[11] m := hr1.trans (aux_sym_6565 0 11 (by norm_num))
  have h_step_52882 : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left h_step_19564 _).trans (hsum 11 m _ _ le_rfl h_step_5479).2.2.1
  have h_step_29833 : finrank F F' ≤ G^[13] m :=
    h_step_1748.trans ((Nat.mul_le_mul_right _ (h_step_29507.trans (aux_sym_6565 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl h_step_52882).2.1)
  have h_step_18030 : m ≤ G^[7] m := aux_sym_6565 0 7 (by norm_num)
  have h_step_23994 : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans h_step_18030)).1)
  have h_step_3219 : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have h_step_42175 : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have h_step_21905 : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have h_step_256 : finrank ℚ F₁ ≤ G^[9] m := by
      rw [h_step_3219]
      exact (hsum 8 m _ _ (hdm.trans (aux_sym_6565 0 8 (by norm_num))) h_step_29507).2.1
    exact (hsum 9 m _ _ (aux_sym_6565 7 9 (by norm_num)) h_step_256).1
  have h_step_22576 : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (aux_sym_6565 1 9 (by norm_num))
  have h_step_33589 : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have aux_sym_1847 : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ h_step_22576 h_step_23994).1
    have h_step_9500 : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ h_step_21905 (aux_sym_1847.trans (aux_sym_6565 10 11 (by norm_num)))).2.1
    have h_step_38335 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (h_step_22576.trans (aux_sym_6565 9 12 (by norm_num))) h_step_9500).1
    have h_step_22164 : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (h_step_33589.trans (aux_sym_6565 12 13 (by norm_num))) h_step_38335).2.1
    have h_step_32198 : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (aux_sym_6565 0 14 (by norm_num))) h_step_22164).2.1
    have h_step_6590 : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (aux_sym_6565 0 13 (by norm_num))) le_rfl).2.1
    have h_step_30070 := (hsum 15 m _ _ (h_step_6590.trans (aux_sym_6565 14 15 (by norm_num))) h_step_32198).2.1
    exact h_step_30070.trans (hto 16 (by norm_num))
  have h_step_43670 : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ aux_sym_4157.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, aux_sym_4157.ht (aux_sym_410 q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have h_step_20950 : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, aux_sym_4157.ht (aux_sym_410 q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (aux_sym_410 q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ h_step_20950]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := aux_le_lem_8570 h_step_23310 (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [h_step_42175]; exact_mod_cast Nat.mul_le_mul_left d h_step_29833)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => h_step_43670 _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) h_step_17847 hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.aux_sym_8302
  refine ⟨Ψ.H, Q, F', h_step_29733, aux_sym_5721, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, aux_sym_1448 - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.fld_1642]; rfl⟩, h_step_40344, hPQ, h_step_270, h_step_29833.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end AuxNs3019.AuxNs3294.AuxNs5236
