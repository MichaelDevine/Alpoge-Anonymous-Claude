module
public import Proofs.PolynomialRings.ArtinGaloisNs1686PolynomialRingsEventually

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.PolynomialRingsNs52
open CoreArithmeticNs144

section Subfield
variable {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {b : ℕ} (t : Fin b → K)

theorem polynomial_rings_le_lem_882 (k : Fin b) : t k ∈ artinGaloisDef_1028 κ t :=
  (le_sup_right : IntermediateField.adjoin ℚ (Set.range t) ≤ κ ⊔ IntermediateField.adjoin ℚ (Set.range t))
    (IntermediateField.subset_adjoin ℚ (Set.range t) (Set.mem_range_self k))

theorem polynomial_rings_eq_lem_4128 :
    IntermediateField.adjoin (κ.comap (artinGaloisDef_1028 κ t).val)
      (Set.range fun k => (⟨t k, polynomial_rings_le_lem_882 κ t k⟩ : artinGaloisDef_1028 κ t)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  let κ' := κ.comap (artinGaloisDef_1028 κ t).val
  let R : Set (artinGaloisDef_1028 κ t) := Set.range fun k => (⟨t k, polynomial_rings_le_lem_882 κ t k⟩ : artinGaloisDef_1028 κ t)
  let S : IntermediateField ℚ K := ((IntermediateField.adjoin κ' R).restrictScalars ℚ).map (artinGaloisDef_1028 κ t).val
  have hle : artinGaloisDef_1028 κ t ≤ S := by
    refine sup_le (fun y hy => ?_) ?_
    · refine ⟨⟨y, (le_sup_left : κ ≤ artinGaloisDef_1028 κ t) hy⟩, ?_, rfl⟩
      exact (IntermediateField.adjoin κ' R).algebraMap_mem (⟨⟨y, (le_sup_left : κ ≤ artinGaloisDef_1028 κ t) hy⟩, hy⟩ : κ')
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨t k, polynomial_rings_le_lem_882 κ t k⟩, IntermediateField.subset_adjoin κ' R ⟨k, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hxy : y = x := Subtype.ext hyx
  exact hxy ▸ hy

theorem polynomial_rings_eq_lem_4918 (h : AlgebraicIndependent κ t) :
    AlgebraicIndependent (κ.comap (artinGaloisDef_1028 κ t).val)
      (fun k => (⟨t k, polynomial_rings_le_lem_882 κ t k⟩ : artinGaloisDef_1028 κ t)) := by
  let κ' := κ.comap (artinGaloisDef_1028 κ t).val
  let e : κ' →+* κ :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Function.Injective e := fun c c' hc => by
    have h' := congrArg Subtype.val hc
    exact Subtype.ext (Subtype.ext h')
  rw [algebraicIndependent_iff] at h ⊢
  have key : ∀ q : MvPolynomial (Fin b) κ', ((MvPolynomial.aeval
      (fun k => (⟨t k, polynomial_rings_le_lem_882 κ t k⟩ : artinGaloisDef_1028 κ t)) q : artinGaloisDef_1028 κ t) : K) =
        MvPolynomial.aeval t (MvPolynomial.map e q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
      rfl
    | add p q hp' hq' => simp only [map_add, IntermediateField.coe_add, hp', hq']
    | mul_X p n hp' => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, IntermediateField.coe_mul, hp']
  intro p hp
  have h0 : MvPolynomial.map e p = 0 := h _ (by rw [← key, hp]; rfl)
  exact MvPolynomial.map_injective e he (by rw [h0, map_zero])

end Subfield

end Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.PolynomialRingsNs52

namespace Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
open NumberField Filter CoreArithmeticNs144 WittSubspaceNs58 PolynomialRingsNs52

theorem core_arithmetic_eq_lem_2078 : IsMatrixLinearEqPred1132 := by
  intro core_arithmetic_eq_lem_3742 val_fld_1434 gate 𝒮 X b t D hind hD 𝒯 h_step_hyp_14498 ε hε
  classical
  let A := artinGaloisDef_1028 X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, polynomial_rings_le_lem_882 X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := polynomial_rings_eq_lem_4128 X.κ t
  have h_inj_hyp_40 : AlgebraicIndependent κ' t' := polynomial_rings_eq_lem_4918 X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (h_inj_hyp_40.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', h_step_hyp_23160, h_sum_hyp_218⟩ := core_arithmetic_eq_lem_3742 A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    val_fld_1434 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨h_step_hyp_23160, h_sum_hyp_218⟩ hD
  have diff_on_diff_exists_lem_8 : ∀ u : Fin b → A, ((abelianHeightsDef_608 D' u : A) : X.K) = abelianHeightsDef_608 D fun k => (u k : X.K) := by
    intro u
    unfold abelianHeightsDef_608
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  let X' : MatrixLinearNs598 𝒮 :=
    { K := A, ι := X.ι.comp (A.val : A →+* X.K), κ := κ'
      mem_iff := fun x => X.mem_iff (x : X.K)
      combinatorics_graph_eq_lem_462 := fun y hy => by
        obtain ⟨x, rfl⟩ := X.combinatorics_graph_eq_lem_462 y hy
        exact ⟨⟨x, (le_sup_left : X.κ ≤ A) ((X.mem_iff x).2 hy)⟩, rfl⟩
      fg := ⟨(Finset.univ.image t'), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := h_step_hyp_23160, dual := h_sum_hyp_218 }
  let B := {τ // τ ∈ 𝒯.filter fun τ => abelianHeightsDef_608 D τ ≠ 0}
  let ξ : B → Fin b → A := fun β k => ⟨β.1 k, h_step_hyp_14498 β.1 (Finset.mem_filter.1 β.2).1 k⟩
  have hξ : ∀ β, abelianHeightsDef_608 X'.D (ξ β) ≠ 0 := by
    intro β h
    have h' : ((abelianHeightsDef_608 D' (ξ β) : A) : X.K) = 0 := by
      rw [show abelianHeightsDef_608 D' (ξ β) = 0 from h]
      rfl
    rw [diff_on_diff_exists_lem_8] at h'
    exact (Finset.mem_filter.1 β.2).2 h'
  filter_upwards [gate 𝒮 X' B ξ hξ ε hε] with i hi
  intro τ hτ
  let c : Option Nat.Primes → B := fun w => ⟨τ w, Finset.mem_filter.2 (hτ w)⟩
  have e1 : ∀ w, X'.ι (abelianHeightsDef_608 X'.D (ξ (c w))) = X.ι (abelianHeightsDef_608 D (τ w)) := fun w => by
    show X.ι ((abelianHeightsDef_608 D' (ξ (c w)) : A) : X.K) = _
    rw [diff_on_diff_exists_lem_8]
  have e2 : ∀ w k, X'.ι (ξ (c w) k) = X.ι (τ w k) := fun _ _ => rfl
  have := hi c
  simp only [e1, e2] at this
  exact this

end Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
