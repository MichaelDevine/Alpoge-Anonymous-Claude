module
public import Mathlib.RingTheory.Nullstellensatz
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5671
open MvPolynomial AuxNs3590


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def AuxNs2595 (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem aeval_of_mvpoly_lem_14 (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    AuxNs2595 ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem AuxNs2595.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : AuxNs2595 ξ y w₁ v₁)
    (h₂ : AuxNs2595 ξ y w₂ v₂) : AuxNs2595 ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem AuxNs2595.aux_sym_191 {ξ : n → K} {y : n → E} {w : K} {v : E} (h : AuxNs2595 ξ y w v) :
    AuxNs2595 ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem AuxNs2595.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : AuxNs2595 ξ y w₁ v₁)
    (h₂ : AuxNs2595 ξ y w₂ v₂) : AuxNs2595 ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem AuxNs2595.aux_decl_130 {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : AuxNs2595 ξ y w v) (aux_sym_6589 : v ≠ 0) : AuxNs2595 ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero aux_sym_6589 hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ aux_sym_6589]⟩

private theorem aeval_of_mvpoly_lem_69 {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, AuxNs2595 ξ y (g m) (u m)) (q : MvPolynomial n E) : AuxNs2595 ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem aeval_exists_of_derivation_mvpoly_lem {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, AuxNs2595 ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v, AuxNs2595 ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : AuxNs2595 ξ y (ξ m) (y m) := by simpa using aeval_of_mvpoly_lem_14 ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((aeval_of_mvpoly_lem_14 ξ y p).mul h₂).add (hX.mul h₁)

private theorem AuxNs2595.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, AuxNs2595 ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : AuxNs2595 ξ z w v) :
    ∃ v', AuxNs2595 ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have h_step_15412 : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ h_step_15412]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (aeval_of_mvpoly_lem_69 hσ a).mul ((aeval_of_mvpoly_lem_69 hσ d).aux_decl_130 hy hd)⟩

private theorem aux_ne_zero_lem_11 [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem mvpoly_alg_hom_mem_lem_9 [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, AuxNs2595 ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases aux_sym_5952 : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := aux_sym_5952 ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply aux_sym_5952
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, aux_sym_2439⟩ := H y
        exact absurd (hy' q hq) aux_sym_2439
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem aux_eq_lem_9235 (c : S.G.AuxStruct13 S.E) : S.const S.E c = c := by
  have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (AuxStruct13.aux_lem_21389 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact AuxStruct13.AuxNs346.ext this (AuxStruct13.aux_lem_21389 c)

private theorem aux_lem_28708 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem eq_of_derivation_alg_hom_lem_4 {P : S.G.AuxStruct13 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.auxDef_5983 o ξ)
    (h_step_39708 : P.AuxNs346 ξ) {b : S.G.AuxStruct13 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.aux_sym_42 a o ξ D' = τ (S.ω.aux_sym_42 a o ξ D) := by
  have h1 := S.G.aux_lem_3786 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.eq_zero_of_derivation_lem_93 D' b) a
  change S.G.aux_sym_198 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.aux_lem_11449 S.homogeneous a (D'.restrictScalars S.k) h_step_39708 h
  have e2 := S.G.aux_lem_11449 S.homogeneous a (D.restrictScalars S.k) h_step_39708 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem eq_of_intermediate_field_derivation_lem_3 {P : S.G.AuxStruct13 K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (aux_sym_7472 : S.ω.auxDef_5983 b ξ) (h_step_39708 : P.AuxNs346 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.derivationDef_128 D P = fun a => algebraMap S.E K (v a))
    {c : S.G.AuxStruct13 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := aux_lem_28708 S τ D
  have aux_sym_1515 : ∀ a, S.ω.aux_sym_42 a b ξ D' = S.ω.aux_sym_42 a b ξ D := by
    intro a
    have h1 : S.ω.aux_sym_42 a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.aux_lem_11449 S.homogeneous a (D.restrictScalars S.k) h_step_39708 aux_sym_7472).symm
    rw [eq_of_derivation_alg_hom_lem_4 S aux_sym_7472 h_step_39708 τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have aux_sym_6647 : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ aux_sym_7472 ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := aux_sym_1515 a
    simp only [AuxNs3590.aux_sym_42, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have aux_sym_3246 : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact aux_sym_6647 m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := aux_sym_3246 (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem aux_lem_593 {P : S.G.AuxStruct13 K} {ξ : Fin (S.r + 1) → K} (h_step_39708 : P.AuxNs346 ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (h_step_29888 : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.AuxStruct13 S.E, p.AuxNs346 y ∧ y b = 1 ∧ p ∈ S.aux_sym_2671 P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [h_step_29888])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact h_step_39708.aeval_lem_2 S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hρ ⟨b, hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_39708 hp h_step_29888 hyb).2 hy⟩

private theorem mvpoly_aeval_exists_lem_4 {P : S.G.AuxStruct13 K} {ξ : Fin (S.r + 1) → K} (h_step_39708 : P.AuxNs346 ξ) {a : S.G.AuxStruct13 S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.AuxNs346 α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.AuxStruct13 S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).AuxNs346 (fun m => aeval ξ (L m)) ∧ (a + c).AuxNs346 fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) ξ α hα
  obtain ⟨J, aux_sym_5952, hc⟩ := S.aux_lem_8981 A.val Subtype.val_injective φ
  let h_step_40291 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_step_31833 : (fun l => φ (h_step_40291 l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (aux_sym_5952 P a).2 ⟨h_step_40291, h_step_39708, by rw [h_step_31833]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, aux_eq_lem_9235] at h
  obtain ⟨z, aux_sym_10234, hz2⟩ := (aux_sym_5952 _ _).1 hsum
  choose L hL using fun m => (z m).2
  have h_step_45742 : ∀ m, z m = aeval h_step_40291 (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply h_step_40291 A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact aux_sym_10234
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [h_step_45742 m, comp_aeval_apply, h_step_31833]
    rw [e]
    exact hz2

private theorem exists_of_intermediate_field_derivation_lem {P : S.G.AuxStruct13 K} (hP : S.AuxNs48 P) (H : AddSubgroup (S.G.AuxStruct13 S.E))
    (hH : S.aux_sym_2671 P = (H : Set (S.G.AuxStruct13 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (aux_sym_7472 : S.ω.auxDef_5983 b ξ) (h_step_39708 : P.AuxNs346 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', AuxNs2595 ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, h_step_27425⟩ := aux_lem_593 S h_step_39708 aux_sym_7472.1 aux_sym_7472.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose aux_sym_2268 aux_sym_572 hda h_step_1111 using fun m => hK (D (ξ m))
  obtain ⟨z, hz, h_step_18726⟩ := aux_ne_zero_lem_11 (ξ := ξ) (h := ∏ m, aux_sym_572 m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at h_step_18726
  obtain ⟨g, hg, hzb, h_step_24178⟩ := aux_lem_593 S h_step_39708 aux_sym_7472.1 aux_sym_7472.2.1 hz
  have hDz : ∀ m, ∃ v', AuxNs2595 ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (aux_sym_2268 m) / aeval z (aux_sym_572 m), aux_sym_2268 m, aux_sym_572 m, h_step_18726 m (Finset.mem_univ m), h_step_1111 m,
      div_mul_cancel₀ _ (h_step_18726 m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.aux_sym_9847 P := by
    rw [S.aux_iff_lem_1318]
    intro q hq
    rw [hH] at hq h_step_27425 h_step_24178 ⊢
    exact H.add_mem hq (H.sub_mem h_step_27425 h_step_24178)
  obtain ⟨T, hT⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hP
  let c : S.aux_sym_9847 P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have h_step_41579 : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have h_step_56018 : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, aux_sym_9303, hL2⟩ := mvpoly_aeval_exists_lem_4 S h_step_39708 hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, h_step_8996⟩ := hp.aux_lem_11091 hL2
  have h_step_47151 : aeval z (L b) ≠ 0 := by
    have h := congrFun h_step_8996 b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have h_step_33681 : (P + S.const K (p - g)).AuxNs346 fun m => τ (ξ m) := by
    rw [← h_step_41579]
    exact S.G.aux_lem_17408 S.homogeneous _ h_step_39708
  obtain ⟨w, -, hwe⟩ := aux_sym_9303.aux_lem_11091 h_step_33681
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, aux_sym_7472.2.1, map_one] at h
    exact h.symm
  have h_step_36194 : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have h_step_26793 : ∃ v', AuxNs2595 ξ z (τ (D (ξ l))) v' := by
    rw [← eq_of_intermediate_field_derivation_lem_3 S aux_sym_7472 h_step_39708 hgen D v hD τ h_step_41579, h_step_36194, Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := aeval_exists_of_derivation_mvpoly_lem D hDz (L l)
    obtain ⟨v₂, h₂⟩ := aeval_exists_of_derivation_mvpoly_lem D hDz (L b)
    have hi := (aeval_of_mvpoly_lem_14 ξ z (L b)).aux_decl_130 hz h_step_47151
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((aeval_of_mvpoly_lem_14 ξ z (L l)).mul ((hi.mul hi).aux_sym_191.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := mvpoly_aeval_exists_lem_4 S h_step_39708 hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', h_step_19339⟩ := hg.aux_lem_11091 hM2
  have h_step_54861 : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun h_step_19339 m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have h_step_44372 : (P + S.const K (-(p - g))).AuxNs346 fun m => σ (ξ m) := by
    rw [← h_step_56018]
    exact S.G.aux_lem_17408 S.homogeneous _ h_step_39708
  obtain ⟨w', -, h_step_54418⟩ := hM1.aux_lem_11091 h_step_44372
  have h_step_7585 : w' * aeval ξ (M b) = 1 := by
    have h := congrFun h_step_54418 b
    simp only [Pi.smul_apply, smul_eq_mul, aux_sym_7472.2.1, map_one] at h
    exact h.symm
  have h_step_42434 : ∀ m, AuxNs2595 ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun h_step_54418 m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [h_step_54861, hzb, mul_one]; exact hu'
    have aux_sym_7858 : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [h_step_54861, h_step_54861, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show AuxNs2595 ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left h_step_7585, mul_comm, aux_sym_7858]
    exact (aeval_of_mvpoly_lem_14 ξ y (M m)).mul ((aeval_of_mvpoly_lem_14 ξ y (M b)).aux_decl_130 hy hMb)
  obtain ⟨v₀, h₀⟩ := h_step_26793
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) h_step_42434
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem mem_of_derivation_alg_hom_lem_6 {P : S.G.AuxStruct13 K} (hP : S.AuxNs48 P) (H : AddSubgroup (S.G.AuxStruct13 S.E))
    (hH : S.aux_sym_2671 P = (H : Set (S.G.AuxStruct13 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.derivationDef_128 D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.AuxNs346 x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have h_step_39708 : P.AuxNs346 ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have h_step_29888 : ξ b = 1 := div_self hxb
  have aux_sym_7472 : S.ω.auxDef_5983 b ξ := ⟨hb, h_step_29888, fun i => h_step_39708.aeval_lem_2 S.homogeneous i⟩
  have hgen := AuxNs1802.AuxNs48.aux_sym_5582 S hP h_step_39708 h_step_29888
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact mvpoly_alg_hom_mem_lem_9 fun y hy => exists_of_intermediate_field_derivation_lem S hP H hH D v hD aux_sym_7472 h_step_39708 hgen l hy

end AuxNs3019.AuxNs3294.AuxNs5671
