module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq43
public import Proofs.NumberField.NumberFieldDerivationMvpoly24
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5895
open MvPolynomial Module

variable (S : AuxNs1802) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def intermediateFieldDef_30 : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem intermediate_field_aeval_eq_of_mvpoly_lem_2 (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (intermediateFieldDef_30 S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem intermediate_field_mem_of_derivation_lem (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem eq_of_derivation_ring_hom_lem (h_step_10666 : numberFieldDerivationMvpolyDef_2) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.intermediateFieldMvpolyAevalDef o₁ ζ)
    {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} (aux_sym_7472 : S.ω.auxDef_5983 o ξ) (hP : P.AuxNs346 ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (h_step_48668 : ∀ i, S.derivationDef_128 (D i) P = fun a => algebraMap S.E Ω (e i a)) (h_step_41247 : ∀ i, ∀ x ∈ k', D i x = 0)
    (h_step_26873 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.derivationDef_128 D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.aux_sym_125 f).AuxNs1344 o (intermediateFieldDef_30 S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (intermediateFieldDef_30 S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let aux_sym_444 := intermediateFieldDef_30 S k' ξ
  have aux_sym_398 := intermediate_field_aeval_eq_of_mvpoly_lem_2 S k' ξ f hf
  have h_step_715 : (S.ω.aux_sym_125 f).auxDef_5983 o aux_sym_444 :=
    ⟨aux_sym_7472.1, Subtype.ext aux_sym_7472.2.1, fun i => Subtype.ext ((aux_sym_398 (S.ρ i)).trans (aux_sym_7472.2.2 i))⟩
  obtain ⟨d, hd⟩ := h_step_10666 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have h_step_14463 : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ aux_sym_7472 ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have aux_sym_6589 : S.ω.aux_sym_42 a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (h_step_48668 i) a, aeval_sum_eq_of_derivation_lem S aux_sym_7472 hP]
        rfl
      rw [aux_sym_6589]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← aux_sym_398]
      exact (aeval aux_sym_444 (map f (d a l))).2
  have h_step_41128 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    intermediate_field_mem_of_derivation_lem S k' ξ (D i) (h_step_41247 i) (h_step_14463 i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, h_step_41128 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, h_step_41247 i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have h_step_709 : ∀ (E : Derivation k' K' K') a,
      (((S.ω.aux_sym_125 f).aux_sym_42 a o aux_sym_444 E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (aux_sym_444 l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.aux_sym_125 f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have h_step_33668 : ∀ p, ((aeval aux_sym_444 (map f p) : K') : Ω) = aeval ξ p := aux_sym_398
    unfold AuxNs3590.aux_sym_42
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, h_step_33668]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have h_step_23808 : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have h_step_14766 : ∀ i a, (S.ω.aux_sym_125 f).aux_sym_42 a o aux_sym_444 (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [h_step_709, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (aux_sym_444 l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← aeval_sum_eq_of_derivation_lem S aux_sym_7472 hP (D i) a, h_step_48668 i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.aux_sym_125 f).aux_sym_42 a o aux_sym_444 E
      map_add' := fun E E' => by
        funext a
        simp [AuxNs3590.aux_sym_42, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [AuxNs3590.aux_sym_42, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (h_step_14766 i (σ j)).trans ?_
      rw [h_step_23808]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have h_step_49687 : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h_step_33349 : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have aux_sym_2720 : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, h_step_41229⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := k') (C := K') (K := Ω) E
    have h_step_48226 : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) h_step_48226
    have h_step_8362 : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have h_step_8564 : ∀ s, S.derivationDef_128 D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [aeval_sum_eq_of_derivation_lem S aux_sym_7472 hP]
      refine Eq.trans ?_ (h_step_709 E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (h_step_41229 (aux_sym_444 l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [h_step_33349]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (h_step_26873 D' h_step_8362)
      rw [hD', h_step_49687] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := h_step_41229 x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [h_step_8564]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range aux_sym_444) = ⊤ :=
    aux_eq_lem_1443 K'.val aux_sym_444 fun z => z.2
  have h_step_12015 := AuxNs3590.AuxNs5043 h_step_10666 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o aux_sym_444
    h_step_715
  have h_step_508 : ∀ i a, (S.ω.aux_sym_125 f).aux_sym_42 a o aux_sym_444 (Basis.mk hli aux_sym_2720 i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact h_step_14766 i a
  have hreg : ∀ b, (S.ω.aux_sym_125 f).Λ b = ∅ → ∀ i l,
      Basis.mk hli aux_sym_2720 i (aux_sym_444 l / aux_sym_444 b) ∈ Algebra.adjoin k' (Set.range fun j => aux_sym_444 j / aux_sym_444 b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact h_step_12015 (R i) (fun a => ⟨e' i a, (h_step_14766 i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, h_step_23808] using this
  exact ⟨⟨h_step_715, hadj, n, Basis.mk hli aux_sym_2720, e', hind, h_step_508, hreg⟩, σ, h_step_23808, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end AuxNs3019.AuxNs3294.AuxNs5895
