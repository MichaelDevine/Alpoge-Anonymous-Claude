import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero20
import Proofs.LinearMap.LinIndepLinearMapIdealNeZero2
import Proofs.Localization.LocalizationAlgHomSubalgebraLe2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs5261

open aux_sym_5167.AuxNs5459

theorem of_mvpoly_poly_lem_76 (hD : algHomComplexNormDef) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : aux_sym_280 n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (h_step_23599 : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.aux_sym_8060, ‖∑ a, c a * aux_sym_636 (aux_sym_4501 (F a)) p‖ ^ 2 ≤
      B * aux_sym_1914 fun j => aux_sym_636 (aux_sym_4501 (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (aux_sym_706 : auxDef_7241 ξ t (F a0) ≠ 0)
    (hu : ∀ a, auxDef_7241 ξ t (F a) / auxDef_7241 ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (auxDef_7241 ξ t (G j) / auxDef_7241 ξ t (F a0)) < 1) : False := by
  classical
  set aux_sym_1305 := auxDef_7241 ξ t (F a0) with h_step_33558
  set u : ι → K := fun a => auxDef_7241 ξ t (F a) / aux_sym_1305 with h_step_37092
  set w : κ → K := fun j => auxDef_7241 ξ t (G j) / aux_sym_1305 with h_step_21501
  set aux_sym_444 : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with h_step_24338
  set t' : K := if t ∈ O then t else t⁻¹ with h_step_30283
  have h_step_29925 : ∀ i, aux_sym_444 i ∈ O := fun i => by
    simp only [h_step_24338]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have h_step_8390 : t' ∈ O := by
    simp only [h_step_30283]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set aux_sym_1281 : Set K := Set.range u ∪ Set.range w ∪ Set.range aux_sym_444 ∪ {t'} with h_step_27057
  set A : Subalgebra k K := Algebra.adjoin k aux_sym_1281 with h_step_53407
  have hgf : aux_sym_1281.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range aux_sym_444)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, h_step_53407, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have h_step_16159 : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact h_step_29925 i
      · rw [Set.mem_singleton_iff.1 hx]; exact h_step_8390
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have h_step_33724 : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have h_step_3140 : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have h_step_50307 : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : aux_sym_444 i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [h_step_24338] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [h_step_30283] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, aux_sym_1977, aux_sym_8602, hhx⟩ := aux_ne_zero_lem_891 A (ne_zero_of_mvpoly_subalgebra_lem aux_sym_5944 A h_step_50307 htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, aux_sym_1305, aux_sym_1305⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => h_step_16159 x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, h_step_33724 a⟩
  have hu0 : (⟨u a0, h_step_33724 a0⟩ : A) = 1 := Subtype.ext (show aux_sym_1305 / aux_sym_1305 = 1 from div_self aux_sym_706)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨aux_sym_10669, hzb⟩ := alg_hom_complex_ne_zero_of_lin_indep_lem (h_step_23599 (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := aux_sym_10669.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, h_step_3140 j⟩ = 0 := by
    intro j
    have : (⟨w j, h_step_3140 j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, h_step_31990⟩ := aux_lem_23239 (κ := κ) c (fun a => z ⟨u a, h_step_33724 a⟩) B hzb
  have h_step_34578 : (⟨h, aux_sym_1977⟩ : A) ≠ 0 := fun h0 => aux_sym_8602 (congrArg Subtype.val h0)
  obtain ⟨z', h_step_24727, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, aux_sym_1977⟩
    (Sum.elim (fun a => (⟨u a, h_step_33724 a⟩ : A)) (fun j => (⟨w j, h_step_3140 j⟩ : A))) z h_step_34578 ε hε
  obtain ⟨R, h_step_10155, h_step_54230, hR, h_step_25227⟩ := aux_lem_131 A ⟨h, aux_sym_1977⟩ h_step_34578 z' h_step_24727
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, aux_sym_1305, aux_sym_1305⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have h_step_25288 : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have h_step_41314 : t ∈ R := hxR (Sum.inr 0)
  have h_step_47674 : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have h_step_9790 : aux_sym_1305 ∈ R := hxR (Sum.inr 2)
  have h_step_1541 : aux_sym_1305⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := aux_lem_593 aux_sym_5944 R h_step_25288 h_step_41314 h_step_47674 h_step_54230
  set aux_sym_5737 := h_step_54230 ⟨aux_sym_1305, h_step_9790⟩ with h_step_16005
  have h_step_30850 : aux_sym_5737 ≠ 0 := by
    intro h0
    have h1 : (⟨aux_sym_1305, h_step_9790⟩ * ⟨aux_sym_1305⁻¹, h_step_1541⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ aux_sym_706)
    have := congrArg h_step_54230 h1
    rw [map_mul, ← h_step_16005, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have aux_sym_1515 : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), auxDef_7241 ξ t S = x * aux_sym_1305 →
      aux_sym_636 (aux_sym_4501 S) p = z' ⟨x, hx⟩ * aux_sym_5737 := by
    intro S x hx hS
    rw [← eq_of_mvpoly_poly_lem_27, hpS, ← h_step_25227, h_step_16005, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [eq_of_mvpoly_poly_lem_58, hS]
  have hFa : ∀ a, aux_sym_636 (aux_sym_4501 (F a)) p = z' ⟨u a, h_step_33724 a⟩ * aux_sym_5737 := fun a =>
    aux_sym_1515 _ _ _ (by simp [h_step_37092, div_mul_cancel₀ _ aux_sym_706])
  have h_step_26091 : ∀ j, aux_sym_636 (aux_sym_4501 (G j)) p = z' ⟨w j, h_step_3140 j⟩ * aux_sym_5737 := fun j =>
    aux_sym_1515 _ _ _ (by simp [h_step_21501, div_mul_cancel₀ _ aux_sym_706])
  have hbound := hB p hp
  simp only [hFa, h_step_26091] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, h_step_33724 a⟩ * aux_sym_5737) = (∑ a, c a * z' ⟨u a, h_step_33724 a⟩) * aux_sym_5737 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_step_36865 : (aux_sym_1914 fun j => z' ⟨w j, h_step_3140 j⟩ * aux_sym_5737) = (aux_sym_1914 fun j => z' ⟨w j, h_step_3140 j⟩) * ‖aux_sym_5737‖ ^ 2 := by
    unfold aux_sym_1914
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, h_step_36865, norm_mul, mul_pow] at hbound
  have hlt := h_step_31990 (fun a => z' ⟨u a, h_step_33724 a⟩) (fun j => z' ⟨w j, h_step_3140 j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖aux_sym_5737‖ ^ 2 := by positivity
  nlinarith

end aux_sym_5167.AuxNs5459.AuxNs5261
