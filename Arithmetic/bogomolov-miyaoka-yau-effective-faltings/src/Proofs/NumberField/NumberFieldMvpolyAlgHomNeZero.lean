import Proofs.NumberField.NumberFieldMvpolyAlgHom18
import Proofs.MvPolynomial.MvpolyAlgHomAeval4
import Proofs.Galois.GaloisIntermediateFieldNumberField31
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly74
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero6

namespace AuxNs4536.AuxNs1624.AuxNs5195

open CategoryTheory AlgebraicGeometry MonObj AuxNs3019.AuxNs3294 MvPolynomial

private theorem mvpoly_aeval_ne_zero_lem_50 (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 S.E} (hp : p ∉ S.aux_sym_2671 P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.aux_sym_2671 P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.mvpolyAevalDef_87 (S.aux_sym_2671 P) p := fun h => hp ((S.aux_iff_lem_537 P p).1 h)
  unfold AuxNs1802.mvpolyAevalDef_87 at h
  push Not at h
  exact h

theorem aux_eq_lem_15551 (S : AuxNs1802) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀} (aux_sym_5944 : S.aux_sym_2671 Z = Set.univ) {H₀ : AddSubgroup (S.G.AuxStruct13 S.E)}
    (h_step_265 : S.AuxNs3413 H₀ ⊤) : H₀ = ⊤ := by
  classical
  obtain ⟨-, hfi, -, K₁, _, _, _, _, Z₀, -, h_step_50784⟩ := h_step_265
  have hrel : H₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  have : H₀.FiniteIndex := ⟨hrel⟩
  let : Fintype (S.G.AuxStruct13 S.E ⧸ H₀) := Fintype.ofFinite _
  have h_step_23741 : ∀ c p : S.G.AuxStruct13 S.E, p ∈ S.aux_sym_2671 (Z₀ + S.const K₁ c) ↔ -c + p ∈ H₀ := by
    intro c p
    rw [AuxNs1802.IntermediateFieldNumberFieldNs34.aux_eq_lem_2865, h_step_50784]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have aux_sym_3753 : ∃ c : S.G.AuxStruct13 S.E, ∀ y, -c + y ∈ H₀ := by
    by_contra hno
    push Not at hno
    choose y hyc using hno
    choose q e hq hqc h_step_31961 using fun c => mvpoly_aeval_ne_zero_lem_50 S ((h_step_23741 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.AuxStruct13 S.E ⧸ H₀)).image Quotient.out
    have hZT : aeval Z.1.rep (∏ c ∈ T, q c) = 0 := by
      refine (S.aux_iff_lem_537 Z Z).2 (fun _ _ _ h0 => h0) _ _
        (IsHomogeneous.prod T q e fun c _ => hq c) fun p _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.AuxStruct13 S.E ⧸ H₀)))
        (hqc _ p ((h_step_23741 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    rw [map_prod, Finset.prod_eq_zero_iff] at hZT
    obtain ⟨c, -, hc⟩ := hZT
    have hmem : y c ∈ S.aux_sym_2671 Z := aux_sym_5944 ▸ Set.mem_univ _
    exact h_step_31961 c (hmem (q c) (e c) (hq c) hc)
  obtain ⟨c, hc⟩ := aux_sym_3753
  have hc0 : -c ∈ H₀ := by simpa using hc 0
  exact eq_top_iff.2 fun y _ => by simpa using H₀.add_mem (H₀.neg_mem hc0) (hc y)

theorem eq_of_number_field_alg_hom_lem_2 (aux_sym_3943 : numberFieldDef_70) (aux_sym_3527 : AuxNs2792) (presentation : AuxNs426)
    (aux_sym_7210 : AuxNs4989) (aux_sym_1024 : AuxNs2887) (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K)
    (m : ℕ) (hm : m ≠ 0) (P : A.AuxStruct13 (algebraMap K aux_sym_335)) : ∃ Q, Q ^ m = P := by
  obtain ⟨_, ⟨c⟩⟩ := aux_sym_3943 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AuxNs5806.aux_sym_356 c)
  obtain ⟨n, ρ, ω, G', f, hρ, span, closed, hΛ, hf⟩ := AuxNs5806.mvpoly_iff_lem_5 aux_sym_3527 presentation c
  have hirr := AuxNs5287.aux_lem_18445 aux_sym_7210 hρ hΛ hf
  obtain ⟨aux_sym_9700, _, _, o, ξ, h_step_52872, h_step_6532, hadj, hξ⟩ := AuxNs5287.aux_lem_9777 (E := aux_sym_335) hρ hirr
  have hgen := AuxNs5287.aux_lem_33333 (ω := ω) hρ hΛ h_step_52872 h_step_6532 hadj
    fun q e hq => AuxNs5287.aeval_iff_of_mvpoly_lem_18 hρ hirr h_step_52872 hξ hq
  have : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : AuxNs1802 :=
    { k := K, r := r, «ι» := Fin n, ρ := ρ, homogeneous := hρ, ω := ω, G := G', spanning := span
      closed := closed, E := aux_sym_335 }
  obtain ⟨K₀, _, _, _, _, Z, -, aux_sym_5944⟩ := S.aux_eq_lem_16292 aux_sym_1024 (K := aux_sym_9700) hgen
  obtain ⟨H₀, h_step_265⟩ := aux_sym_1024 S ⊤ fun p _ => AddSubgroup.mem_top p
  have htop := aux_eq_lem_15551 S aux_sym_5944 h_step_265
  obtain ⟨-, -, aux_sym_2075, -⟩ := h_step_265
  obtain ⟨s, -, hs⟩ := aux_sym_2075 m hm (f (.ofMul P)) (htop ▸ AddSubgroup.mem_top _)
  refine ⟨(f.symm s).toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← map_nsmul]
  change f.symm (m • s) = _
  rw [hs, f.symm_apply_apply]

end AuxNs4536.AuxNs1624.AuxNs5195
