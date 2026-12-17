import Proofs.General.Subgroup7
import Proofs.MvPolynomial.MvpolyIdealComplex3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq4
import Proofs.Complex.SubgroupComplexIUnion2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.X
open aux_sym_9078 MvPolynomial aux_sym_5125
variable {g M : ℕ}

theorem aux_lem_24870 {ι : Type} {δ : ℕ} (Z : ι → Set (aux_sym_3628 g)) (h : ∀ i, complexDef_231 Set.univ M δ (Z i)) (s : Finset ι) :
    complexDef_231 Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', aux_sym_8407, aux_sym_6691⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, aux_sym_6691]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, aux_sym_1112⟩ := (a1 P hP).1
      obtain ⟨n, n1, aux_sym_6544⟩ := (aux_sym_8407 Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, aux_sym_1112.mul aux_sym_6544⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem of_subgroup_lem_2 (f : aux_sym_4831) {𝒯} (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : ∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : aux_sym_6058 R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (aux_sym_3628 g)} (hW : auxDef_14139 (aux_sym_4531 Γ) W)
    (hd : mvpolyComplexDef_10 Set.univ M (dim (aux_sym_4531 Γ) W) ω W) : complexDef_231 Set.univ M (aux_sym_8248 12 R) W := by
  classical
  have hno := (f.fld_1818 _ _ _ _ _ (f.fld_1549 g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, aux_sym_446, hinv, -, -⟩ := f.fld_1605 g M 𝒯 hl
  have ia : aux_sym_779.subgroupDef_46 (fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) Γ (aux_sym_5808 g) := fun τ hτ =>
    ⟨aux_eq_lem_2299 f.fld_1768 τ, fun γ _ => ⟨aux_sym_9938 f.fld_1768 γ hτ, fun δ _ => aux_eq_lem_2185 f.fld_1768 δ γ hτ⟩⟩
  have aux_sym_6762 : aux_sym_779.subgroupComplexDef (fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) Γ (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) := fun W hW =>
    ⟨eq_of_subgroup_lem_24 f.fld_1768 hidx hinv Γ hW, fun γ _ => aux_sym_446 γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := aux_sym_779.aux_eq_lem_5853 (f.fld_2251 g M 𝒯 hl Γ hΓ) f.fld_1254 hno ia aux_sym_6762 hW
  have hs := aux_sym_779.aux_subset_lem_65 hY.1
  have e : dim (aux_sym_4531 Γ) _ = U.aux_sym_3558 M Y := aux_sym_779.aux_eq_lem_2910 (f.fld_2251 g M 𝒯 hl Γ hΓ) f.fld_1254 hno ia aux_sym_6762 hY
  rw [e] at hd
  have c := U.AuxNs4361.aux_lem_28792 f.fld_917 f.fld_710 f.fld_1818 f.fld_1549 hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, aux_sym_838, aux_sym_2364⟩ := hd c
    exact ⟨n, P, p1, p2, aux_sym_838, fun τ h => aux_sym_2364 τ (aux_sym_779.aux_sym_11011 ia hs h)⟩
  have := Fintype.ofFinite (aux_sym_5458 g ⧸ aux_sym_472 g M)
  have st : ∀ s ∈ aux_sym_472 g M, ∀ τ ∈ Y, aux_sym_47 s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := aux_lem_24870 (fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => aux_sym_47 q.out.1 '' Y) (fun q => aux_lem_26985 f.fld_1605 f.fld_1768 hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.aux_sym_224 ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (aux_le_lem_3293 f.fld_1605 f.fld_1768 hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.aux_decl_256 hM) (Le.mul (j := 7) .aux_sym_373 (Le.pow (j := 5) (.aux_decl_256 hM') .aux_sym_373)))
      (.aux_decl_256 hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← aux_eq_lem_2185 f.fld_1768 _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, aux_eq_lem_2185 f.fld_1768 _ _ (hs h')]⟩

theorem aux_lem_17326 (f : aux_sym_4831) (hg : auxDef_1748) (h : AuxNs2938) : subgroupDef_13 :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  of_subgroup_lem_2 f (hg g M h0 h1).aux_sym_5190 hΓ (ω := aux_sym_1797 g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, aux_sym_838, aux_sym_2364⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨aux_sym_838.1, fun _ => trivial⟩, aux_sym_2364⟩

end aux_sym_3620.X
