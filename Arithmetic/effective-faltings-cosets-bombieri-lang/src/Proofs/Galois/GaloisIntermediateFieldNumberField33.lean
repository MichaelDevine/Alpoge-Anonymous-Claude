module
public import Proofs.Valuation.ValuationMvpolyAlgHom2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq32
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq6
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero18
public import Proofs.MvPolynomial.MvpolyPolyLinearMapMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs1476

theorem of_poly_lem_295 {Φ : Polynomial ℤ} (h : polyDef_65 Φ) {c : ℕ} (hc : c ≠ 0) :
    polyDef_65 (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem of_poly_lem_258 {Φ : Polynomial ℤ} {e e' c : ℕ} (h : aux_decl_931 e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    aux_decl_931 e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end AuxNs1476

theorem aux_lem_29769 : AuxNs1476 := by
  intro h_step_50127 h_step_14446 h_step_25942 G G' aux_sym_5952 hT h_step_41516 hTS h_step_18235 h_step_42658 h_step_23698 h_step_28865 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F h_step_8992
      h_step_33338
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hL : Lift G G' := aux_sym_5952.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.AuxNs3915 g θ := hA.1
  obtain ⟨V₁, hV₁, h_step_2956⟩ := h_step_18235 S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.aux_sym_8302
  obtain ⟨aux_sym_2701, e, he, h_step_19109⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (0 : S.G.AuxStruct13 S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, h_step_44276, hfe, hf⟩ := h_step_28865 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.fld_1642 aux_sym_2701 e he h_step_19109
  set aux_sym_10767 := G g + G g with h_step_9200
  obtain ⟨p, O, hp, hgp, h_step_7780, h_step_40064, h_step_34579, hPl⟩ := h_step_42658 aux_sym_10767 S.k S.E (V₁ ∪ V₂) (hV₁.aux_lem_9 hV₂)
  have h_step_52168 : S.AuxNs6688 O := h_step_2956 O fun t ht => h_step_34579 t (Finset.mem_union_left _ ht)
  have h_step_53130 : ∀ t ∈ V₂, t ∈ O := fun t ht => h_step_34579 t (Finset.mem_union_right _ ht)
  set g₃ := G aux_sym_10767 ^ 2 with h_step_42309
  have h_step_7247 : g ≤ g₃ := by
    have h1 := hG.aux_sym_117 g
    have h2 := hG.aux_sym_117 aux_sym_10767
    have h3 : G aux_sym_10767 ≤ G aux_sym_10767 ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have h_step_17144 : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left h_step_7780 2
  obtain ⟨V₃, hV₃, h_step_34899⟩ := hTS S g₃ θ (hA.mono h_step_7247)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with h_step_49860
  set h_step_43406 := g + aux_sym_10767 + G g₃ with h_step_23938
  have hV : AuxNs6548 h_step_43406 V := (Ψ.constants.1.aux_lem_9 (hV₁.aux_lem_9 hV₂)).aux_lem_9 hV₃
  obtain ⟨h_step_48110, h_step_43286⟩ := AuxNs1476.finrank_le_lem_46 (k := S.k) hV
  have := h_step_8992
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨h_step_32823, h_step_24448⟩ := AuxNs1476.intermediate_field_finrank_le_lem F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, h_step_1216, q, aux_sym_5010, hqp, h_step_6524⟩, h_step_40890⟩ := hPl F₁ h_step_32823
  set d := finrank ℚ S.k * finrank S.k F₁ with h_step_14440
  obtain ⟨Φ₀, h_step_53677, h_step_51900, h_step_53276⟩ := h_step_41516 S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O h_step_52168 q σ aux_sym_5010
    (hqp.trans (Nat.le_add_left _ _)) h_step_6524
  have h_step_39843 : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have h_step_37408 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have h_step_18905 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    h_step_37408 τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.AuxStruct13 S.E, p ^ 2 • u = 0 → S.aux_sym_47 τ u = u := by
    intro τ hτ u hu
    refine AuxNs2317.eq_of_galois_intermediate_field_lem S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (h_step_34899 (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) h_step_17144 hu hy hc l))))
  set A : Set (S.G.AuxStruct13 S.E) := {z | ∃ w, z.AuxNs346 w ∧ AuxNs1889 (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.aux_sym_47 τ (m • z) = m • z} with h_step_53407
  have h_step_50700 : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.aux_sym_47 τ z ∈ A := by
    rintro τ hτ h_step_34913 z ⟨w, hw, hgen, m, hm, h_step_51707⟩
    obtain ⟨h1, h2⟩ := AuxNs1476.of_alg_hom_finset_lem_10 S Ψ.sized (fun x =>
        (Ψ.aux_sym_3575 τ h_step_34913 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, h_step_51707 τ hτ]
    exact h_step_51707 τ' hτ'
  have h_step_44503 : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.aux_sym_47 τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, h_step_51707⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, h_step_51707 τ hτ, sub_self]⟩
  have h_step_21305 : G^[6] (G g₃) ≤ G' g := by
    have h1 : aux_sym_10767 ≤ G^[2] g := hG.aux_sym_266 (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.aux_le_lem_6 (hG.aux_sym_32 (i := 3) (hG.aux_le_lem_6 h1)
      ((hG.aux_le_lem_4309 g).trans' (by norm_num) |>.trans (hG.aux_sym_3857 (by norm_num) le_rfl)))
    exact hL.le (hG.aux_le_lem_9759 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.AuxStruct13 S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', h_step_41060, -⟩ u hpu hxu
    have h_step_37386 := AuxNs1476.mem_of_finset_lem_64 S Ψ.sized hw' h_step_41060
    have hloc : x + u ∈ S.aux_sym_2671 P := by
      have h := (S.aux_iff_lem_1318 P _).1 (Ψ.le (neg_mem hxu)) x' h_step_37386
      convert h using 1
      abel
    obtain ⟨aux_sym_1749, -, h_step_51704⟩ := (AuxNs3590.AuxStruct13.aux_lem_21389 u).aux_lem_175
    have hc := (AuxNs3590.AuxStruct13.aux_lem_21389 u).smul (inv_ne_zero h_step_51704)
    have hcb : ((u.1.rep aux_sym_1749)⁻¹ • u.1.rep) aux_sym_1749 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_step_51704]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans h_step_17144
    have h_step_5169 := h_step_34899 p u _ aux_sym_1749 hp.ne_zero hpg hpu hc hcb
    have hstab := AuxNs1476.mem_of_finset_lem_34 S hG hT h_step_23698 hS
      (h_step_7247.trans (hG.aux_sym_117 g₃).le) Ψ.sized hw (hgen.mono h_step_21305) hc (fun l => hV₃.2 _ (h_step_5169 l)) hloc
    obtain ⟨aux_sym_1930, h_step_17496, h_step_37068⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.aux_sym_117 g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt aux_sym_1930 (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (h_step_37068 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ auxDef_824 O 1 τ} with h_step_23368
  have aux_sym_7472 : ∀ τ ∈ I, ∀ z ∈ A, S.aux_sym_47 τ z - z ∈ Ψ.H := by
    rintro τ ⟨h_step_33145, h_step_55849⟩
    exact AuxNs1476.mem_of_alg_hom_prime_lem S h_step_50127 h_step_14446 h_step_25942 hΛ h_step_52168 hp h_step_40064
        Ψ.aux_sym_1817 h_step_55849
      (fun b => (Ψ.aux_sym_3575 τ (h_step_18905 τ h_step_33145) b).2) (hp2 τ h_step_33145) (h_step_50700 τ (h_step_39843 h_step_33145) (h_step_18905 τ h_step_33145))
      (h_step_44503 τ (h_step_39843 h_step_33145)) hsep
  have h_step_10179 : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          auxDef_824 O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ h_step_55849 => ha τ ⟨hτ, h_step_55849⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have h_step_44751 : algHomDef_112 O p I := by
    unfold algHomDef_112
    rw [h_step_10179]
    exact Set.finite_of_encard_le_coe h_step_40890
  have h_step_10229 : h_step_44751.toFinset.card ≤ d + 1 :=
    AuxNs1476.card_le_lem_308 h_step_44751 (by rw [h_step_10179]; exact h_step_40890)
  have h_step_32639 : ∀ l, e l ∈ O := fun l => h_step_53130 _ (h_step_44276 l).1
  let C : AuxNs6531.AuxStruct121 S O :=
    { o := aux_sym_2701, e, aux_sym_9201 := he, fld_1846 := h_step_19109, integral := h_step_32639, add :=
        (h_step_14446 S O h_step_52168).1 aux_sym_2701 e he h_step_19109 h_step_32639 }
  let R : AuxNs6531.AuxNs361 S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => h_step_53130 _ ((h_step_44276 l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.aux_sym_117 g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    AuxNs2317.aux_eq_lem_9859 O hp h_step_40064 (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have h_step_46952 : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => h_step_37408 τ hτ _ (h_step_46952 _ ((h_step_44276 l).2 m)), fun l => h_step_37408 τ hτ _ (h_step_46952 _
        (h_step_44276 l).1)⟩
  have h_step_25326 : finrank S.k F₁ ≤ g * h_step_43406 ^ h_step_43406 := h_step_24448.trans (Nat.mul_le_mul h_step_33338 h_step_43286)
  have h_step_27260 : d ≤ g * (g * h_step_43406 ^ h_step_43406) :=
    Nat.mul_le_mul (AuxNs1476.finrank_le_lem_45 hS) h_step_25326
  have aux_sym_8407 : aux_sym_10767 ≤ G^[2] g := hG.aux_sym_266 (i := 1) le_rfl le_rfl
  have aux_sym_6691 : G aux_sym_10767 ≤ G^[3] g := hG.aux_le_lem_6 aux_sym_8407
  have aux_sym_5404 : g₃ ≤ G^[4] g := hG.aux_sym_32 (i := 3) aux_sym_6691
    ((hG.aux_le_lem_4309 g).trans' (by norm_num) |>.trans (hG.aux_sym_3857 (by norm_num) le_rfl))
  have aux_sym_9087 : G g₃ ≤ G^[5] g := hG.aux_le_lem_6 aux_sym_5404
  have aux_sym_7089 : g + aux_sym_10767 ≤ G^[5] g := hG.up (hG.aux_sym_266 (i := 2) (hG.aux_sym_582 2 g) aux_sym_8407) (by norm_num)
  have aux_sym_4226 : h_step_43406 ≤ G^[6] g := hG.aux_sym_266 aux_sym_7089 aux_sym_9087
  have aux_sym_3940 : h_step_43406 ^ h_step_43406 ≤ G^[7] g := hG.aux_sym_32 aux_sym_4226 aux_sym_4226
  have h_step_40029 : g * h_step_43406 ^ h_step_43406 ≤ G^[8] g := hG.aux_sym_351 (hG.up (hG.aux_sym_582 7 g) le_rfl) aux_sym_3940
  have aux_sym_1136 : d ≤ G^[9] g := h_step_27260.trans (hG.aux_sym_351 (hG.aux_sym_582 8 g) h_step_40029)
  have h_step_54903 : p ^ d ≤ G^[10] g := hG.aux_sym_32 (hG.up (h_step_7780.trans aux_sym_6691) (by norm_num)) aux_sym_1136
  have aux_sym_3650 : G (g + p ^ d) ≤ G^[12] g := hG.aux_le_lem_6 (hG.aux_sym_266 (hG.aux_sym_582 10 g) h_step_54903)
  have aux_sym_10300 : p ^ h_step_44751.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.aux_le_lem_9459 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos h_step_10229).trans
      (hG.aux_sym_32 (i := 10) (hG.up (h_step_7780.trans aux_sym_6691) (by norm_num)) (hG.aux_sym_266 aux_sym_1136 h1))
  have aux_sym_6889 : n * p ^ h_step_44751.toFinset.card ≤ G^[12] g :=
    hG.aux_sym_351 (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up aux_sym_10300 (by norm_num))
  refine ⟨V, σ, (R.n * p ^ h_step_44751.toFinset.card) • Φ₀, hV.mono (hL.le aux_sym_4226 (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), h_step_39843 h_step_1216, h_step_37408 σ h_step_1216, ?_,
        ?_, ?_⟩
  · exact AuxNs1476.of_poly_lem_295 h_step_53677 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact AuxNs1476.of_poly_lem_258 h_step_51900 (hL.le aux_sym_3650 (by norm_num)) (hL.le
      (hG.aux_sym_351 aux_sym_6889 aux_sym_3650) (by norm_num))
  · intro x w m hxw hgen hm hfix τ h_step_15022 h_step_34913
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have h_step_45537 : ∀ t ∈ Ψ.V, τ t = t := fun t ht => h_step_34913 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact AuxNs1476.poly_card_mem_of_alg_hom_lem S h_step_50127 h_step_14446 h_step_52168 hp h_step_40064 R rfl hunit I hI h_step_44751 σ Φ₀
        h_step_53276
      (h_step_50700 σ (h_step_39843 h_step_1216) (h_step_18905 σ h_step_1216)) aux_sym_7472 hx (h_step_50700 τ h_step_15022 h_step_45537 x hx) (h_step_44503 τ h_step_15022 x hx)

end AuxNs3019.AuxNs3294
