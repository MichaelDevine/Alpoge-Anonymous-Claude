module
public import Proofs.Valuation.ValuationMvpolySubmoduleNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs1386
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem localization_eq_of_alg_hom_lem {T : AuxNs3260 ρ} {t : ℕ} (E : AuxNs3328 T t) {B : Type} [CommRing B]
    [Algebra k B] (P : E.aux_sym_3628 B)
    (aux_sym_6395 : ∀ b : B, (∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), E.proj (E.map ψ P) = 0 →
      ψ b = 0) → b = 0)
    (h : B) [Nontrivial (Localization.Away h)] {j : Fin (r + 1)} {z : Fin (r + 1) → Localization.Away h}
    (hz : T.aux_sym_6738 (E.proj (E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P)) j z) :
    ∃ v : Fin t → (Localization.Away h)ˣ,
      E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P = E.aux_sym_2624 (.ofMul v) := by
  set ι := IsScalarTower.toAlgHom k B (Localization.Away h)
  have h_step_16375 : ∀ (L : Type) [Field L] [Algebra k L] (ψ : Localization.Away h →ₐ[k] L),
      E.proj (E.map (ψ.comp ι) P) = 0 → T.aux_sym_6738 (0 : T.aux_sym_3628 L) j fun l => ψ (z l) := by
    intro L _ _ ψ hψ
    have h1 := T.aux_sym_8828 ψ hz
    rwa [← E.proj_map, E.map_map, hψ] at h1
  have hlift : ∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), ψ h ≠ 0 →
      ∃ ψ' : Localization.Away h →ₐ[k] L, ψ'.comp ι = ψ := by
    intro L _ _ ψ hh
    exact ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (f := ψ) (isUnit_iff_ne_zero.2 hh),
      AlgHom.ext fun b => by simp [ι, IsLocalization.Away.lift_eq]⟩
  have aux_sym_8602 : h ≠ 0 := by
    intro h0
    have : (0 : B) ∈ Submonoid.powers h := ⟨1, by simp [h0]⟩
    exact not_subsingleton _ (IsLocalization.subsingleton (S := Localization.Away h) this)
  obtain ⟨L, _, _, ψ, hψ, h_step_31336⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ψ : B →ₐ[k] L),
      E.proj (E.map ψ P) = 0 ∧ ψ h ≠ 0 :=
    by_contra fun hno => aux_sym_8602 (aux_sym_6395 h fun L _ _ ψ hψ => by_contra fun aux_sym_8036 =>
      hno ⟨L, inferInstance, inferInstance, ψ, hψ, aux_sym_8036⟩)
  obtain ⟨ψ', hψ'⟩ := hlift L ψ h_step_31336
  have h_step_43243 := h_step_16375 L ψ' (by rw [hψ']; exact hψ)
  have hj : T.AuxStruct170 j := T.aux_sym_4741 h_step_43243
  obtain ⟨j₀, e, he⟩ := T.cover (0 : T.aux_sym_3628 k)
  have h_step_54970 : e j ≠ 0 := by
    intro h_step_54970
    have h_step_47537 := T.aux_sym_8828 (Algebra.ofId k L) he
    rw [map_zero] at h_step_47537
    have h2 := congrFun (T.fld_2793 h_step_47537 h_step_43243) j₀
    have h3 := (T.aux_sym_4737 h_step_47537).1
    simp only [Algebra.ofId_apply, h_step_54970, map_zero, Pi.smul_apply, smul_eq_mul, zero_mul] at h2 h3
    rw [h2] at h3
    exact zero_ne_one h3
  have aux_sym_7719 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) j ((e j)⁻¹ • e) := T.smul hj he (inv_mul_cancel₀ h_step_54970)
  have h_step_8231 : ∀ l, z l = algebraMap k _ (((e j)⁻¹ • e) l) := by
    intro l
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, ha⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers h) (z l - algebraMap k _ (((e j)⁻¹ • e) l))
    dsimp only at ha
    have h_step_37184 : a * h = 0 := aux_sym_6395 _ fun L _ _ ψ hψ => by
      by_cases h_step_31336 : ψ h = 0
      · rw [map_mul, h_step_31336, mul_zero]
      obtain ⟨ψ', hψ'⟩ := hlift L ψ h_step_31336
      have h_step_47537 := T.aux_sym_8828 (Algebra.ofId k L) aux_sym_7719
      rw [map_zero] at h_step_47537
      have h2 := congrFun (T.fld_2793 (h_step_16375 L ψ' (by rw [hψ']; exact hψ)) h_step_47537) l
      rw [(T.aux_sym_4737 hz).1, map_one, one_smul] at h2
      have h3 : ψ' (IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) = 0 := by
        rw [ha, map_sub, h2, AlgHom.commutes, Algebra.ofId_apply, sub_self]
      have h4 := congrArg ψ' (IsLocalization.mk'_spec (Localization.Away h) a
        (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
      rw [map_mul, h3, zero_mul] at h4
      rw [map_mul, ← hψ', AlgHom.comp_apply]
      change ψ' (algebraMap B _ a) * _ = 0
      rw [← h4, zero_mul]
    rw [← sub_eq_zero, ← ha, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨h, Submonoid.mem_powers h⟩, by rw [mul_comm]; exact h_step_37184⟩
  have h_step_15414 : T.aux_sym_6738 (0 : T.aux_sym_3628 (Localization.Away h)) j z := by
    have h1 := T.aux_sym_8828 (Algebra.ofId k (Localization.Away h)) aux_sym_7719
    rw [map_zero] at h1
    rwa [show z = fun l => Algebra.ofId k _ (((e j)⁻¹ • e) l) from funext fun l => by
      rw [h_step_8231 l, Algebra.ofId_apply]]
  obtain ⟨v, aux_sym_6589⟩ := (E.exact _).1 (T.ext hz h_step_15414)
  exact ⟨Additive.toMul v, aux_sym_6589.symm⟩

theorem alg_hom_finset_mem_of_mvpoly_lem_2 {T : AuxNs3260 ρ} {t : ℕ} (E : AuxNs3328 T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : AuxNs3260 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.aux_sym_3628 R ≃+ T'.aux_sym_3628 R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.aux_sym_3628 R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (o : Fin (r' + 1)) (y : Fin (r' + 1) → L),
      T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := by
  classical
  suffices H : ∀ o, ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O by
    choose T₀ hT₀ using H
    exact ⟨Finset.univ.biUnion T₀, fun L _ _ O hO u o y hy h_step_33697 => hT₀ o L O
      (fun c hc => hO c (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, hc⟩)) u y hy h_step_33697⟩
  intro o
  by_cases ho : T'.AuxStruct170 o
  swap
  · exact ⟨∅, fun L _ _ O _ u y hy => absurd (T'.aux_sym_4741 hy) ho⟩
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Ideal (MvPolynomial (Fin (r' + 1)) k), ∀ p, p ∈ J ↔
      ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
        T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) o y → aeval y p = 0 :=
    ⟨{ carrier := {p | ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
          T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) o y → aeval y p = 0}
       add_mem' := fun ha hb L _ _ u y hy => by rw [map_add, ha L u y hy, hb L u y hy, add_zero]
       zero_mem' := fun L _ _ u y hy => map_zero _
       smul_mem' := fun c p hp L _ _ u y hy => by rw [smul_eq_mul, map_mul, hp L u y hy, mul_zero] },
      fun _ => Iff.rfl⟩
  let π : MvPolynomial (Fin (r' + 1)) k →ₐ[k] MvPolynomial (Fin (r' + 1)) k ⧸ J := Ideal.Quotient.mkₐ k J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k J
  have h_step_37995 : ∀ p, aeval (fun l => π (X l)) p = π p := fun p => (DFunLike.congr_fun (aeval_unique π) p).symm
  have h_step_12634 : ∀ p, π p = 0 ↔ ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) o y → aeval y p = 0 := fun p => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, aux_sym_5952]
  obtain ⟨PB, h_step_55255⟩ := T'.aux_sym_4273 (x := fun l => π (X l)) ho
    (by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, h_step_12634]
      intro L _ _ u y hy
      simp [(T'.aux_sym_4737 hy).1])
    (fun i => by
      rw [h_step_37995, h_step_12634]
      intro L _ _ u y hy
      exact (T'.aux_sym_4737 hy).2 i)
  set P := (φ _).symm PB
  have hψ : ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) o y →
      ∃ ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L, (∀ p, ψ (π p) = aeval y p) ∧
        E.map ψ P = E.aux_sym_2624 (.ofMul u) := by
    intro L _ _ u y hy
    let ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L :=
      Ideal.Quotient.liftₐ J (aeval y) fun p hp => (aux_sym_5952 p).1 hp L u y hy
    have h_step_27534 : ∀ p, ψ (π p) = aeval y p := fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J (aeval y) fun p hp => (aux_sym_5952 p).1 hp L u y hy) p
    refine ⟨ψ, h_step_27534, (φ L).injective ?_⟩
    rw [hφ, show φ _ P = PB from (φ _).apply_symm_apply PB]
    have h1 := T'.aux_sym_8828 ψ h_step_55255
    rw [show (fun l => ψ (π (X l))) = y from funext fun l => by rw [h_step_27534, aeval_X]] at h1
    exact T'.ext h1 hy
  have aux_sym_6395 : ∀ b : MvPolynomial (Fin (r' + 1)) k ⧸ J, (∀ (L : Type) [Field L] [Algebra k L]
      (ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L), E.proj (E.map ψ P) = 0 → ψ b = 0) → b = 0 := by
    intro b hb
    obtain ⟨p, rfl⟩ := hπ b
    rw [h_step_12634]
    intro L _ _ u y hy
    obtain ⟨ψ, h_step_27534, h_step_29585⟩ := hψ L u y hy
    rw [← h_step_27534]
    exact hb L ψ (by rw [h_step_29585]; exact (E.exact _).2 ⟨_, rfl⟩)
  obtain ⟨n, c, h, j, hch, hz⟩ := aux_lem_19667 T (E.proj P)
  choose z hz using hz
  have aux_sym_6589 : ∀ i, ∃ v : Fin t → (Localization.Away (h i))ˣ, Nontrivial (Localization.Away (h i)) →
      E.map (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) P = E.aux_sym_2624 (.ofMul v) := by
    intro i
    by_cases hn : Nontrivial (Localization.Away (h i))
    · haveI := hn
      obtain ⟨v, aux_sym_6589⟩ := localization_eq_of_alg_hom_lem E P aux_sym_6395 (h i) (by rw [E.proj_map]; exact hz i)
      exact ⟨v, fun _ => aux_sym_6589⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' hn⟩
  choose v aux_sym_6589 using aux_sym_6589
  choose a ha using fun i m => aux_lem_4706 (C := Localization.Away (h i)) (h i) ((v i m : Localization.Away (h i)))
  choose a' ha' using fun i m => aux_lem_4706 (C := Localization.Away (h i)) (h i)
    (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i))
  obtain ⟨T₀, hT₀⟩ := alg_hom_finset_mem_of_mvpoly_lem π hπ (Finset.univ.image c ∪ Finset.univ.image h ∪
    Finset.univ.biUnion fun i => Finset.univ.image (a i) ∪ Finset.univ.image (a' i))
  refine ⟨T₀, fun L _ _ O hO u y hy h_step_33697 m => ?_⟩
  obtain ⟨ψ, h_step_27534, h_step_29585⟩ := hψ L u y hy
  have hF := hT₀ L O hO ψ (fun l => by rw [h_step_27534, aeval_X]; exact h_step_33697 l)
  have hc : ∀ i, ψ (c i) ∈ O := fun i => hF _ (by simp)
  have hh : ∀ i, ψ (h i) ∈ O := fun i => hF _ (by simp)
  have hai : ∀ i m, ψ (a i m) ∈ O ∧ ψ (a' i m) ∈ O := fun i m =>
    ⟨hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)),
     hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))⟩
  obtain ⟨i, aux_sym_8999, h_step_9622⟩ := ne_zero_of_sum_lem_2 O hc hh (by simpa using congrArg ψ hch)
  let ψ' : Localization.Away (h i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (h i)) (h i) (f := ψ) (isUnit_iff_ne_zero.2 aux_sym_8999)
  have hcomp : ∀ b, ψ' (algebraMap _ (Localization.Away (h i)) b) = ψ b := fun b => by
    simp [ψ', IsLocalization.Away.lift_eq]
  haveI : Nontrivial (Localization.Away (h i)) := ψ'.toRingHom.domain_nontrivial
  have hu : E.aux_sym_2624 (.ofMul u) = E.map ψ' (E.aux_sym_2624 (.ofMul (v i))) := by
    rw [← aux_sym_6589 i ‹_›, E.map_map, ← h_step_29585,
      show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) = ψ from AlgHom.ext fun b => hcomp b]
  rw [E.alg_hom_fld_16] at hu
  have hum := congrFun (Additive.ofMul.injective (E.fld_2189 hu)) m
  have hv1 : ψ' (v i m : Localization.Away (h i)) ∈ O := ha i m L O ψ'.toRingHom
    (by simpa [hcomp] using (hai i m).1) (by simpa [hcomp] using h_step_9622)
  have aux_sym_3543 : ψ' (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i)) ∈ O :=
    ha' i m L O ψ'.toRingHom (by simpa [hcomp] using (hai i m).2) (by simpa [hcomp] using h_step_9622)
  refine ⟨?_, ?_⟩
  · rw [hum]
    exact hv1
  · rw [← Units.val_inv_eq_inv_val, hum, Units.coe_map_inv]
    exact aux_sym_3543

end AuxNs1386
end AuxNs3019.AuxNs3294
