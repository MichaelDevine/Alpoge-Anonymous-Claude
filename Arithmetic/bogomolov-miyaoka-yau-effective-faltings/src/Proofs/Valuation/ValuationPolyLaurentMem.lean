import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5066

open Polynomial

theorem of_alg_hom_lem_50 {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ aux_sym_354 R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, aux_sym_398⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact aux_sym_398
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem aux_sym_8657 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ aux_sym_354 R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem aux_sym_59 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem aux_lem_65 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem aux_lem_28973 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem eq_of_laurent_lem_23 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end AuxNs5066

open AuxNs5066 in
theorem AuxNs5066 : auxDef_9044 := by
  intro hB h_step_49945 h_step_46499 h_step_41516 hV h_step_6722 h_step_15831 hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, aux_sym_5952, hfin, hunr⟩ := hW
  obtain ⟨h_step_1592, hoff, h_step_26621⟩ := hfoc
  have h_step_39986 := hB.words' F P.C
  have hgen : auxDef_11259 F P.C.field P.C.aux_sym_2928 := h_step_39986.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have h_step_1004 : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at h_step_26621; exact lt_irrefl _ h_step_26621
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨aux_sym_6778, -, h_step_55472⟩ := h_step_49945 F P.C.field P.C.aux_sym_2928 j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.aux_sym_1572 (↥O) P.C.field φ h_step_1004
  have aux_sym_1427 := h_step_46499 F P.C.field P.C.aux_sym_2928 w O j hO hgen ht V φ h_step_1592
  obtain ⟨hpr, aux_sym_4595⟩ := hB.aux_sym_4605 (↥O) P.C.field φ G h_step_1004
  have h_step_1824 := hpr fun ψ h => (aux_sym_1427 ψ h).2
  have h_step_35302 := aux_sym_4595 fun ψ h => (aux_sym_1427 ψ h).1
  obtain ⟨i, hpb, hgi⟩ := h_step_6722 F P.C O φ G aux_sym_6778
  obtain ⟨h_step_23463, -, aux_sym_3318, s, hs⟩ :=
    h_step_41516 F P.C.field P.C.aux_sym_2928 w O j hO hgen ht V φ ⟨h_step_1592, hoff, h_step_26621⟩
  obtain ⟨h_step_18509, e, he⟩ := hB.aux_sym_9771 F P.C
  have h_step_10076 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = aux_sym_5398 y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have aux_sym_9897 : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => aux_lem_65 _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (aux_sym_354 O (φ : P.C.field) ⧸ J) := by
    have h_step_44887 : Submodule.torsion O (aux_sym_354 O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, aux_sym_5952]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [aux_sym_5952] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [h_step_10076 y Q hy] at h ⊢
      have h2 : ((a • b : aux_sym_354 O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (aux_sym_354 O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr h_step_44887
    have : Module.Free O (aux_sym_354 O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (aux_sym_354 O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : aux_sym_354 O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [eq_of_laurent_lem_23 j h_step_1004]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, aux_sym_5944⟩ := hGE O P.C.field φ G J s h_step_1004 hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, h_step_35302, h_step_1824, hpb, hz, hzt, ?_⟩
  set K := P.C.field with h_step_23840
  have hx : ∀ f, f ∈ (e P.x.aux_decl_415).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.aux_decl_415).1]; exact Iff.rfl)).symm
  have h_step_54569 : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have h_step_53332 := hB.aux_sym_2113 F K P.C.aux_sym_2928 j hgen ht
  have h_step_54247 : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.aux_decl_415 := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact h_step_53332.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have h_step_9063 : ∀ y : P.C.X, y ≠ P.x.aux_decl_415 → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (h_step_54247 y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [aux_sym_5944]
  have hgp := h_step_15831 F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, h_step_15218, hyp⟩ | ⟨p, aux_sym_2720, hyp⟩)
    · right
      obtain ⟨h_step_28984, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (aux_sym_354 O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := aux_lem_28973 _ _
          (fun f hf => of_alg_hom_lem_50 _ (h_step_54569 y') (h_step_9063 y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ h_step_15218
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [aux_sym_5952]
        rintro Q ⟨y', hy', hQ⟩
        rw [h_step_10076 y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.aux_decl_415 := fun h => P.off (h ▸ hy')
      have hφ' := h_step_9063 y' hne'
      have hfd := (hB.aux_sym_6575 F K h_step_18509).1 φ aux_sym_6778
      obtain ⟨-, h_step_21187, hden, -, -⟩ := hB.closure F K φ aux_sym_6778 hfd
      have h_step_18334 : IsDedekindDomain (aux_sym_354 F (φ : K)).toSubring := h_step_21187
      have h_step_14418 : IsFractionRing (aux_sym_354 F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have h_step_54585 : c ∈ aux_sym_354 F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, h_step_54585⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have h_step_44758 := (hB.aux_sym_4512 K (aux_sym_354 F (φ : K)).toSubring h_step_18334 h_step_14418).2.2
      have h_step_25723 : ((aux_sym_354 F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => of_alg_hom_lem_50 _ (e y).2 h_step_28984 hf
      have h_step_24979 : ((aux_sym_354 F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => of_alg_hom_lem_50 _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, aux_sym_799, htf⟩ := (h_step_44758 (e y).1 h_step_25723).1 f hf
        obtain ⟨a, ha0, hat⟩ := aux_sym_3318 t htA
        have h_step_27332 : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [aux_sym_9897, map_mul, hvc y _ h_step_27332, one_mul, aux_sym_799] at h3
          exact lt_irrefl _ h3
        rw [aux_sym_9897, map_mul, hvc y' _ h_step_27332, one_mul] at hnot
        have aux_sym_9449 : t ≠ 0 := by rintro rfl; simp at aux_sym_799
        have h_step_5118 : t ∈ (e y').1 := h_step_24979 htA
        have h_step_46994 : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr h_step_5118) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, h_step_46994, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact h_step_24979 htf
      have h_step_40642 : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have h_step_19053 : (e y).1 ≠ ⊤ := fun h => h_step_40642 (top_le_iff.mp (h ▸ hle))
      have aux_sym_8282 := ((h_step_44758 (e y).1 h_step_25723).2 h_step_19053).2
      have h_step_698 : (e y).1 = (e y').1 := by
        by_contra hneq
        exact h_step_40642 (aux_sym_8282.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext h_step_698)]
      exact hy'
    · left
      obtain ⟨h_step_28984, hpW⟩ := (hgp.2 p).mp hyp
      by_contra aux_sym_8036
      have hb : (φ : K)⁻¹ ∈ aux_sym_354 O (φ : K)⁻¹ := aux_sym_8657 _
      have h1 := (hpW ⟨_, hb⟩).mp (aux_sym_2720 (hs0 ⟨_, hb⟩ rfl))
      rw [aux_sym_59 _ (inv_ne_zero h_step_1004), inv_inv] at h1
      exact h1 (h_step_9063 y aux_sym_8036)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.aux_decl_415).1 := by
        rw [hx, eq_of_laurent_lem_23 j h_step_1004]; omega
      obtain ⟨p, hp⟩ := aux_lem_28973 _ _ (fun f hf => of_alg_hom_lem_50 _ (h_step_54569 _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases aux_sym_989 : (b : K) = 0
      · rw [aux_sym_989, map_zero]; exact zero_lt_one
      rw [aux_sym_59 _ aux_sym_989, hx, eq_of_laurent_lem_23 j aux_sym_989, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h_step_13812 : j b ≠ 0 := (map_ne_zero j).mpr aux_sym_989
        apply h_step_13812
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have aux_sym_8036 : y ≠ P.x.aux_decl_415 := fun h => P.off (h ▸ hy)
      have h_step_28984 := h_step_9063 y aux_sym_8036
      obtain ⟨p, hp⟩ := aux_lem_28973 _ _ (fun f hf => of_alg_hom_lem_50 _ (h_step_54569 y) h_step_28984 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨h_step_28984, hp⟩⟩
      intro f hf
      rw [hp]
      exact (aux_sym_5952 f).mp hf _ ⟨y, hy, (he y).1⟩


end aux_sym_5167.AuxNs2369
