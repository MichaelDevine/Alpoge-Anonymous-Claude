module
public import Proofs.Derivation.DerivationKaehlerMvpoly2
public import Proofs.Derivation.DerivationMatrixDet21
public import Proofs.Measure.MeasureDerivationMatrix
public import Proofs.Measure.MeasureDerivationMvpolyMem
public import Proofs.MvPolynomial.MvpolySubmoduleLinIndepMem
public import Proofs.Derivation.DerivationKaehlerMvpolyMem

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256 TensorProduct

variable {g M : ℕ}

theorem localization_eq_lem {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem aux_eq_zero_lem_656 {M : ℕ} (f : Frame g M) {i j : optionDef_95 g} (hij : i ≠ j) :
    cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i (aux_sym_3115 M (f j))) = 0 := by
  rw [cardDef_99, AuxNs6910.aux_sym_343, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem alg_hom_mem_of_derivation_complex_lem {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    {h : aux_sym_765 g} (hh : h ∈ aux_sym_7552 g M)
    (hB : ∀ x : auxDef_9557 g, x ∈ (algebraMap B (auxDef_9557 g)).range ↔
      ∃ (m : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M ∧ x * algHomComplexDef_19 g h ^ m = algHomComplexDef_19 g F)
    (f : Frame g M) (i : optionDef_95 g) (E : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g))
    (hE : ∀ F : aux_sym_765 g, E (algHomComplexDef_19 g F) =
      algHomComplexDef_19 g (cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F)))
    {x : auxDef_9557 g} (hx : x ∈ (algebraMap B (auxDef_9557 g)).range) :
    E x ∈ (algebraMap B (auxDef_9557 g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : aux_sym_765 g → aux_sym_765 g := fun G => cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : aux_sym_765 g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (aux_mem_lem_673 hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (aux_mem_lem_673 hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination algHomComplexDef_19 g h ^ m * h1

theorem le_of_alg_hom_lem_32 {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (auxDef_9557 g))) {h : aux_sym_765 g} (hh : h ∈ aux_sym_7552 g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M ∧
      algebraMap B (auxDef_9557 g) b * algHomComplexDef_19 g h ^ m = algHomComplexDef_19 g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (aux_sym_7552 g M) := by
  let h' : aux_sym_7552 g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : aux_sym_7552 g M →+* auxDef_9557 g := (algHomComplexDef_19 g).toRingHom.comp (aux_sym_7552 g M).val.toRingHom
  have hφ : Function.Injective φ := aux_injective_lem_72.comp Subtype.val_injective
  have h_step_20418 : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (h_step_20418.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* auxDef_9557 g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (aux_sym_7552 g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (aux_sym_7552 g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let aux_sym_656 : L →ₐ[ℚ] auxDef_9557 g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (auxDef_9557 g)).toRatAlgHom b ∈ aux_sym_656.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : aux_sym_7552 g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : aux_sym_7552 g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have aux_sym_5406 : φ (s : aux_sym_7552 g M) = φ h' ^ m := map_pow φ h' m
    rw [aux_sym_5406] at hs
    refine mul_right_cancel₀ (pow_ne_zero m h_step_20418) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ aux_sym_656.range :=
        trdeg_le_of_injective (((algebraMap B (auxDef_9557 g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective aux_sym_656 hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (aux_sym_7552 g M) := localization_eq_lem hh'

theorem aux_le_lem_5844 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : aux_decl_45 K h ≤ aux_decl_45 K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem aux_mem_lem_950 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ aux_decl_45 K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ aux_decl_45 K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have h_step_10881 : (N : K) ∈ aux_decl_45 K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem h_step_10881 l)) (mul_mem hl (pow_mem h_step_10881 k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem alg_hom_eq_lem_377 (F : aux_sym_765 g) :
    localizationRingHomDef_4 g (algebraMap (aux_sym_765 g) (aux_sym_10545 g) F) = algHomComplexDef_19 g F :=
  IsFractionRing.lift_algebraMap _ _

theorem alg_hom_sum_lem_4 {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → aux_sym_765 g) :
    localizationRingHomDef_4 g (∑ i, (n i : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F i)) =
      algHomComplexDef_19 g (∑ i, (n i : aux_sym_765 g) * F i) := by
  have e : (∑ i, (n i : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F i)) =
      algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) (∑ i, (n i : aux_sym_765 g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (localizationRingHomDef_4 g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem alg_hom_eq_lem_175 (c : ℕ) (F : aux_sym_765 g) :
    localizationRingHomDef_4 g ((c : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F) = c * algHomComplexDef_19 g F := by
  have e : (c : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F =
      algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) ((c : aux_sym_765 g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (localizationRingHomDef_4 g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem AuxNs4691.aux_lem_1692 (T : AuxNs4691 g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.auxDef_8912 N k) := by
  have : Algebra.FiniteType ℤ T.cone.auxDef_10237 := inferInstance
  have : Algebra.FiniteType T.cone.auxDef_10237 (T.auxDef_8912 N k) := by
    unfold AuxNs4691.auxDef_8912 aux_decl_45
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.auxDef_10237) inferInstance inferInstance

theorem AuxNs4417.of_ideal_alg_hom_lem_2 {c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : cardDef_86 g M) (T : AuxNs4417 g M c B)
    {h : aux_sym_765 g} (hh : h ∈ aux_sym_7552 g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : auxDef_9557 g, x ∈ (algebraMap B (auxDef_9557 g)).range ↔
      ∃ (m : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M ∧ x * algHomComplexDef_19 g h ^ m = algHomComplexDef_19 g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (auxDef_9557 g) (W f) = algHomComplexDef_19 g (auxDef_10476 M f))
    (h_step_26873 : Ideal.span (Set.range W) = ⊤) (P : AuxNs1344 B (aux_sym_10374 g M) g (algHomDef_256 M))
    (hP : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) :
    auxDef_2636 B (algHomDef_256 (g := g) M) ∧ ∀ a, P.kaehlerDerivSumDef a := by
  have hBK : Function.Injective (algebraMap B (auxDef_9557 g)) := T.injective
  have : FaithfulSMul B (auxDef_9557 g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, algHomComplexDef_19 g (auxDef_10476 M f) ∈ (algebraMap B (auxDef_9557 g)).range :=
    fun f => ⟨W f, hW f⟩
  have h_step_20935 : Algebra.trdeg ℚ B ≤ Fintype.card (optionDef_95 g) :=
    (le_of_alg_hom_lem_32 hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (aux_sym_7565 B (algHomDef_256 (g := g) M) a) ≤ g := fun a =>
    aux_le_lem_7250 (C := (M ^ 2) ^ g) (aux_ne_zero_lem_680 M) (fun m hm => by
      have := T.aux_le_lem_1466 hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (aux_sym_7565 B (algHomDef_256 (g := g) M) a) ∧ P.kaehlerDerivSumDef a := by
    intro a
    choose E hEF h_step_7328 using fun (l : Frame g M) (i : optionDef_95 g) => T.derivation_complex_mem_of_alg_hom_lem hM h2 hW' l i a
    refine P.aux_lem_24680 (aux_ne_zero_lem_680 M) a (fun l s => T.null (l s)) W h_step_26873
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => h_step_7328 l i b) h_step_20935 (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.alg_hom_fld_14, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [aux_eq_zero_lem_656 l hij, map_zero]
    · intro l i b
      exact alg_hom_mem_of_derivation_complex_lem hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem lt_of_alg_hom_lem_3 {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : auxDef_2636 (auxDef_3188 (aux_decl_45 K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → auxDef_2636 (aux_decl_45 K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (aux_decl_45 K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (aux_decl_45 K h) := by
    unfold aux_decl_45
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (aux_decl_45 K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (aux_decl_45 K h) (auxDef_3188 (aux_decl_45 K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => localization_alg_hom_mem_lem (B := aux_decl_45 K h) (B' := auxDef_3188 (aux_decl_45 K h) K)
    (Algebra.algebraMapSubmonoid (aux_decl_45 K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have aux_sym_1206 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := aux_le_lem_5844 (K := K) h aux_sym_1206
  let _ : Algebra (aux_decl_45 K h) (aux_decl_45 K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (aux_decl_45 K h) (aux_decl_45 K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : aux_decl_45 K h, ((algebraMap (aux_decl_45 K h) (aux_decl_45 K ((N : R) * h)) b : aux_decl_45 K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have h_step_3933 : IsUnit (N : aux_decl_45 K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ aux_decl_45 K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : aux_decl_45 K h)) (aux_decl_45 K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact h_step_3933.pow k
    · intro z
      obtain ⟨k, hk⟩ := aux_mem_lem_950 h aux_sym_1206 z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : aux_decl_45 K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (aux_decl_45 K h) (aux_decl_45 K ((N : R) * h)) ((N : aux_decl_45 K h) ^ k) : aux_decl_45 K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : aux_decl_45 K h)) (aux_decl_45 K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : aux_decl_45 K ((N : R) * h)) = (n c : aux_decl_45 K ((N : R) * h)) * (k : aux_decl_45 K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : aux_decl_45 K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ h_step_3933)

namespace AuxNs4691

variable (T : AuxNs4691 g M)

theorem of_deriv_lem_6 (hM : 0 < M) (h2 : 2 ∣ M) (ht : cardDef_86 g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : AuxNs1344 (T.auxDef_386 N k) (aux_sym_10374 g M) g (algHomDef_256 M))
    (hP : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) :
    auxDef_2636 (T.auxDef_386 N k) (algHomDef_256 (g := g) M) ∧ ∀ a, P.kaehlerDerivSumDef a := by
  obtain ⟨aux_sym_5197⟩ := T.aux_nonempty_lem_108 hN h k
  obtain ⟨n, -, hn⟩ := T.fld_132 k
  set h₀ : aux_sym_765 g := ∑ σ, (n σ : aux_sym_765 g) * (prodDef_72 M σ).1 with h_step_45694
  have hρ : localizationRingHomDef_4 g (T.ρ (T.ch k)) = algHomComplexDef_19 g h₀ := by
    rw [hn, h_step_45694]
    exact alg_hom_sum_lem_4 n fun σ => (prodDef_72 M σ).1
  have hh : h₀ ∈ aux_sym_7552 g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prodDef_72 M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (localizationRingHomDef_4 g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (localizationRingHomDef_4 g)).symm)
    apply T.aux_ne_zero_lem_28 hN k
    rw [AuxNs4691.aux_decl_360, Ideal.Quotient.eq_zero_iff_mem, ← T.ring_hom_fld_2, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : auxDef_9557 g, x ∈ (algebraMap (T.auxDef_386 N k) (auxDef_9557 g)).range ↔
      ∃ (m : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M ∧ x * algHomComplexDef_19 g h₀ ^ m = algHomComplexDef_19 g F := by
    intro x
    rw [← hρ, ← T.aux_iff_lem_919 hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.aux_sym_5219.ne'
  let W : Frame g M → T.auxDef_386 N k := fun f => algebraMap ℚ (T.auxDef_386 N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.auxDef_8912 N k) (T.auxDef_386 N k)
      (algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (T.cone.W (T.aux_sym_3847.symm f))))
  have hW : ∀ f, algebraMap (T.auxDef_386 N k) (auxDef_9557 g) (W f) = algHomComplexDef_19 g (auxDef_10476 M f) := by
    intro f
    have e : algebraMap (T.auxDef_386 N k) (auxDef_9557 g) (W f) = algebraMap ℚ (auxDef_9557 g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.cone.W (T.aux_sym_3847.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h_step_55273 : (T.c : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 T.aux_sym_5219.ne'
    rw [e, T.alg_hom_eq_of_mvpoly_lem_21, T.alg_hom_fld_18, Equiv.apply_symm_apply, alg_hom_eq_lem_175, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ h_step_55273, one_mul]
  have h_step_26873 : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.auxDef_8912 N k) (T.auxDef_386 N k)))
      (T.ideal_alg_hom_eq_lem_9 hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.auxDef_8912 N k) (T.auxDef_386 N k)
        (algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (T.cone.W φ))) =
        algebraMap ℚ (T.auxDef_386 N k) (T.c : ℚ) * W (T.aux_sym_3847 φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.aux_lem_1692 N k
  exact aux_sym_5197.of_ideal_alg_hom_lem_2 hM h2 ht hh hh₀ hB W hW h_step_26873 P hP

theorem aux_lt_lem_472 (hM : 0 < M) (h2 : 2 ∣ M) (ht : cardDef_86 g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, auxDef_2636 (T.auxDef_8912 N k) (algHomDef_256 (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.fld_1744
  have hR : ∀ k, auxDef_2636 (T.auxDef_386 (2 * T.N₀) k) (algHomDef_256 (g := g) M) := fun k => by
    obtain ⟨aux_sym_5197⟩ := T.aux_nonempty_lem_108 hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := aux_sym_5197.measure_deriv_eq_lem hM h2
    exact (T.of_deriv_lem_6 hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => lt_of_alg_hom_lem_3 (R := T.cone.auxDef_10237) T.alg_hom_injective_lem
    (T.aux_ne_zero_lem_28 hN₀ k) (hR k)
  have aux_sym_8200 : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos aux_sym_8200 hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.aux_decl_360 ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.auxDef_10237) * T.aux_decl_360 (2 * T.N₀) k := by
    simp only [AuxNs4691.aux_decl_360, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show auxDef_2636 (aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 _ k)) _
  rw [e]
  exact H k _ aux_sym_8200 (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end AuxNs4691

end aux_sym_5167.aux_sym_6953
