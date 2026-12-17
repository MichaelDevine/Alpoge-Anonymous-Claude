module
public import Proofs.Derivation.DerivationKaehlerMvpoly2
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq5
public import Proofs.Measure.MeasureDerivationKaehlerEqZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxNs256

variable {R K ι ν κ θ : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

theorem finrank_eq_of_alg_hom_lem_2 (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (y : ι → K) (m : ℕ) :
    Module.finrank (aux_decl_45 K h) (aux_sym_2433 (aux_decl_45 K h) y m) = Module.finrank R (aux_sym_2433 R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : IsLocalization.Away h (aux_decl_45 K h) := aux_lem_14040 hinj hh
  have hp : Submonoid.powers h ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  rw [IsLocalization.finrank_eq (aux_decl_45 K h) (Submonoid.powers h) hp]
  let f : aux_sym_2433 R y m →ₗ[R] aux_sym_2433 (aux_decl_45 K h) y m :=
    { toFun := fun t => ⟨t, aux_mem_lem_1703 (B' := aux_decl_45 K h) y m t.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : IsLocalizedModule (Submonoid.powers h) f :=
    { map_units := fun v => by
        obtain ⟨w, hw⟩ := (IsLocalization.map_units (aux_decl_45 K h) v).exists_left_inv
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b hab => ?_, fun b => ⟨w • b, ?_⟩⟩
        · have e := congrArg (w • ·) hab
          simp only [Module.algebraMap_end_apply, ← algebraMap_smul (aux_decl_45 K h) (v : R), smul_smul, hw,
            one_smul] at e
          exact e
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (aux_decl_45 K h) (v : R), smul_smul,
            mul_comm _ w, hw, one_smul]
      surj := fun t => by
        obtain ⟨s, hs, hst⟩ := aux_mem_lem_2159 (Submonoid.powers h) y m t.2
        exact ⟨(⟨_, hst⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := fun {a b} hab => ⟨1, by
        have e : (a : K) = b := congrArg (fun z : aux_sym_2433 (aux_decl_45 K h) y m => (z : K)) hab
        rw [one_smul, one_smul]
        exact Subtype.ext e⟩ }
  exact IsLocalizedModule.finrank_eq (Submonoid.powers h) f hp

theorem finrank_lt_of_alg_hom_lem [Finite ι] (hinj : Function.Injective (algebraMap R K)) {y : ι → K} (c : ι) (hc : y c ≠ 0)
    (m : ℕ) : 0 < Module.finrank R (aux_sym_2433 R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.Finite R (aux_sym_2433 R y m) := Module.Finite.iff_fg.2 (aux_lem_32076 y m)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨y c ^ m, aux_mem_lem_235 y c m⟩, fun h0 => pow_ne_zero m hc (congrArg Subtype.val h0)⟩

theorem ring_hom_alg_hom_eq_lem_38 {A : Type} [Field A] {y : ι → K} (hy : ∀ a, y a ≠ 0) (x : R →+* A)
    (s : Algebra.adjoin R (Set.range y) →ₐ[R] R) (c : ι) (hc : x (s ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩) ≠ 0) :
    ∃ e : aux_sym_7565 R y c →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  classical
  let u : Algebra.adjoin R (Set.range y) := ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
  have hθ : ∀ v : Submonoid.powers u, IsUnit ((Algebra.adjoin R (Set.range y)).val (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c]
  have hχ : ∀ v : Submonoid.powers u, IsUnit ((x.comp (s : Algebra.adjoin R (Set.range y) →+* R)) (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (isUnit_iff_ne_zero.2 hc).pow n
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  let θ : Localization.Away u →ₐ[R] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →+* A := IsLocalization.lift hχ
  have h_step_33198 : ∀ (a : Algebra.adjoin R (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin R (Set.range y)) : K) := by
    intro a v
    have aux_sym_6589 : ((v : Algebra.adjoin R (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff aux_sym_6589]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin R (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) z
    rw [h_step_33198, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : a = 0 := Subtype.ext hz
      simp [this]
    · exact absurd hz (hθ v).ne_zero
  have hle : aux_sym_7565 R y c ≤ θ.range := by
    rw [aux_sym_7565, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.Away u)
      (⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range y)) u₁, (h_step_33198 _ _ :)⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)).toRingHom, fun b => ?_⟩
  change χ ((e.symm.toAlgHom.comp (Subalgebra.inclusion hle)) (algebraMap R _ b)) = x b
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range y)) (Localization.Away u),
    IsLocalization.lift_eq]
  simp

theorem lin_indep_ring_hom_ne_zero_of_measure_lem_3 [CharZero K] {B : Type} [CommRing B] [Algebra B K] [FaithfulSMul B K]
    [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] [Finite ν] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (P : AuxNs1344 B ν g y) (P' : AuxNs1344 (auxDef_3188 B K) ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.fld_1612 = P.fld_1612) (aux_sym_6589 : P'.volume = P.volume) (c₀ : ι)
    (hf : P'.kaehlerDerivSumDef c₀) (aux_sym_4595 : auxDef_2636 (auxDef_3188 B K) y) (hg : mvpolyAevalDef_39 (auxDef_3188 B K) y)
    (h_step_6366 : ∀ 𝔪 : Ideal (auxDef_3188 B K), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (auxDef_3188 B K) (Set.range y) →ₐ[auxDef_3188 B K] auxDef_3188 B K,
        s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    {n₀ n r : ℕ} (hn₀ : ∀ (B' : Type) [CommRing B'] [Algebra (auxDef_3188 B K) B'] (q m : ℕ), n₀ ≤ m →
      AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := auxDef_3188 B K) y)) (Unit →₀ B'))
        (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := auxDef_3188 B K) y)) (Unit →₀ B')) q m)
    (hn : n₀ ≤ n) (hp : Module.Projective B (aux_sym_2433 B y n)) (hr : Module.finrank B (aux_sym_2433 B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → aux_sym_2433 B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → aux_sym_2433 B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y (β b))⟩) := by
  have : IsNoetherianRing (auxDef_3188 B K) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) _ inferInstance
  exact lin_indep_ring_hom_ne_zero_of_measure_lem_2 hy P P' hd hc aux_sym_6589 c₀ hf aux_sym_4595
    (fun I => of_ideal_ring_hom_lem_9 hy hg I (hn₀ _ 1 n hn))
    (fun I => of_ideal_ring_hom_lem_19 hy hg I (hn₀ _ 0 n hn))
    (fun 𝔪 _ => h_step_6366 𝔪 inferInstance) hp hr l hl

theorem finrank_lin_indep_ne_zero_of_measure_lem (hS : AuxNs41.mvpolyIdealLocalizationDef_6) [IsNoetherianRing R] [CharZero K] [Fintype ι]
    [LinearOrder ι] [Finite ν] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, y a ≠ 0) (h_step_10138 : ∀ a, σ (y a) = y a) (c₀ : ι) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (h_step_26873 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (aux_decl_45 K (h i)) (t a)) = ⊤)
    (P : ∀ i, AuxNs1344 (aux_decl_45 K (h i)) ν g y) (P' : ∀ i, AuxNs1344 (auxDef_3188 (aux_decl_45 K (h i)) K) ν g y)
    (hd : ∀ i j f, (P' i).deriv j f = (P i).deriv j f) (hc : ∀ i, (P' i).fld_1612 = (P i).fld_1612)
    (aux_sym_6589 : ∀ i, (P' i).volume = (P i).volume) (hf : ∀ i, (P' i).kaehlerDerivSumDef c₀)
    (aux_sym_4595 : ∀ i, auxDef_2636 (aux_decl_45 K (h i)) y) (h_step_27032 : ∀ i, auxDef_2636 (auxDef_3188 (aux_decl_45 K (h i)) K) y)
    (hg : ∀ i, mvpolyAevalDef_39 (aux_decl_45 K (h i)) y) (hg' : ∀ i, mvpolyAevalDef_39 (auxDef_3188 (aux_decl_45 K (h i)) K) y)
    (h_step_6366 : ∀ i (𝔪 : Ideal (auxDef_3188 (aux_decl_45 K (h i)) K)), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (auxDef_3188 (aux_decl_45 K (h i)) K) (Set.range y) →ₐ[auxDef_3188 (aux_decl_45 K (h i)) K]
        auxDef_3188 (aux_decl_45 K (h i)) K, s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) :
    ∃ (n r L d N : ℕ) (v : Fin L → (Fin (n + 2) → ι) → R)
      (l : ∀ i, Fin L → aux_sym_2433 (aux_decl_45 K (h i)) y (n + 2) →ₗ[aux_decl_45 K (h i)] aux_decl_45 K (h i)), 0 < N ∧
      (∀ i (B' : Type) [CommRing B'] [Algebra (aux_decl_45 K (h i)) B'] (q m : ℕ), n ≤ m →
        AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := aux_decl_45 K (h i)) y)) (Unit →₀ B'))
          (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := aux_decl_45 K (h i)) y)) (Unit →₀ B')) q m) ∧
      (∀ i, Module.Projective (aux_decl_45 K (h i)) (aux_sym_2433 (aux_decl_45 K (h i)) y n)) ∧
      (∀ i, Module.finrank (aux_decl_45 K (h i)) (aux_sym_2433 (aux_decl_45 K (h i)) y n) = r + 1) ∧
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨aux_sym_4545 y γ, aux_sym_4486 _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      (∀ i, ∃ s : Fin L → aux_sym_2433 (aux_decl_45 K (h i)) y (n + 2), ∀ u, u = ∑ j, l i j u • s j) ∧
      ∀ i (A : Type) [Field A] (x : aux_decl_45 K (h i) →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
        LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l i j.2.2
          ⟨_, (P i).aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y (β b))⟩) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have h_step_27135 : ∀ i, IsNoetherianRing (aux_decl_45 K (h i)) := fun i => by
    have := aux_lem_14040 hinj (hh i)
    exact IsLocalization.isNoetherianRing (Submonoid.powers (h i)) _ inferInstance
  have h_step_55226 : ∀ i, IsNoetherianRing (auxDef_3188 (aux_decl_45 K (h i)) K) := fun i => by
    have := h_step_27135 i
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (aux_decl_45 K (h i)) (nonZeroDivisors ℤ)) _
      inferInstance
  choose n₁ hn₁ using fun i => by
    have := h_step_27135 i
    exact ring_hom_aeval_le_lem hS hy (hg i) (aux_sym_4595 i)
  choose n₂ hn₂ using fun i => by
    have := h_step_55226 i
    exact ring_hom_aeval_le_lem hS hy (hg' i) (h_step_27032 i)
  set n := ∑ i, (n₁ i + n₂ i) with hn
  have hle : ∀ i, n₁ i + n₂ i ≤ n := fun i =>
    Finset.single_le_sum (f := fun i => n₁ i + n₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_step_17180 : ∀ i (B' : Type) [CommRing B'] [Algebra (aux_decl_45 K (h i)) B'] (q m : ℕ), n ≤ m →
      AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := aux_decl_45 K (h i)) y)) (Unit →₀ B'))
        (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := aux_decl_45 K (h i)) y)) (Unit →₀ B')) q m :=
    fun i B' _ _ q m hm => hn₁ i B' q m (by have := hle i; omega)
  have h_step_23906 : ∀ i m, n ≤ m → Module.Projective (aux_decl_45 K (h i)) (aux_sym_2433 (aux_decl_45 K (h i)) y m) := fun i m hm => by
    have := h_step_27135 i
    exact of_ring_hom_aeval_lem hy (hg i) (aux_sym_4595 i) fun B' _ _ => h_step_17180 i B' 0 m hm
  obtain ⟨L, d, v, l, h_step_35170, hlv, hls⟩ :=
    linear_map_alg_hom_eq_of_ideal_lem hinj σ hR y h_step_10138 h hh t ht h_step_26873 (n + 2) fun i => h_step_23906 i _ (by omega)
  have hpos := finrank_lt_of_alg_hom_lem hinj c₀ (hy c₀) n
  have hr : ∀ i, Module.finrank (aux_decl_45 K (h i)) (aux_sym_2433 (aux_decl_45 K (h i)) y n) =
      Module.finrank R (aux_sym_2433 R y n) - 1 + 1 := fun i => by
    rw [finrank_eq_of_alg_hom_lem_2 hinj (hh i)]
    omega
  choose N aux_sym_6804 hN using fun i => by
    have := h_step_27135 i
    exact lin_indep_ring_hom_ne_zero_of_measure_lem_3 hy (P i) (P' i) (hd i) (hc i) (aux_sym_6589 i) c₀ (hf i) (h_step_27032 i) (hg' i)
      (h_step_6366 i) (hn₂ i) (by have := hle i; omega) (h_step_23906 i n le_rfl) (hr i) (l i) (hls i)
  refine ⟨n, _, L, d, ∏ i, N i, v, l, Finset.prod_pos fun i _ => aux_sym_6804 i, h_step_17180, fun i => h_step_23906 i n le_rfl, hr, h_step_35170,
    hlv, hls, fun i A _ x hx => hN i A x fun h0 => hx ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end aux_sym_5167.aux_sym_6953
