module
public import Proofs.Measure.MeasureDerivationMvpoly2
public import Proofs.Kaehler.KaehlerMvpolySubmoduleExists
public import Proofs.Derivation.DerivationKaehlerMvpolyMem
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem kaehler_sum_eq_zero_of_deriv_lem {y : ι → K} {P : AuxNs1344 B ν g y} {c : ι} (hP : P.kaehlerDerivSumDef c) {α : Type}
    (s : Finset α) (u v : α → aux_sym_7565 B y c) (h : ∀ j, ∑ a ∈ s, (u a : K) * P.deriv j (v a) = 0) :
    ∑ a ∈ s, u a • KaehlerDifferential.D B (aux_sym_7565 B y c) (v a) = 0 := by
  let e := s.equivFin
  have key := hP s.card (fun k => u (e.symm k)) (fun k => v (e.symm k)) fun j =>
    (e.symm.sum_comp fun a : s => (u a : K) * P.deriv j (v a)).trans
      ((Finset.sum_coe_sort s fun a => (u a : K) * P.deriv j (v a)).trans (h j))
  rw [← Finset.sum_coe_sort s, ← key]
  exact (e.symm.sum_comp fun a : s => u a • KaehlerDifferential.D B (aux_sym_7565 B y c) (v a)).symm

theorem submodule_mem_of_ideal_alg_hom_lem {y : ι → K} {c : ι} (I : Ideal B) {t : aux_sym_7565 B y c}
    (ht : t ∈ I.map (algebraMap B (aux_sym_7565 B y c))) (ω : Ω[aux_sym_7565 B y c⁄B]) :
    t • ω ∈ I • (⊤ : Submodule B Ω[aux_sym_7565 B y c⁄B]) := by
  induction ht using Submodule.span_induction generalizing ω with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [algebraMap_smul]
    exact Submodule.smul_mem_smul hb trivial
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_smul]
    exact add_mem (hx ω) (hz ω)
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hx _

theorem kaehler_submodule_mem_of_ideal_lem {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : AuxNs1344 B ν g y) {c : ι}
    (hP : P.kaehlerDerivSumDef c) (I : Ideal B) (f : aux_sym_7565 B y c)
    (h : ∀ E i, P.field E i f ∈ I • (aux_sym_7565 B y c).toSubmodule) :
    KaehlerDifferential.D B (aux_sym_7565 B y c) f ∈ I • (⊤ : Submodule B Ω[aux_sym_7565 B y c⁄B]) := by
  classical
  let d : Derivation B (aux_sym_7565 B y c) (Fin g → K) :=
    { toFun := fun t j => P.deriv j t
      map_add' := fun a b => by ext j; simp
      map_smul' := fun r a => by ext j; simp
      map_one_eq_zero' := by ext j; simp
      leibniz' := fun a b => by ext j; simp [Subalgebra.smul_def] }
  let Φ := d.liftKaehlerDifferential
  have hΦ : ∀ t, Φ (KaehlerDifferential.D B (aux_sym_7565 B y c) t) = fun j => P.deriv j t :=
    fun t => d.liftKaehlerDifferential_comp_D t
  have hinj : ∀ ω, Φ ω = 0 → ω = 0 := by
    intro ω hω
    have hmem : ω ∈ Submodule.span (aux_sym_7565 B y c) (Set.range (KaehlerDifferential.D B (aux_sym_7565 B y c))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    obtain ⟨u, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine kaehler_sum_eq_zero_of_deriv_lem hP u.support (fun t => u t) id fun j => ?_
    have := congrFun hω j
    simpa [Finsupp.sum, map_sum, hΦ, Subalgebra.smul_def] using this
  have hcov : ∀ e, ∃ ω, Φ ω = P.fld_1612 e := by
    intro e
    have hle : Submodule.span (aux_sym_7565 B y c) (Set.range fun a j => P.deriv j (y a / y c)) ≤
        LinearMap.range Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hΦ ⟨_, aux_mem_lem_2352 y a c⟩⟩
    exact hle (P.submodule_deriv_mem_lem hy c e)
  choose ω hω using hcov
  have h1 : (1 : B) ∈ Ideal.span (Set.range P.minor) := P.aux_sym_2128 ▸ Submodule.mem_top
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  let aux_sym_4696 : (Fin g → ν) → Fin g → aux_sym_7565 B y c := fun E i => ⟨P.field E i f, P.aux_mem_lem_1688 hy E i f.2⟩
  have h_step_22505 : ∑ E ∈ b.support, b E • ∑ i, aux_sym_4696 E i • ω (E i) ∈ I • (⊤ : Submodule B Ω[aux_sym_7565 B y c⁄B]) :=
    Submodule.sum_mem _ fun E _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      submodule_mem_of_ideal_alg_hom_lem I ((alg_hom_iff_of_ideal_subalgebra_lem _ I _).mp (h E i)) _)
  suffices e : KaehlerDifferential.D B (aux_sym_7565 B y c) f = ∑ E ∈ b.support, b E • ∑ i, aux_sym_4696 E i • ω (E i) by
    rw [e]
    exact h_step_22505
  rw [← sub_eq_zero]
  apply hinj
  rw [map_sub, sub_eq_zero, hΦ]
  ext j
  have aux_sym_10077 : ∀ E, ∑ i, P.field E i f * P.fld_1612 (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
    intro E
    have := congrFun (P.sum_lem_174 E fun j => P.deriv j f) j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [AuxNs1344.field]
  have hb' := congrArg (fun z => algebraMap B K z * P.deriv j f) hb
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, smul_eq_mul, map_mul, map_one, one_mul] at hb'
  simp only [map_sum, LinearMap.map_smul_of_tower, hω, Finset.sum_apply, Pi.smul_apply,
    Subalgebra.smul_def, smul_eq_mul, aux_sym_4696, aux_sym_10077]
  refine hb'.symm.trans (Finset.sum_congr rfl fun E _ => ?_)
  rw [Algebra.smul_def]
  ring

theorem det_ne_zero_lem_26 {S κ L : Type} [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S)
    (aux_sym_6589 : LinearIndependent S v) : ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0 := by
  have : Fintype L := Fintype.ofFinite L
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := aux_sym_6589
  have h_step_26873 : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι', a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι' := Finite.of_injective a ha
  have : Fintype ι' := Fintype.ofFinite ι'
  let b : Module.Basis ι' S (κ → S) := Module.Basis.mk hli (by rw [aux_sym_2720, h_step_26873])
  let e : κ ≃ ι' := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

theorem lin_indep_ring_hom_ne_zero_of_ideal_lem {B' : Type} [CommRing B'] [Algebra B B']
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) B'] {J L : Type} [Finite J] [Finite L]
    (v : J → L → B) (r : ℕ)
    (h : ∀ (𝔪 : Ideal B') [𝔪.IsMaximal], ∃ β : Fin r → J,
      LinearIndependent (B' ⧸ 𝔪) fun b l => Ideal.Quotient.mk 𝔪 (algebraMap B B' (v (β b) l))) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b l => x (v (β b) l) := by
  classical
  set S := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  let minor : (Fin r → J) × (Fin r → L) → B := fun p => (Matrix.of fun b c => v (p.1 b) (p.2 c)).det
  set I := Ideal.span (Set.range minor)
  have htop : I.map (algebraMap B B') = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨𝔪, h_step_53203, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    obtain ⟨β, hβ⟩ := h 𝔪
    let := Ideal.Quotient.field 𝔪
    obtain ⟨γ, hγ⟩ := det_ne_zero_lem_26 (S := B' ⧸ 𝔪) _ hβ
    apply hγ
    let φ := (Ideal.Quotient.mk 𝔪).comp (algebraMap B B')
    have hmem : φ (minor (β, γ)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)))
    rw [← hmem, RingHom.map_det, ← Matrix.det_transpose]
    congr 1
  have h1 : (1 : B') ∈ I.map (algebraMap B B') := htop ▸ Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff S B').mp h1
  rw [one_mul] at hx
  obtain ⟨⟨t, ht⟩, hct⟩ := (IsLocalization.eq_iff_exists S B').mp hx
  obtain ⟨z, hz, h_step_31747⟩ := Submonoid.mem_map.mp (mul_mem ht hs)
  have h_step_18726 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  refine ⟨z.natAbs, Int.natAbs_pos.mpr h_step_18726, fun A _ x hN => ?_⟩
  have hxz : x (t * s) ≠ 0 := by
    rw [← h_step_31747, algebraMap_int_eq, eq_intCast, map_intCast]
    intro h0
    apply hN
    have h2 : ((z.natAbs : ℤ) : A) ^ 2 = (z : A) ^ 2 := by rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [h0, zero_pow two_ne_zero, Int.cast_natCast] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have h_step_39648 : t * s ∈ I := by
    rw [hct]
    exact I.mul_mem_left t ha
  by_contra hcon
  have aux_sym_3246 : ∀ p, x (minor p) = 0 := by
    intro p
    by_contra hp
    let M : Matrix (Fin r) (Fin r) A := Matrix.of fun b c => x (v (p.1 b) (p.2 c))
    have hM : M.det ≠ 0 := by
      rwa [show M = x.mapMatrix (Matrix.of fun b c => v (p.1 b) (p.2 c)) from rfl, ← RingHom.map_det]
    have hrows : LinearIndependent A fun b => M b :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM))
    exact hcon ⟨p.1, LinearIndependent.of_comp (LinearMap.funLeft A A p.2) hrows⟩
  have hbot : Ideal.map x I = ⊥ := by
    rw [Ideal.map_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact aux_sym_3246 p
  have hxI := Ideal.mem_map_of_mem x h_step_39648
  rw [hbot, Ideal.mem_bot] at hxI
  exact hxz hxI

theorem submodule_le_lem_19 (y : ι → K) (m : ℕ) :
    aux_sym_2433 B y m ≤ Submodule.span B (Set.range fun β : Fin m → ι => aux_sym_4545 y β) := by
  induction m with
  | zero =>
    rw [aux_sym_2433, pow_zero, Submodule.one_eq_span, Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.subset_span ⟨Fin.elim0, by simp [aux_sym_4545]⟩
  | succ m ih =>
    rw [aux_sym_2433, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [aux_sym_4545, Fin.prod_univ_castSucc]⟩

theorem eq_zero_of_ideal_lem_3 {B' : Type} [CommRing B'] [Algebra B' K] {y : ι → K} {m : ℕ} (𝔪 : Ideal B')
    [𝔪.IsPrime] (x : aux_sym_2433 B' y m) (hx : (x : K) ∈ 𝔪 • aux_sym_2433 B' y m) :
    (1 : 𝔪.ResidueField) ⊗ₜ[B'] x = 0 := by
  obtain ⟨x, hxm⟩ := x
  change x ∈ 𝔪 • aux_sym_2433 B' y m at hx
  revert hxm
  refine Submodule.smul_induction_on' hx
    (p := fun x _ => ∀ h : x ∈ aux_sym_2433 B' y m, (1 : 𝔪.ResidueField) ⊗ₜ[B'] (⟨x, h⟩ : aux_sym_2433 B' y m) = 0) ?_ ?_
  · intro r hr p hp h
    have e : (⟨r • p, h⟩ : aux_sym_2433 B' y m) = r • ⟨p, hp⟩ := rfl
    rw [e, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).mpr hr, zero_tmul]
  · intro x hx z hz ihx ihz h
    have e : (⟨x + z, h⟩ : aux_sym_2433 B' y m) = ⟨x, Submodule.smul_le_right hx⟩ + ⟨z, Submodule.smul_le_right hz⟩ := rfl
    rw [e, tmul_add, ihx, ihz, add_zero]

theorem lin_indep_ideal_of_alg_hom_lem {B' J L : Type} [CommRing B'] (𝔪 : Ideal B') [𝔪.IsMaximal]
    (w : J → L → B') (h : LinearIndependent 𝔪.ResidueField fun b l => algebraMap B' 𝔪.ResidueField (w b l)) :
    LinearIndependent (B' ⧸ 𝔪) fun b l => Ideal.Quotient.mk 𝔪 (w b l) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let φ : B' ⧸ 𝔪 →+* 𝔪.ResidueField :=
    Ideal.Quotient.lift 𝔪 (algebraMap B' 𝔪.ResidueField) fun a ha =>
      (Ideal.algebraMap_residueField_eq_zero).mpr ha
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  refine φ.injective ?_
  rw [map_zero]
  refine h s (fun b => φ (c b)) ?_ i hi
  ext l
  have := congrArg φ (congrFun hc l)
  simpa [Finset.sum_apply, map_sum, φ] using this

theorem lin_indep_ring_hom_ne_zero_of_measure_lem_2 {B' : Type} [CommRing B'] [Algebra ℚ B'] [IsNoetherianRing B']
    [Algebra B B'] [Algebra B' K] [IsScalarTower B B' K] [FaithfulSMul B' K]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) B'] [Finite ι] [Finite ν]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : AuxNs1344 B ν g y) (P' : AuxNs1344 B' ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.fld_1612 = P.fld_1612) (aux_sym_6589 : P'.volume = P.volume)
    (c₀ : ι) (hf : P'.kaehlerDerivSumDef c₀) (aux_sym_4595 : ∀ c, Algebra.Smooth B' (aux_sym_7565 B' y c)) {n r : ℕ}
    (hs : ∀ I, idealDef_79 B' y I n) (hi : ∀ I, idealDef_75 B' y I n)
    (h_step_6366 : ∀ (𝔪 : Ideal B') [𝔪.IsMaximal], ∃ s : Algebra.adjoin B' (Set.range y) →ₐ[B'] B',
      s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hp : Module.Projective B (aux_sym_2433 B y n)) (hr : Module.finrank B (aux_sym_2433 B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → aux_sym_2433 B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → aux_sym_2433 B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y (β b))⟩) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set S := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  have h_step_36340 : Function.Injective (algebraMap B K) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra aux_sym_989
    have : Nontrivial B := nontrivial_of_ne b 0 aux_sym_989
    have hrank : Module.rank B (aux_sym_2433 B y n) = 0 :=
      rank_eq_zero_iff.mpr fun x => ⟨b, aux_sym_989, Subtype.ext (by simp [Algebra.smul_def, hb])⟩
    have h0 : Module.finrank B (aux_sym_2433 B y n) = 0 := by simp [Module.finrank, hrank]
    omega
  have h_step_31197 : Function.Injective (algebraMap B' K) := FaithfulSMul.algebraMap_injective B' K
  have : IsDomain B' := h_step_31197.isDomain (algebraMap B' K)
  have h_step_50718 : Function.Injective (algebraMap B B') := by
    intro a b hab
    apply h_step_36340
    rw [IsScalarTower.algebraMap_apply B B' K, hab, ← IsScalarTower.algebraMap_apply]
  have : FaithfulSMul B B' := (faithfulSMul_iff_algebraMap_injective B B').mpr h_step_50718
  let h_step_442 : aux_sym_2433 B y n →ₗ[B] aux_sym_2433 B' y n :=
    { toFun := fun x => ⟨x, aux_mem_lem_1703 y n x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hloc : IsLocalizedModule S h_step_442 := by
    refine ⟨fun s => ?_, fun g' => ?_, fun {x₁ x₂} e => ⟨1, ?_⟩⟩
    · obtain ⟨u, hu⟩ := IsLocalization.map_units B' s
      have e : ⇑(algebraMap B (Module.End B (aux_sym_2433 B' y n)) s) = fun a => u • a := by
        ext a
        rw [Module.algebraMap_end_apply, Units.smul_def, hu, algebraMap_smul]
      rw [Module.End.isUnit_iff, e]
      exact MulAction.bijective u
    · obtain ⟨s, hs, hsg⟩ := aux_mem_lem_2159 S y n g'.2
      exact ⟨(⟨_, hsg⟩, ⟨s, hs⟩), rfl⟩
    · rw [one_smul, one_smul]
      exact Subtype.ext (congrArg (fun z : aux_sym_2433 B' y n => (z : K)) e)
  have hbc : IsBaseChange B' h_step_442 := IsLocalizedModule.isBaseChange S B' h_step_442
  have h_step_30417 : Module.finrank B' (aux_sym_2433 B' y n) = r + 1 := by rw [hbc.finrank_eq, hr]
  have : Module.Flat B' (aux_sym_2433 B' y n) := Module.Flat.isBaseChange B B' (aux_sym_2433 B y n) _ hbc
  have : Module.Finite B' (aux_sym_2433 B' y n) := Module.Finite.iff_fg.mpr (aux_lem_32076 y n)
  have h_step_15186 : Submodule.span B' (Set.range fun β : Fin n → ι =>
      (⟨aux_sym_4545 y β, aux_sym_4486 B' y β⟩ : aux_sym_2433 B' y n)) = ⊤ := by
    apply Submodule.map_injective_of_injective (aux_sym_2433 B' y n).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact aux_sym_4486 _ y β))
      (submodule_le_lem_19 y n)
  have h_step_16375 : ∀ E i f, P'.field E i f = P.field E i f := by
    intro E i f
    simp [AuxNs1344.field, AuxNs1344.aux_sym_9082, hc, aux_sym_6589, hd]
  refine lin_indep_ring_hom_ne_zero_of_ideal_lem (B' := B') (fun β (j : (Fin g → ν) × Fin g × L) => l j.2.2
    ⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y β)⟩) r fun 𝔪 _ => ?_
  set k := 𝔪.ResidueField
  let val : (Fin n → ι) → (Fin g → ν) × Fin g × L → B := fun β j => l j.2.2
    ⟨_, P.aux_mem_lem_2168 hy j.1 j.2.1 c₀ (aux_sym_4486 _ y β)⟩
  let row : (Fin n → ι) → (Fin g → ν) × Fin g × L → k := fun β j => algebraMap B' k (algebraMap B B' (val β j))
  suffices hex : ∃ β : Fin r → Fin n → ι, LinearIndependent k fun b => row (β b) by
    obtain ⟨β, hβ⟩ := hex
    exact ⟨β, lin_indep_ideal_of_alg_hom_lem 𝔪 (fun b j => algebraMap B B' (val (β b) j)) hβ⟩
  set T := Fintype.linearCombination k row with h_step_53689
  let mono : (Fin n → ι) → aux_sym_2433 B' y n := fun β => ⟨aux_sym_4545 y β, aux_sym_4486 B' y β⟩
  set π := Fintype.linearCombination k fun β => (1 : k) ⊗ₜ[B'] mono β with h_step_19126
  set e₀ : 𝔪.Fiber (aux_sym_2433 B' y n) := (1 : k) ⊗ₜ[B'] (⟨y c₀ ^ n, aux_mem_lem_235 y c₀ n⟩ : aux_sym_2433 B' y n)
  set U := Submodule.span k {e₀}
  have hτ : ∀ g' : aux_sym_2433 B' y n, (1 : k) ⊗ₜ[B'] g' ∈ LinearMap.range π := by
    intro g'
    have hg' : g' ∈ Submodule.span B' (Set.range mono) := h_step_15186 ▸ Submodule.mem_top
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      exact ⟨Pi.single β 1, by simp [h_step_19126]⟩
    | zero => simp
    | add x z _ _ hx hz =>
      rw [tmul_add]
      exact add_mem hx hz
    | smul a x _ hx =>
      rw [tmul_smul]
      exact (LinearMap.range π).smul_of_tower_mem a hx
  have hsurj : LinearMap.range π = ⊤ := by
    refine eq_top_iff.mpr fun q _ => ?_
    induction q using TensorProduct.inductionOn with
    | tmul a g' =>
      have e : a ⊗ₜ[B'] g' = a • ((1 : k) ⊗ₜ[B'] g') := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ a (hτ g')
    | add x z hx hz => exact add_mem (hx trivial) (hz trivial)
  have aux_sym_5181 : LinearMap.ker T ≤ LinearMap.ker (U.mkQ ∘ₗ π) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    choose a ha using fun β => 𝔪.algebraMap_residueField_surjective (c β)
    obtain ⟨⟨d, hd⟩, hda⟩ := IsLocalization.exist_integer_multiples S Finset.univ a
    choose aux_sym_1749 h_step_51704 using fun β => hda β (Finset.mem_univ β)
    set s' : K := ∑ β, aux_sym_1749 β • aux_sym_4545 y β
    have h_step_30444 : s' ∈ aux_sym_2433 B y n :=
      Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (aux_sym_4486 B y β)
    have h_step_30766 : s' ∈ aux_sym_2433 B' y n := aux_mem_lem_1703 y n h_step_30444
    set aux_sym_6987 := algebraMap B' k (algebraMap B B' d)
    have hdk : aux_sym_6987 ≠ 0 := ((IsLocalization.map_units B' (⟨d, hd⟩ : S)).map (algebraMap B' k)).ne_zero
    have h_step_32939 : ∀ β, algebraMap B' k (algebraMap B B' (aux_sym_1749 β)) = aux_sym_6987 * c β := by
      intro β
      rw [h_step_51704 β, Algebra.smul_def, map_mul, ha β]
    have aux_sym_1515 : ∀ E i j, algebraMap B B' (l j ⟨_, P.aux_mem_lem_2168 hy E i c₀ h_step_30444⟩) ∈ 𝔪 := by
      intro E i j
      have aux_sym_8385 : l j ⟨_, P.aux_mem_lem_2168 hy E i c₀ h_step_30444⟩ = ∑ β, aux_sym_1749 β * val β (E, i, j) := by
        have e : (⟨_, P.aux_mem_lem_2168 hy E i c₀ h_step_30444⟩ : aux_sym_2433 B y (n + 2)) =
            ∑ β, aux_sym_1749 β • ⟨_, P.aux_mem_lem_2168 hy E i c₀ (aux_sym_4486 B y β)⟩ := by
          apply Subtype.ext
          simp [s', Finset.sum_div, smul_div_assoc, Finset.mul_sum]
        rw [e, map_sum]
        simp only [map_smul, smul_eq_mul]
        rfl
      have hT : ∑ β, c β * algebraMap B' k (algebraMap B B' (val β (E, i, j))) = 0 := by
        have := congrFun hc (E, i, j)
        rw [h_step_53689, Fintype.linearCombination_apply] at this
        simpa [Finset.sum_apply, row] using this
      refine (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mp (?_ : algebraMap B' k _ = 0)
      rw [aux_sym_8385, map_sum, map_sum]
      simp only [map_mul, h_step_32939]
      rw [← mul_zero aux_sym_6987, ← hT, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    obtain ⟨sp, aux_sym_2720⟩ := hl
    have hmem : ∀ E i, y c₀ ^ (n + 2) * P.field E i (s' / y c₀ ^ n) ∈ 𝔪 • aux_sym_2433 B' y (n + 2) := by
      intro E i
      have e := congrArg (fun z : aux_sym_2433 B y (n + 2) => (z : K))
        (aux_sym_2720 ⟨_, P.aux_mem_lem_2168 hy E i c₀ h_step_30444⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      rw [e]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← algebraMap_smul B' (l j _) ((sp j : K))]
      exact Submodule.smul_mem_smul (aux_sym_1515 E i j) (aux_mem_lem_1703 y (n + 2) (sp j).2)
    have h_step_48598 : ∀ E i, P'.field E i (s' / y c₀ ^ n) ∈ 𝔪 • (aux_sym_7565 B' y c₀).toSubmodule := by
      intro E i
      have := mem_of_ideal_lem_57 𝔪 (hmem E i) c₀
      rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀)), ← h_step_16375] at this
    have hD := kaehler_submodule_mem_of_ideal_lem hy P' hf 𝔪 ⟨s' / y c₀ ^ n, aux_mem_lem_1704 h_step_30766 c₀⟩ h_step_48598
    obtain ⟨sec, h_step_24635⟩ := h_step_6366 𝔪
    obtain ⟨r₀, hr₀⟩ := mem_of_kaehler_submodule_lem hy aux_sym_4595 𝔪 (fun k => hs (𝔪 ^ k)) (hi 𝔪) sec c₀ h_step_24635 h_step_30766 hD
    have h₀ := eq_zero_of_ideal_lem_3 𝔪
      ((⟨s', h_step_30766⟩ : aux_sym_2433 B' y n) - r₀ • ⟨y c₀ ^ n, aux_mem_lem_235 y c₀ n⟩) hr₀
    have h_step_30306 : (⟨s', h_step_30766⟩ : aux_sym_2433 B' y n) = ∑ β, algebraMap B B' (aux_sym_1749 β) • mono β := by
      apply Subtype.ext
      simp [s', mono, algebraMap_smul]
    have h₁ : ∑ β, algebraMap B B' (aux_sym_1749 β) • ((1 : k) ⊗ₜ[B'] mono β) = r₀ • e₀ := by
      rw [tmul_sub, tmul_smul, h_step_30306, tmul_sum, sub_eq_zero] at h₀
      simpa only [tmul_smul] using h₀
    have hπ : aux_sym_6987 • π c = algebraMap B' k r₀ • e₀ := by
      rw [algebraMap_smul k r₀ e₀, ← h₁, h_step_19126, Fintype.linearCombination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← algebraMap_smul k (algebraMap B B' (aux_sym_1749 β)), h_step_32939, smul_smul]
    rw [Submodule.mem_span_singleton]
    refine ⟨aux_sym_6987⁻¹ * algebraMap B' k r₀, ?_⟩
    rw [mul_smul, ← hπ, inv_smul_smul₀ hdk]
  have hQ : Module.finrank k (𝔪.Fiber (aux_sym_2433 B' y n)) = r + 1 :=
    (Ideal.finrank_fiber_eq_finrank (M := aux_sym_2433 B' y n) 𝔪).trans h_step_30417
  have hU : Module.finrank k U ≤ 1 := by
    simpa using finrank_span_le_card ({e₀} : Set (𝔪.Fiber (aux_sym_2433 B' y n)))
  have hrange : Module.finrank k (LinearMap.range (U.mkQ ∘ₗ π)) = Module.finrank k (_ ⧸ U) := by
    rw [LinearMap.range_comp, hsurj, Submodule.map_top, Submodule.range_mkQ, finrank_top]
  have hq := Submodule.finrank_quotient_add_finrank U
  have hT := LinearMap.finrank_range_add_finrank_ker T
  have hS := LinearMap.finrank_range_add_finrank_ker (U.mkQ ∘ₗ π)
  have hmono := Submodule.finrank_mono aux_sym_5181
  rw [hrange] at hS
  have hrk : r ≤ Module.finrank k (LinearMap.range T) := by omega
  rw [h_step_53689, Fintype.range_linearCombination] at hrk
  obtain ⟨κ, a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' k row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Module.finrank k (Submodule.span k (Set.range row)) = Fintype.card κ := by
    rw [← aux_sym_2720, finrank_span_eq_card hli]
  let emb : Fin r ↪ κ := (Fin.castLEEmb (hcard ▸ hrk)).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨fun b => a (emb b), hli.comp emb emb.injective⟩

end aux_sym_5167.aux_sym_6953
