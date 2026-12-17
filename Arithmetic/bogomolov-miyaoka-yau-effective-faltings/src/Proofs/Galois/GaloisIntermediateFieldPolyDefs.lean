module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq9
public import Proofs.IntermediateField.IntermediateFieldPolyFinsuppEq
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq11
public import Proofs.IntermediateField.IntermediateFieldPolyExpEq
public import Proofs.Galois.GaloisIntermediateFieldDerivation2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure AuxNs6697 (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ aux_decl_58 F k L x n
  mem : algebraMap K L (h / aux_sym_1376 F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem AuxNs6697.mul {h h' : K} (hh : R.AuxNs6697 F x z m h)
    (hh' : R.AuxNs6697 F x z n h') : R.AuxNs6697 F x z (m + n) (h * h') := by
  refine ⟨aux_mem_lem_2024 hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / aux_sym_1376 F x z ^ (m + n) = h / aux_sym_1376 F x z ^ m * (h' / aux_sym_1376 F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] [IsGalois F k] [CharZero F] in
variable (F) in
theorem AuxNs456.of_alg_hom_lem_211 (hz : R.AuxNs456 (algebraMap K L z)) : Transcendental F z :=
  (alg_hom_iff_lem_42 k L).1 hz.isSeparating.1

omit [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem AuxNs456.aux_ne_zero_lem_641 (hx : Transcendental F x) (hz : R.AuxNs456 (algebraMap K L z)) :
    aux_sym_1376 F x z ≠ 0 := by
  intro h0
  have e := alg_hom_eq_lem_232 k L hx z
  rw [h0, map_zero] at e
  exact (aux_iff_lem_1412 (alg_hom_lem_174 k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem aux_iff_lem_2018 (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / aux_sym_1376 F x z ^ n ∈ aux_decl_58 F k L z n ↔ h ∈ aux_decl_58 F k L x n := by
  rw [aux_lem_49, aux_lem_49, map_div₀, map_pow, alg_hom_eq_lem_232 k L hx]
  exact (aux_iff_lem_1362 (alg_hom_lem_174 k L hx) (alg_hom_lem_174 k L hz) n _).symm

theorem AuxNs456.aux_eq_lem_6146 (hx : Transcendental F x) (hz : R.AuxNs456 (algebraMap K L z))
    (hz' : R.AuxNs456 (algebraMap K L z')) :
    R.valuationDef (algebraMap K L (aux_sym_1376 F x z)) = R.valuationDef (algebraMap K L (aux_sym_1376 F x z')) := by
  have hX := alg_hom_lem_174 k L hx
  rw [alg_hom_eq_lem_232 k L hx, alg_hom_eq_lem_232 k L hx,
    aux_eq_lem_9095 hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.aux_eq_lem_6774 hz'.mem hz'.fld_1760, mul_one]

theorem iff_of_alg_hom_lem_7 (hx : Transcendental F x) (hz : R.AuxNs456 (algebraMap K L z))
    (hz' : R.AuxNs456 (algebraMap K L z')) {h : K} :
    R.AuxNs6697 F x z n h ↔ R.AuxNs6697 F x z' n h := by
  have key : algebraMap K L (h / aux_sym_1376 F x z ^ n) ∈ R.W ↔ algebraMap K L (h / aux_sym_1376 F x z' ^ n) ∈ R.W := by
    simp only [aux_iff_lem_1694, map_div₀, map_pow, AuxNs456.aux_eq_lem_6146 hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem AuxNs5679.alg_hom_sum_iff_lem {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ aux_decl_58 F k L x n)
    (ho : R.AuxNs5679 fun a => algebraMap K L (e a / aux_sym_1376 F x z ^ n)) (c : ι → F) :
    R.AuxNs6697 F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / aux_sym_1376 F x z ^ n = ∑ a, c a • (e a / aux_sym_1376 F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (AuxNs5679.alg_hom_sum_iff_lem_2 ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (AuxNs5679.alg_hom_sum_iff_lem_2 ho c).2 hc

omit [IsAlgClosed aux_sym_1352] in
theorem AuxNs6404.finrank_alg_hom_iff_lem_2 (h : R.AuxNs6404 K) (hx : Transcendental F x)
    (hz : R.AuxNs456 (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (aux_decl_58 F k L x n))) F (aux_decl_58 F k L x n),
      (R.AuxNs5679 fun a => algebraMap K L ((e a : K) / aux_sym_1376 F x z ^ n)) ∧
      ∀ c : Fin (finrank F (aux_decl_58 F k L x n)) → F,
        R.AuxNs6697 F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.of_alg_hom_lem_211 F
  have hw : aux_sym_1376 F x z ^ n ≠ 0 := pow_ne_zero _ (hz.aux_ne_zero_lem_641 hx)
  have := aux_lem_4437 k L hzt n
  obtain ⟨e', aux_sym_7719⟩ := h.finrank_alg_hom_exists_of_submodule_lem (aux_decl_58 F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = aux_sym_1376 F x z ^ n * g := fun g => rfl
  have aux_sym_5060 : (aux_decl_58 F k L z n).map (φ : K →ₗ[F] K) = aux_decl_58 F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← aux_iff_lem_2018 hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / aux_sym_1376 F x z ^ n, (aux_iff_lem_2018 hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ aux_sym_5060
  have hr : finrank F (aux_decl_58 F k L z n) = finrank F (aux_decl_58 F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / aux_sym_1376 F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.AuxNs5679 fun a => algebraMap K L ((e a : K) / aux_sym_1376 F x z ^ n) := by
    convert aux_sym_7719.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => AuxNs5679.alg_hom_sum_iff_lem (fun a => (e a).2) ho c⟩

theorem AuxNs6404.submodule_alg_hom_of_sum_lem (h : R.AuxNs6404 K) (hx : Transcendental F x)
    (hz : R.AuxNs456 (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ aux_sym_2928 k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.AuxNs6697 F x z n (e a))
    (hgen : ∀ f, R.AuxNs6697 F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span aux_sym_1352 (Set.range fun a => R.aux_sym_269 (algebraMap K L (e a / aux_sym_1376 F x z ^ n))) =
      submoduleDef_147 aux_sym_1352 (R.aux_sym_269 (algebraMap K L z)) n := by
  obtain ⟨sp, aux_sym_2720⟩ := h.aux_lem_417.aux_exists_lem_60
  have hzt := hz.of_alg_hom_lem_211 F
  have hw : aux_sym_1376 F x z ^ n ≠ 0 := pow_ne_zero _ (hz.aux_ne_zero_lem_641 hx)
  rw [aux_sym_2720.aux_eq_lem_13526 h.aux_lem_417 hz n]
  refine aux_sym_2720.submodule_alg_hom_eq_of_sum_lem h (D := (n : ℤ) • aux_sym_10661 k (algebraMap K L z))
    (E := aux_decl_58 F k L z n) ?_ (submodule_eq_lem_29 k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := aux_le_lem_5063 hz.isSeparating hn hg
    omega
  · exact (aux_iff_lem_2018 hx hzt).2 (he i).mem_sections
  · intro f hf h_step_44254
    have hf' : f * aux_sym_1376 F x z ^ n ∈ aux_decl_58 F k L x n := by
      rw [← aux_iff_lem_2018 hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * aux_sym_1376 F x z ^ n / aux_sym_1376 F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / aux_sym_1376 F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end AuxNs353

end aux_sym_5167.aux_sym_3096
