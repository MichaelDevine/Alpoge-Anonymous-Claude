import Proofs.Scheme.SchemeNumberFieldMvpolyMem
import Proofs.Matrix.MatrixLinearMapLocalRingMem5
import Proofs.Scheme.SchemeNumberFieldMvpoly6
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem5
import Proofs.Scheme.SchemeNumberFieldMatrix8
import Proofs.NumberField.NumberFieldMvpolyRingHomNonempty
import Proofs.NumberField.NumberFieldMatrixFinrankEqZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq8

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem norm_eq_of_number_field_ring_hom_lem {p : ℕ} [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p)
    {e : aux_sym_7787 →+* ℂ} (L : intermediateFieldDef_13)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : auxDef_1946 L),
      (∀ z, σ (e z) = e (s.1 z)) → ringHomPrimeNormDef_6 ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ :=
    mem_of_ring_hom_subfield_lem 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by
      simp
  rw [one_pow, pow_one] at hy
  have := aux_lem_8517
  refine ⟨y, hy, aux_sym_9762.aux_lem_33393 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_10 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem AuxNs3983.aux_eq_lem_10483 (X : AuxNs3983 g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : auxDef_12653 (Fin g)}
      (ha : m • a ∈ auxDef_6338 _)
    (hb : m • b ∈ auxDef_6338 _) :
      σ.1 (matrixComplexDef_110 X.Ω (aux_sym_10426 a) / matrixComplexDef_110 X.Ω (aux_sym_10426 b)) = matrixComplexDef_110 X.Ω
      (aux_sym_10426 a) / matrixComplexDef_110 X.Ω (aux_sym_10426 b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : auxDef_12758 X.lattice 2 0 := fun _ _ => ⟨0, by simp [auxDef_2073]⟩
  obtain ⟨d, d₀, hd⟩ :=
    complex_ne_zero_lem_31 (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : auxDef_12653 (Fin g)} (ha : m • a ∈ auxDef_6338 _) :
    σ.1 (matrixComplexDef_110 X.Ω (aux_sym_10426 a)) = d * matrixComplexDef_110 X.Ω (aux_sym_10426 a) := by
    obtain ⟨c, rfl⟩ := aux_eq_lem_14413 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := aux_mem_lem_2785 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [aux_sym_167, aux_decl_655, auxDef_850, aux_eq_zero_lem_1114, aux_eq_lem_15405, aux_eq_lem_14763,
      -nsmul_eq_mul] using aux_eq_lem_2603 (a' := c)
      ((matrixSubmoduleComplexDef_3 _ _ _).smul_mem d (aux_lem_9695 even_two dual)) (hd 0 dual) n₀ mem
        (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          aux_eq_lem_4417 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem aux_eq_lem_15881 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := coprime_exists_lem (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem aux_lem_23498 (hr : 2 ≤ r) : numberFieldRingHomPrimeDef_6 r := fun K _ e g k X p _ ι nd aux_sym_4978 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ :=
    not_forall.1 (mt (aux_eq_zero_lem_960 X.aux_sym_5808 X.aux_sym_5808.aux_lem_17611) fun z =>
    aux_ne_zero_lem_674 X.aux_sym_5808 one_ne_zero 0 (funext fun a => by
      simp [aux_sym_167, aux_decl_655, z]))
  obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_80 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) :
    ∃ (L : intermediateFieldDef_13) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ auxDef_6338 _ →
      ∃ y, e y = matrixComplexDef_110 X.Ω (aux_sym_10426 a) / matrixComplexDef_110 X.Ω (aux_sym_10426 a₀) ∧ ∃ w : L,
        ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set aux_sym_7787)) :=
      IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : intermediateFieldDef_13) := ⟨⟩
    refine ⟨_, this, fun a j ha => norm_eq_of_number_field_ring_hom_lem ι _ fun σ s h f =>
      X.aux_eq_lem_10483 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by
        positivity)
      (fun y hy => aux_eq_lem_15881 A₀ (fix _ fun z hz => ?_) (aux_sym_4978 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (aux_mem_lem_2785 ha (dvd_mul_left _ _)) (aux_mem_lem_2785 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = matrixComplexDef_110 X.Ω (aux_sym_10426 a) / matrixComplexDef_110 X.Ω
    (aux_sym_10426 a₀) by
    obtain ⟨N, N₀, hN⟩ := aux_ne_zero_lem_80 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : matrixComplexDef_110 X.Ω (aux_sym_10426 a) = matrixComplexDef_110 X.Ω (aux_sym_10426 a₀) * e (θ a) := by
    rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  have aux_sym_2332 : AuxNs2352 r (fun t => ι (E t)) fun a => ι (θ a) :=
    AuxNs2352.aux_lem_51 e.injective ι c₀ (by
      simpa only [hE, ← value] using aux_lem_9821 X.aux_sym_5808 r₀)
  obtain ⟨a₁, z₁, top⟩ :=
    aux_sym_2332.norm_ne_zero_lem_14 hr (norm_eq_of_prime_lem_2 nd)
    (of_ring_hom_complex_lem_37 X.aux_sym_5808 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (norm_ne_zero_of_number_field_ring_hom_lem ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha =>
      or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) :
    (matrixComplexDef_110 X.Ω (aux_sym_10426 a₁))⁻¹ * matrixComplexDef_110 X.Ω (aux_sym_10426 a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(matrixComplexDef_110 X.Ω (aux_sym_10426 a₁))⁻¹, ⟨(r : aux_sym_7787)⁻¹, aux_lem_19938.2 (by
    simp [norm_eq_of_prime_lem_2 nd]), by simp⟩,
    fun t => ⟨E t, aux_lem_19938.2 (norm_eq_lem_66 aux_sym_2332 t).le, hE t⟩, fun a =>
      ⟨one_ne_zero, fun b => ⟨_, aux_lem_19938.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := aux_mem_lem_1571 r₀ hb
  have := congrArg norm (aux_sym_2332.aux_sym_5201 (a + auxDef_8180 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, norm_eq_lem_66 aux_sym_2332, one_mul, eq] at this
  have one : ‖ι (θ (a + auxDef_8180 c) / θ a₁)‖ = 1 := by
    rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + auxDef_8180 c) / θ a₁)⁻¹, aux_lem_19938.2 ?_, by
    simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem sum_eq_of_linear_map_lem_4 (h_step_54887 : AuxNs628 Ω) (hW : AuxNs628 W) {φ : ι →
    auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin h)}
    (linear : ∀ i, matrixComplexDef_184 Ω W (φ i)) (d : ι → ℤ) :
      ∃ T : auxDef_5114 (Fin g) →L[ℝ] auxDef_5114 (Fin h),
      matrixLinearMapComplexDef_7 Ω W T.toLinearMap ∧ ∀ a, T (aux_sym_10426 a) = aux_sym_10426 (∑ i,
        d i • φ i a) := by
  obtain ⟨T, hT⟩ := eq_of_linear_map_lem_28 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ :=
    And.intro (aux_sym_2309 h_step_54887) (aux_sym_2309 hW)
  obtain ⟨M, hM⟩ := (s.iff_of_linear_map_lem t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      (s.iff_of_linear_map_lem t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => aux_lem_33020.induction_on (p := fun x =>
    matrixComplexDef_131 W (T x) = M *ᵥ matrixComplexDef_131 Ω x) x
    (isClosed_eq (by unfold matrixComplexDef_131 complexDef_592; fun_prop) (by
      unfold matrixComplexDef_131 complexDef_592; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem AuxNs3983.aux_lem_18517 (X : AuxNs3983 g k Γ) (hW : AuxNs628 W) {φ : ι →
    auxDef_12653 (Fin h) →ₗ[ℚ] auxDef_12653 (Fin g)}
    (linear : ∀ i, matrixComplexDef_184 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i,
      auxDef_2073 (φ i a) (φ i b) = auxDef_2073 a b)
    (aux_sym_1139 : ∀ x : ι → auxDef_12653 (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a,
      (∀ i, φ i a ∈ X.lattice) → a ∈ auxDef_6338 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ auxDef_6338 _, ∀ i, l • φ i a ∈ X.lattice) :
      ∃ Y : AuxNs3983 h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (aux_sym_1139 x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ :=
    AuxNs4048.aux_eq_lem_9824 X.action (fun i =>
    (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o =>
      ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans
        ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) :=
    X.aux_decl_258 hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i =>
    map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem aux_lem_32981 (hr : 2 ≤ r) : numberFieldMatrixRingHomDef r := fun K _ e g k X p _ ι nd aux_sym_4978 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ :=
    AuxNs4048.sum_eq_lem_786 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ AuxNs4048.auxDef_8038 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := aux_lem_16229 fun _ : Fin 8 => X.aux_sym_5808
  obtain ⟨W, w, lin⟩ : ∃ W, AuxNs628 W ∧ matrixComplexDef_184 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_17 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_of_linear_map_lem block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_10426 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ :=
    And.intro (aux_sym_2309 w) (aux_sym_2309 block)
  have back : matrixComplexDef_184 _ W T.symm.toLinearMap := (s'.iff_of_linear_map_lem s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.iff_of_linear_map_lem s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (linearMapDef_21 i ∘ₗ T.toLinearMap) ∘ₗ linearMapDef_72 q.symm
  let ψ (i : Fin 8) :=
    linearMapDef_72 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_60 (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (linearMapDef_72 q (T.symm a)) = linearMapDef_21 i a :=
    congrArg (linearMapDef_21 i) ((congrArg T (aux_eq_lem_4699 q.symm _)).trans
      (T.apply_symm_apply a))
  have aux_sym_2944 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ auxDef_6338 _ := by
    simpa only [aux_eq_lem_4699] using aux_mem_lem_509 q
      (z.low (linearMapDef_72 q.symm a) o)
  have isometry (a b) : ∑ i, auxDef_2073 (φ i a) (φ i b) = auxDef_2073 a b :=
    ((sum_eq_lem_471 _ _).symm.trans (z.sp _ _)).trans
      (aux_eq_lem_12145 q.symm a b)
  have reindex : matrixComplexDef_184 (W.submatrix q q) W (linearMapDef_72 q.symm) := by
    simpa using AuxNs4048.of_matrix_complex_lem_27 q.symm (W.submatrix q q)
  have down (i) : matrixComplexDef_184 _ _ (φ i) :=
    of_matrix_linear_map_lem_9 reindex (of_matrix_linear_map_lem_9 lin (aux_lem_20010 i))
  have up (i) : matrixComplexDef_184 _ _ (ψ i) :=
    of_matrix_linear_map_lem_9 (of_matrix_linear_map_lem_9 (aux_lem_6587 (W := fun _ : Fin 8 =>
    X.Ω) i) back) (AuxNs4048.of_matrix_complex_lem_27 q W)
  obtain ⟨Y, hY, fix⟩ :=
    X.aux_lem_18517 (aux_lem_26622 q w) down isometry (fun x =>
    ⟨_, fun i => pi i (auxDef_7158 x)⟩) low z.ne
    fun a o i => z.up _ (aux_mem_lem_509 q.symm o) i
  obtain ⟨κ, bal⟩ :=
    aux_lem_23498 hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (aux_sym_4978 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, aux_sym_9056, hN⟩ :=
    sum_eq_of_linear_map_lem_4 X.aux_sym_5808 (aux_lem_26622 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_step_15863, hQ'⟩ := sum_eq_of_linear_map_lem_4 X.aux_sym_5808 (aux_lem_26622 q w) up d
  obtain ⟨Q, aux_sym_6863, hQ⟩ := sum_eq_of_linear_map_lem_4 (aux_lem_26622 q w) X.aux_sym_5808 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by
    simp [aux_sym_2944, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨aux_lem_26622 q w,
    ⟨aux_sym_9056, h_step_15863, aux_sym_6863⟩,
    fun x => aux_lem_33020.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by
      fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ aux_iff_lem_353.1 (low _ fun i =>
      part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (aux_mem_lem_509 q.symm
      (aux_mem_lem_1041 m)), aux_eq_lem_2621 m ▸ hQ _⟩, one_ne_zero,
    aux_lem_33020.induction_on₂ (p := fun x y =>
      auxDef_850 (N x) (N y) = (1 : ℕ) * auxDef_850 x y)
      (isClosed_eq (by unfold auxDef_850; fun_prop) (by
        unfold auxDef_850; fun_prop)) fun a b => ?_,
    fun x y => (aux_lem_33020.prodMap aux_lem_33020).induction_on
      (p := fun x : _ × _ => auxDef_850 (Q' x.1) x.2 =
      (1 : ℕ) * auxDef_850 x.1 (Q x.2)) (x, y) (isClosed_eq (by
        unfold auxDef_850; fun_prop) (by unfold auxDef_850; fun_prop)) fun a => ?_,
    fun x => aux_lem_33020.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by
      fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, aux_sym_2944, Pi.single_apply, d₁]
  · simp only [hN, aux_eq_lem_5770, ← isometry, part]
    simp [Pi.single_apply, aux_eq_lem_7429, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', aux_eq_lem_5770, ← isometry, part]
    simp [aux_eq_lem_7429, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_14763]
    rw [← natCast_zsmul]
    simp

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open NumberField Matrix

variable {g k q n r s : ℕ} {F F' : auxDef_5114 (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ} {a a' : auxDef_12653 (Fin g)}

private theorem aux_eq_lem_5924 (hq : Even q) (h' : AuxNs3529 X.Ω X.lattice q F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
      (h : AuxNs3684 (X.action σ) n a a') :
    σ.1 (F (aux_sym_10426 a)) = F' (aux_sym_10426 a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.aux_lem_10226 σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.aux_lem_190 (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.aux_eq_lem_5783 hl (h.aux_mem_lem_30 n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.aux_eq_lem_2603 h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (aux_sym_10426 a'),
    aux_decl_655, aux_eq_lem_8864, aux_eq_lem_6804, aux_eq_lem_9292,
    ← aux_eq_lem_7463, hz, eq_of_complex_lem_233 (t := 0) (q * z) (by push_cast; ring), aux_eq_lem_15405, one_mul]

private theorem eq_zero_of_continuous_lem_2 (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (aux_sym_10426 a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ =>
    ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by
      rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by
      positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • auxDef_9362 (fun i => ⌊r ^ j / k * x.1 i⌋,
    fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [aux_eq_lem_4417 (by positivity)]; exact X.exponent _ (aux_mem_lem_1041 _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by
    simpa [aux_sym_10426, auxDef_9362] using key _

end

variable {K : intermediateFieldDef_13} [NumberField K] {e : aux_sym_7787 →+* ℂ}
    {X : AuxNs3983 g k (ringHomSubgroupDef (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : aux_sym_7787 →+* PadicAlgCl p}

private theorem complex_lem_277 (s₀ : s ≠ 0) (hs : Even s) (cont : X.ringHomComplexFinsetDef e) {κ : ℂ}
    (aux_sym_6518 : κ ≠ 0)
    (hκ : ∀ a, κ * matrixComplexDef_110 X.Ω (aux_sym_10426 a) ∈ (aux_decl_438 ι).toSubring.map e) :
      ∃ (n : ℕ) (Φ : Fin n → auxDef_5114 (Fin g) → ℂ),
      (∀ i, AuxNs3529 X.Ω X.lattice (s ^ 2) (Φ i) ∧
        (∀ σ, AuxNs2310 σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (aux_sym_10426 a) ∈ (aux_decl_438 ι).toSubring.map e) ∧
      matrixSubmoduleComplexDef_3 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, aux_sym_1933⟩ := X.complex_eq_lem_703 s₀ hs
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  let G (b : {b : auxDef_246 (Fin g) (s * k) // auxDef_12758 X.lattice s (auxDef_8180 b)}) :
    matrixSubmoduleComplexDef_3 X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.aux_lem_9695 hs b.2⟩
  have span : matrixSubmoduleComplexDef_3 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) :=
    fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.sum_lem_116 s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : auxDef_12758 X.lattice s (auxDef_8180 b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ aux_sym_6518).1 (Submodule.subset_span ⟨⟨b, d⟩,
        rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ aux_decl_438 ι :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← eq_of_complex_lem_295, eq_of_complex_lem_233 (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), aux_eq_lem_15405]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (aux_sym_10426 a) ∈ (aux_decl_438 ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_,
      root (auxDef_2073 (auxDef_8180 b.1) (s • a)),
      rfl⟩) (hκ (s • a + auxDef_8180 b.1)) using 1
    rw [hε, mul_left_comm, aux_eq_lem_8864, ← Complex.ofReal_ratCast, ← aux_eq_lem_6804,
      aux_eq_lem_14763]
    simp [G, aux_sym_167, aux_decl_655]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧
    (G b).1 (aux_sym_10426 a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero aux_sym_6518 (aux_ne_zero_lem_674 X.aux_sym_5808 s₀ _) (X.aux_eq_zero_lem_1783 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set aux_sym_7787)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ :=
    complex_le_of_number_field_finrank_lem (e.comp (algebraMap L aux_sym_7787)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := submodule_complex_le_of_subgroup_lem (Γ := ringHomSubgroupDef (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by
    rw [map_mul]; rfl) aux_sym_1933 (G b) fun σ h => by
    have aux_sym_6437 := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.complex_ne_zero_lem_31 s₀ hs aux_sym_6437
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.aux_eq_lem_12338 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, aux_sym_6518] using (hd _ b.2).smul κ))
    have v := X.aux_eq_lem_2603 (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (aux_sym_6437 _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc,
        mul_nsmul,
        aux_eq_lem_4417 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : matrixSubmoduleComplexDef_3 X.Ω X.lattice (s ^ 2)) (h : ∀ a,
    IsAlgebraic ℚ (Ψ.1 (aux_sym_10426 a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (aux_sym_10426 a) ∈ (aux_decl_438 ι).toSubring.map e := by
    choose z hz using fun a => AuxNs92.eq_of_ring_hom_complex_lem_75 e (h a)
    have : z ∈ Submodule.span aux_sym_7787 (Set.range y) := by
      refine submodule_mem_of_ring_hom_complex_lem e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ aux_sym_10426 Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (AuxNs43.aux_lt_lem_821 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a =>
      ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ aux_decl_438 ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (aux_lem_19938.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, AuxNs43.norm_eq_lem_20,
      inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans AuxNs43.aux_lt_lem_821) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m =>
    scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).aux_lem_21.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.aux_ne_zero_lem_470 a'
    obtain ⟨u, u₁, aux_sym_2424⟩ := X.aux_mem_lem_1015 (t j) (n := 2 * n) (by positivity) a'
    rw [← X.aux_eq_lem_2603 (ρ _ (G x.1)).2 (conj _ _) n₀ (aux_sym_2424 n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘
    (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [aux_sym_1933, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem aux_lem_17037 : numberFieldRingHomComplexDef_17 := by
  rintro K _ e g k X w E r s π hr s₀ hs aux_sym_4779 aux_sym_4978 cont ⟨κ, aux_sym_6518, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : auxDef_1946 K) : ∃ σ : ringHomSubgroupDef (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (complex_eq_of_ring_hom_lem_17 e γ.1).elim fun σ h => ⟨⟨σ, by
      rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : AuxNs3529 X.Ω X.lattice d F) (c : ∀ σ,
    AuxNs2310 σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (aux_sym_10426 a) = e z) (γ : auxDef_1946 K)
        (f : ringHomPrimeNormDef_6 E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ aux_eq_lem_5924 hd h (c σ) (r₀ j) ha
      (aux_sym_4978 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul,
      aux_eq_lem_4417 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := complex_lem_277 s₀ hs cont aux_sym_6518 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := matrix_complex_eq_of_ring_hom_lem_2 E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.aux_lem_10226 σ (r₀ j) a
      exact ⟨⟨a', j, h.aux_mem_lem_30 (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂,
          aux_eq_lem_5924 ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (aux_sym_10426 t) := by
      simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩,
      fun σ l =>
      Finset.sum_induction _ (fun F => AuxNs2310 σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (eq_zero_of_continuous_lem_2 (X := X) hr (sub_mem (sum_mem fun l _ =>
            Submodule.smul_mem _ _ (form l))
            (show _ ∈ matrixSubmoduleComplexDef_3 _ _ _ from (hΦ i).1)).1.continuous_lem_6 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := aux_sym_9762.aux_lem_33393 K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ aux_sym_5398 w ↔ ‖E.e a‖ ≤ 1 :=
    norm_iff_lem_36 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show aux_sym_5398 w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := aux_sym_5398 w) aux_sym_4779]
    refine fun q => q.exists_right_inv.elim fun b hb =>
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : aux_sym_7787) * _ = 1 from congrArg (fun x : aux_sym_5398 w =>
      ((x : K) : aux_sym_7787)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), aux_lem_19938.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : aux_sym_7787) = (π : K) * (b : K) from congrArg
    (fun x : aux_sym_5398 w => ((x : K) : aux_sym_7787)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326
namespace AuxNs4304

theorem aux_lem_32008 : numberFieldDef_135 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => aux_sym_2005 K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) :=
    ne_of_prime_lem_3 hr aux_lem_27156 aux_lem_5480 aux_lem_12552
    (aux_lem_2018 hr.two_le) (aux_lem_32981 hr.two_le) aux_lem_17037
    (aux_lem_23498 hr.two_le) aux_lem_20356 K A w
  obtain ⟨E⟩ : Nonempty (aux_decl_879 w) := (aux_nonempty_lem_13 w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, aux_lem_4587 φ, ⟨φ⟩⟩

end AuxNs4304

end
