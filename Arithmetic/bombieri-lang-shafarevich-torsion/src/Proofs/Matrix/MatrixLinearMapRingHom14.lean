import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapComplex14
import Proofs.Matrix.MatrixSubgroupComplexEq3

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

namespace AuxNs5894

noncomputable def aux_sym_7811 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def aux_sym_7124 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (aux_sym_9092 (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem aux_eq_lem_1315 {n : ℕ} (i : Fin n ⊕ Fin n) : aux_sym_152 (aux_sym_7124 n i) = aux_sym_7811 n i := by
  rcases i with i | i <;> ext j <;> simp [aux_sym_7124, aux_sym_7811, aux_sym_152, Pi.single_apply] <;> split_ifs <;> simp

theorem eq_of_linear_map_lem_32 {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (aux_sym_152 a) = G (aux_sym_152 a)) : F = G :=
  (aux_sym_7811 n).ext fun i => by rw [← aux_eq_lem_1315, h]

noncomputable def linearMapDef_15 {n m : ℕ} (f : aux_sym_9092 (Fin n) →ₗ[ℚ] aux_sym_9092 (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (aux_sym_7811 n).constr ℝ fun i => aux_sym_152 (f (aux_sym_7124 n i))

theorem eq_of_linear_map_lem_45 {n m : ℕ} (f : aux_sym_9092 (Fin n) →ₗ[ℚ] aux_sym_9092 (Fin m)) (a : aux_sym_9092 (Fin n)) : linearMapDef_15 f (aux_sym_152 a) = aux_sym_152 (f a) := by
  have : (linearMapDef_15 f).restrictScalars ℚ ∘ₗ linearMapDef_43 = linearMapDef_43 ∘ₗ f :=
    (aux_sym_7124 n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change linearMapDef_15 f (aux_sym_152 _) = aux_sym_152 _
      rw [aux_eq_lem_1315, linearMapDef_15, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def matrixLinearMapRingHomDef_15 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := aux_sym_5201 Ω
  map_add' a b := by
    ext i
    simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [aux_sym_5201, aux_sym_822, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def linearMapDef_78 (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def matrixLinearMapComplexDef_12 {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end AuxNs5894

open AuxNs5894 in
theorem aux_sym_10053 : AuxNs5894 := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ AuxStruct291 (Fin g)) : (c * k) • p l ∈ AuxStruct291 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    matrix_linear_map_lt_lem X.aux_sym_5808 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : aux_sym_9092 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := aux_lem_17797 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.aux_sym_940 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.aux_decl_258 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ AuxStruct291 (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (aux_mem_lem_899 fun m hm => (aux_eq_lem_5783 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, aux_eq_lem_9292, hp.adjoint, keep, aux_eq_lem_7463]
  let Y : AuxNs3983 h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have aux_sym_9714 : matrixLinearMapRingHomDef_15 X.Ω ∘ₗ linearMapDef_15 φ = matrixLinearMapComplexDef_12 M ∘ₗ matrixLinearMapRingHomDef_15 W := eq_of_linear_map_lem_32 fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eq_of_linear_map_lem_45]
    exact linear b
  let χ : Hom Y X :=
    { aux_sym_1762 := φ
      real := linearMapDef_15 φ
      fld_2614 := eq_of_linear_map_lem_45 φ
      linear := ⟨M, fun a => LinearMap.congr_fun aux_sym_9714 a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (linearMapDef_78 g).compl₁₂ (linearMapDef_15 φ) (linearMapDef_15 φ) = linearMapDef_78 h := eq_of_linear_map_lem_32 fun a => eq_of_linear_map_lem_32 fun b => by
    rw [LinearMap.compl₁₂_apply, eq_of_linear_map_lem_45, eq_of_linear_map_lem_45]
    simp only [linearMapDef_78, LinearMap.mk₂_apply]
    rw [aux_sym_6777, aux_sym_6777, isometry]
  have cover : linearMapDef_15 φ ∘ₗ linearMapDef_15 ψ = q := eq_of_linear_map_lem_32 fun a => by
    simp only [LinearMap.comp_apply, eq_of_linear_map_lem_45]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨linearMapDef_15 ψ x, LinearMap.congr_fun cover x⟩⟩

end AuxNs4304.AuxNs98
