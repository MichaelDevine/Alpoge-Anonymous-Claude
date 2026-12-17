module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open MvPolynomial Finset

namespace AuxNs5988

section AuxNs4317

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def coeffSumDef_7 (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem coeff_eq_lem_186 (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (coeffSumDef_7 d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [coeffSumDef_7, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem eq_of_derivation_mvpoly_lem_2 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    coeffSumDef_7 d (p + q) = coeffSumDef_7 d p + coeffSumDef_7 d q := by
  ext γ; simp [coeff_eq_lem_186]

theorem eq_of_derivation_mvpoly_lem_9 (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    coeffSumDef_7 d (c • p) = c • coeffSumDef_7 d p := by
  ext γ; simp [coeff_eq_lem_186]

theorem mvpoly_eq_of_derivation_lem (d : Derivation k L L) (c : L) :
    coeffSumDef_7 d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [coeff_eq_lem_186, coeff_C]; split_ifs <;> simp

theorem eq_of_derivation_mvpoly_lem_16 (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    coeffSumDef_7 d (C c * p) = C (d c) * p + C c * coeffSumDef_7 d p := by
  ext γ; simp [coeff_eq_lem_186, coeff_C_mul, Derivation.leibniz]; ring

theorem eq_of_derivation_mvpoly_lem_11 (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    coeffSumDef_7 d (X i * p) = X i * coeffSumDef_7 d p := by
  classical
  ext γ; simp only [coeff_eq_lem_186, coeff_X_mul']; split_ifs <;> simp

theorem eq_of_derivation_mvpoly_lem_3 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    coeffSumDef_7 d (p * q) = p * coeffSumDef_7 d q + q * coeffSumDef_7 d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [eq_of_derivation_mvpoly_lem_16, mvpoly_eq_of_derivation_lem]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, eq_of_derivation_mvpoly_lem_2, eq_of_derivation_mvpoly_lem_2, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, eq_of_derivation_mvpoly_lem_11, h, mul_comm p (X i), eq_of_derivation_mvpoly_lem_11]
    ring

theorem mvpoly_eq_zero_of_derivation_lem_2 (d : Derivation k L L) : coeffSumDef_7 d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, mvpoly_eq_of_derivation_lem, Derivation.map_one_eq_zero, C_0]

theorem sum_eq_of_finset_lem_65 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem aux_eq_lem_95 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ aux_sym_9412 ∈ antidiagonal n, n.choose aux_sym_9412.1 • (δ^[aux_sym_9412.1] p * δ^[aux_sym_9412.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun aux_sym_9412 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def derivationMvpolyDef (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem aux_eq_lem_4457 [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem sum_eq_of_derivation_mvpoly_lem [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    derivationMvpolyDef δ n (p * q) = ∑ aux_sym_9412 ∈ antidiagonal n, derivationMvpolyDef δ aux_sym_9412.1 p * derivationMvpolyDef δ aux_sym_9412.2 q := by
  rw [derivationMvpolyDef, aux_eq_lem_95, Finset.smul_sum]
  refine sum_congr rfl fun aux_sym_9412 hij => ?_
  rw [derivationMvpolyDef, derivationMvpolyDef, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    aux_eq_lem_4457 (mem_antidiagonal.1 hij)]

theorem eq_zero_of_derivation_mvpoly_lem_3 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    derivationMvpolyDef δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [derivationMvpolyDef]
  | succ n =>
    rw [derivationMvpolyDef, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def powerSeriesDef_23 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => derivationMvpolyDef δ m (C f)
  map_one' := by ext m; simp [eq_zero_of_derivation_mvpoly_lem_3, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, sum_eq_of_derivation_mvpoly_lem]
  map_zero' := by ext m; simp [derivationMvpolyDef]
  map_add' f g := by ext m; simp [derivationMvpolyDef, iterate_map_add]

theorem power_series_coeff_eq_of_derivation_lem [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (powerSeriesDef_23 δ f) = derivationMvpolyDef δ m (C f) :=
  PowerSeries.coeff_mk m fun m => derivationMvpolyDef δ m (C f)

theorem of_derivation_mvpoly_lem_10 (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (coeffSumDef_7 d p).IsHomogeneous n := by
  intro γ hγ
  rw [coeff_eq_lem_186] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem sum_eq_lem_231 (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem of_mvpoly_lem_239 {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (matrixDetDef_10 c D).IsHomogeneous (D ^ 2) := by
  rw [matrixDetDef_10, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← sum_eq_lem_231 D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem aux_iff_lem_36 (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem mvpoly_alg_hom_mem_lem_3 {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    matrixDetDef_10 c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [matrixDetDef_10, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def derivationDef_51 (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * coeffSumDef_7 (d a) p
  map_add' p q := by simp only [eq_of_derivation_mvpoly_lem_2, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [eq_of_derivation_mvpoly_lem_9, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [mvpoly_eq_zero_of_derivation_lem_2]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, eq_of_derivation_mvpoly_lem_3, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem sum_eq_lem_38 (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    derivationDef_51 d p = ∑ a, X a * coeffSumDef_7 (d a) p := rfl

theorem sum_eq_of_derivation_lem_18 (d : σ → Derivation k L L) (c : L) :
    derivationDef_51 d (C c) = ∑ a, X a * C (d a c) := by
  simp only [sum_eq_lem_38, mvpoly_eq_of_derivation_lem]

theorem eq_zero_of_derivation_lem_62 (d : σ → Derivation k L L) (i : σ) : derivationDef_51 d (X i) = 0 := by
  rw [sum_eq_lem_38]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, eq_of_derivation_mvpoly_lem_11, mvpoly_eq_zero_of_derivation_lem_2, mul_zero,
    mul_zero]

theorem eq_of_derivation_mvpoly_lem_12 (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (derivationDef_51 d)^[n] (X i * p) = X i * (derivationDef_51 d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      eq_zero_of_derivation_lem_62, smul_zero, add_zero, smul_eq_mul]


theorem mvpoly_power_series_of_derivation_lem [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (powerSeriesDef_23 (derivationDef_51 d) f) =
      ∑ a, PowerSeries.C (X a) * powerSeriesDef_23 (derivationDef_51 d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, powerSeriesDef_23, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [derivationMvpolyDef, Function.iterate_succ_apply, sum_eq_of_derivation_lem_18, sum_eq_of_finset_lem_65]
  simp only [eq_of_derivation_mvpoly_lem_12, derivationMvpolyDef, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem of_derivation_mvpoly_lem_11 (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (derivationDef_51 d p).IsHomogeneous (n + 1) := by
  rw [sum_eq_lem_38]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (of_derivation_mvpoly_lem_10 _ hp)

theorem of_derivation_lem_138 (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (derivationMvpolyDef (derivationDef_51 d) n (C f)).IsHomogeneous n := by
  have h : ((derivationDef_51 d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact of_derivation_mvpoly_lem_11 d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem mvpoly_alg_hom_mem_of_derivation_lem_3 (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    derivationMvpolyDef (derivationDef_51 d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (derivationDef_51 d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', sum_eq_lem_38]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [aux_iff_lem_36]
      intro γ
      rw [coeff_eq_lem_186]
      exact hd a _ ((aux_iff_lem_36 F _).1 ih γ)
  rw [derivationMvpolyDef, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end AuxNs4317


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι))

theorem aux_mem_lem_1250 (j : 𝓑.AuxNs73) (f : K) : P.x (.inl j) f ∈ P.aux_sym_60 (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem mem_of_derivation_lem_30 (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.aux_sym_60 (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.aux_sym_60 (Set.range Sum.inl)) : d y ∈ P.aux_sym_60 (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem aux_mem_lem_2470 (i : 𝓑.AuxNs73 ⊕ ι) {y : P.L} (hy : y ∈ P.aux_sym_60 (Set.range Sum.inl)) :
    P.pd i y ∈ P.aux_sym_60 (Set.range Sum.inl) := by
  refine mem_of_derivation_lem_30 P _ (fun j f => ?_) hy
  rw [P.fld_2950]
  split_ifs with h
  · subst h; exact aux_mem_lem_1250 P j _
  · exact zero_mem _

theorem matrix_mem_lem_2 (a j : 𝓑.AuxNs73) :
    (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j ∈ P.aux_sym_60 (Set.range Sum.inl) := by
  let M : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 (P.aux_sym_60 (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨aux_sym_317 P (.inl j) b, aux_mem_lem_1250 P j _⟩
  have hM : (Matrix.of fun j b => aux_sym_317 P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem aux_mem_lem_2782 (a : 𝓑.AuxNs73) {y : P.L} (hy : y ∈ P.aux_sym_60 (Set.range Sum.inl)) :
    aux_decl_104 P a y ∈ P.aux_sym_60 (Set.range Sum.inl) := by
  simp only [aux_decl_104, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (matrix_mem_lem_2 P a j) (aux_mem_lem_2470 P _ hy)

theorem aux_mem_lem_2104 (e : ℕ) : aux_decl_270 P e ∈ P.aux_sym_60 (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (aux_mem_lem_1250 P j _)

end Flow

end AuxNs5988

open AuxNs5988 in
theorem aux_lem_24446 : AuxNs5988 := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨powerSeriesDef_23 (derivationDef_51 (aux_decl_104 P)), fun f m => power_series_coeff_eq_of_derivation_lem _ f m,
    fun f => mvpoly_power_series_of_derivation_lem (aux_decl_104 P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact of_mvpoly_lem_239 (fun m => of_derivation_lem_138 (aux_decl_104 P) _ m) D
  · have hf : aux_decl_270 P e / aux_decl_270 P 0 ∈ P.aux_sym_60 (Set.range Sum.inl) := div_mem (aux_mem_lem_2104 P e) (aux_mem_lem_2104 P 0)
    exact (aux_iff_lem_36 _ _).1
      (mvpoly_alg_hom_mem_lem_3 _ (fun m => mvpoly_alg_hom_mem_of_derivation_lem_3 _ (aux_decl_104 P) (fun a _ hy => aux_mem_lem_2782 P a hy) hf m) D) β

end AuxNs3019.AuxNs6255
