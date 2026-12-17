module

public import Proofs.Matrix.MatrixZmodPrimeEq21
public import Proofs.Matrix.MatrixSubmoduleZmod4
public import Proofs.Polynomial.PolyMatrixDetEq16
public import Proofs.Norm.PrimeComplexNormEqZero
public import Proofs.Matrix.MatrixZmodPrimeEq20
public import Proofs.Matrix.MatrixPrimeComplex

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

private theorem det_zmod_eq_lem_4 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem zmod_lem_11 (g : SL(2, ℤ)) (hψ : ψ.AuxStruct101 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).AuxStruct101 t := by
  exact hψ.aux_sym_120 g

private theorem zmod_eq_lem_178 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem aux_lem_3256 (hψ : ψ.AuxStruct101 t) : ψ.aux_decl_64.AuxStruct101 t := by
  exact hψ.aux_decl_76

private theorem eq_zero_of_complex_lem_15 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem eq_of_complex_lem_880 {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (eq_zero_of_complex_lem_15 hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem submodule_complex_mem_lem_11 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, AuxNs6518 p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : AuxNs6518 p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine eq_of_complex_lem_880 hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

omit [Fact p.Prime] in
private theorem sum_of_complex_lem_30 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, AuxNs6518 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem sum_of_complex_lem_18 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, AuxNs6518 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private theorem sum_of_complex_lem_7 {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def auxDef_220 : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem aux_eq_lem_226 (k l : ℕ) :
    auxDef_220 (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [auxDef_220]

private noncomputable def auxDef_1722 (S : AuxStruct7 p → MvPowerSeries (Fin 2) (aux_sym_540 p))
    (ψ : AuxStruct7 p) (k l : ℕ) : aux_sym_540 p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem AuxNs5506.zmod_complex_lt_lem_3 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k, auxDef_5660 k c ψ m₀ N₀ ≤ A) :
    ∃ (aux_sym_8801 : AuxStruct7 p → ℕ → ℍ → ℂ) (S : AuxStruct7 p → MvPowerSeries (Fin 2) (aux_sym_540 p))
      (K r : ℕ) (e : Fin r ≃ {ψ : AuxStruct7 p // ψ.AuxStruct101 t} × Fin (K + 1)) (n : ℕ)
      (m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p) (R : AuxStruct7 p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → AuxNs1798 A (complexDef_141 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, AuxNs6518 p A (aux_sym_8801 ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            aux_sym_540 p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, aux_sym_8801 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            auxDef_4210 c ψ m₀ N₀ then 0
          else aux_sym_8801 ψ ((k : ℤ) - (auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            auxDef_4210 c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.aux_decl_64)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * aux_sym_8801 (e i).1.1 (e i).2 τ₁ *
          aux_sym_8801 (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => aux_sym_8801 ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => aux_sym_8801 ψ.aux_decl_64 l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
          R ψ τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨aux_sym_8801, S, hS⟩ := H.zmod_complex_lt_lem_2 hp ht hA
  have h_step_51388 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k,
      AuxNs6518 p A (aux_sym_8801 ψ k) fun j => (auxDef_1722 S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have h_step_46739 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, AuxNs6518 p A (fun τ => aux_sym_8801 ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).AuxStruct101 t := zmod_lem_11 g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [AuxStruct7.aux_eq_lem_15848, zmod_eq_lem_178, AuxStruct7.aux_eq_lem_115] at h
    by_cases hk : (k : ℤ) < auxDef_4210 c ψ m₀ N₀ -
        auxDef_4210 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => aux_sym_8801 ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => aux_sym_8801 ψ k (g • τ)) = aux_sym_8801 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (auxDef_4210 c ψ m₀ N₀ -
            auxDef_4210 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have h_step_29544 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, aux_sym_8801 ψ k (g • τ) = aux_sym_8801 ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, AuxStruct7.aux_eq_lem_115, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : AuxStruct7 p // ψ.AuxStruct101 t} × ℕ → ℍ → ℂ := fun x => aux_sym_8801 x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    submodule_complex_of_zmod_lem (p := p) f A (fun x g => h_step_46739 x.1.1 x.1.2 g x.2)
      (fun x g hg τ => h_step_29544 x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, h_step_30557, h_step_8328, h_step_40114⟩ := exists_linearIndependent ℂ (Set.range f)
  have h_step_19817 : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (h_step_30557 x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype h_step_40114
    exact Set.finite_coe_iff.mp hli.finite
  have h_step_39786 : ∀ a ∈ B, ∃ x, f x = a := fun a ha => h_step_30557 ha
  choose idx hidx using h_step_39786
  set K : ℕ := h_step_19817.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with h_step_23840
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (h_step_19817.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : AuxStruct7 p // ψ.AuxStruct101 t} × Fin (K + 1))) ≃
      {ψ : AuxStruct7 p // ψ.AuxStruct101 t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : AuxStruct7 p // ψ.AuxStruct101 t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => aux_sym_8801 (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : AuxStruct7 p // ψ.AuxStruct101 t} × Fin (K + 1))) → ℕ → aux_sym_540 p :=
    fun i j => auxDef_1722 S (e i).1.1 (e i).2 j
  have hb : ∀ i, AuxNs6518 p A (b i) fun j => (β i j : ℂ) :=
    fun i => h_step_51388 _ (e i).1.2 _
  have h_step_26873 : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := h_step_8328 ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have aux_sym_10077 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k, (fun l => (auxDef_1722 S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => submodule_complex_mem_lem_11 hb (h_step_51388 ψ hψ k) (h_step_26873 (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k l,
      auxDef_1722 S ψ k l = auxDef_1722 S ψ.aux_decl_64 l k := by
    intro ψ hψ k l
    have h_step_16479 : ψ.aux_decl_64.AuxStruct101 t := aux_lem_3256 hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (aux_sym_540 p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.aux_decl_64)
    have hS' : AuxNs1798 A (complexDef_141 c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ h_step_16479).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.aux_eq_lem_5548 hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := AuxNs1798.aux_lem_392 (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold auxDef_1722
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ l, (fun k => (auxDef_1722 S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := aux_sym_10077 ψ.aux_decl_64 (aux_lem_3256 hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := sum_lt_of_submodule_complex_lem β
    (fun x : {ψ : AuxStruct7 p // ψ.AuxStruct101 t} => auxDef_1722 S x.1) (fun x k => aux_sym_10077 x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : AuxStruct7 p → Fin _ → Fin _ → aux_sym_540 p :=
    fun ψ => if h : ψ.AuxStruct101 t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * auxDef_1722 S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have h_step_34844 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (auxDef_1722 S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : aux_sym_540 p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : AuxStruct7 p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have aux_sym_1930 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_35933 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = aux_sym_8801 ψ k τ := by
    intro ψ hψ k τ
    have h1 := (sum_of_complex_lem_30 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (auxDef_1722 S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [h_step_34844 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((h_step_51388 ψ hψ k).2 τ))
  have h_step_33722 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = aux_sym_8801 ψ.aux_decl_64 l τ := by
    intro ψ hψ l τ
    have h1 := (sum_of_complex_lem_18 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (auxDef_1722 S ψ.aux_decl_64 l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, h_step_34844 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((h_step_51388 _ (aux_lem_3256 hψ) l).2 τ))
  have h_step_54224 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => aux_sym_8801 ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (sum_of_complex_lem_18 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← h_step_35933 ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have h_step_27019 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => aux_sym_8801 ψ.aux_decl_64 l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (sum_of_complex_lem_30 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← h_step_33722 ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have h_step_42453 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ → R ψ τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (auxDef_220.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * aux_sym_8801 ψ k τ₂)) (fun k => by
        have h0 := ((h_step_51388 ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, aux_eq_lem_226, auxDef_1722, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (h_step_54224 ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have aux_sym_6589 := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [aux_sym_6589]
    ring
  have h_step_23904 : ∀ ψ : AuxStruct7 p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (sum_of_complex_lem_7 fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (sum_of_complex_lem_7 fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨aux_sym_8801, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, h_step_54224 ψ hψ, h_step_27019 ψ hψ,
    H.lt_of_complex_lem_8 hψ (h_step_23904 ψ).1 (h_step_23904 ψ).2 (h_step_42453 ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ aux_sym_1930 _

theorem AuxNs5506.complex_sum_lem_15 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ k, auxDef_5660 k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → aux_sym_540 p) (n : ℕ)
      (m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p) (R : AuxStruct7 p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, AuxNs6518 p A (b i) fun k => β i k) ∧
      (∀ (ψ : AuxStruct7 p) τ₁ τ₂, ψ.AuxStruct101 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
        R ψ τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨aux_sym_8801, S, K, r, e, n, m, R, hn, h⟩ := H.zmod_complex_lt_lem_3 hF hp ht hA
  refine ⟨r, fun i => aux_sym_8801 (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end AuxNs3512.E
