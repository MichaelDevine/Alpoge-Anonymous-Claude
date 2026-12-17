import Proofs.Matrix.MatrixDetComplexEq28

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g M : ℕ}

abbrev aux_sym_8258 (p : aux_sym_6959 g) : aux_sym_3628 g := sym (Pi.single p 1)
def aux_sym_9789 (p : aux_sym_6959 g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * aux_sym_8258 p q.1 q.2 * f q.1 q.2
theorem of_complex_lem_301 {ν : Type} {φ : ν → complexDef_360 g → ℂ} {b : ℕ} (p : aux_sym_6959 g) {f : Fin g → Fin g → complexDef_360 g → ℂ} (h : ∀ i j, aux_sym_360 φ b (f i j)) :
    aux_sym_360 φ b fun v => aux_sym_9789 p fun i j => f i j v := aux_sym_360.aux_sym_39 _ fun q => (h q.1 q.2).aux_sym_828 _
theorem eq_of_complex_lem_253 (p : aux_sym_6959 g) (f f' : Fin g → Fin g → ℂ) : aux_sym_9789 p (fun i j => f i j + f' i j) = aux_sym_9789 p f + aux_sym_9789 p f' := by
  simp only [aux_sym_9789, mul_add, Finset.sum_add_distrib]
theorem sum_eq_of_complex_lem_16 (p : aux_sym_6959 g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, aux_sym_9789 p (f k) * a k = aux_sym_9789 p fun i j => ∑ k, f k i j * a k := by
  simp only [aux_sym_9789, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem eq_of_complex_lem_957 (p : aux_sym_6959 g) (x y : Fin g → ℂ) :
    aux_sym_9789 p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ aux_sym_8258 p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, aux_sym_9789 p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ aux_sym_8258 p *ᵥ y) := fun x y => by
    simp only [aux_sym_9789, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [eq_of_complex_lem_253, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, aux_lem_21318, dotProduct_comm]; ring

section
variable (aux_sym_7527 : convexComplexExpDef) (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) (p : aux_sym_6959 g) {μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (f : AuxNs1027 μ) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g)
include aux_sym_7527 aux_sym_4847 hM f aux_sym_6589
theorem aux_sym_6653 : AuxNs242 v (aux_sym_7814 M p v) (fun u => μ 1 u / aux_sym_8380 M u) (aux_sym_9789 p fun i j => μ (aux_sym_2416 M v i j) v / aux_sym_8380 M v) := by
  simpa only [Pi.one_apply, mul_one, aux_sym_9789] using sum_of_complex_lem_31 aux_sym_7527 f aux_sym_6589 aux_sym_4847 hM p (complex_lem_246 aux_sym_7527)
theorem aux_sym_1538 : ∃ d : Fin g → ℂ, (∀ j, AuxNs242 v (aux_sym_7814 M p v) (fun u => μ (fun x => x j) u / aux_sym_8380 M u) (d j)) ∧
    ∀ k, (d ᵥ* (aux_sym_5487 M v)⁻¹) k = aux_sym_9789 p (fun i j => μ (aux_sym_9490 M v i j k) v / aux_sym_8380 M v) +
      ((fun l => μ (aux_sym_10534 M v l) v / aux_sym_8380 M v) ᵥ* (aux_sym_8258 p * (2 * Real.pi * I : ℂ) • aux_sym_260 M v)) k := by
  refine ⟨fun l => aux_sym_9789 p fun i j => μ (fun u => aux_sym_2416 M v i j u * u l) v / aux_sym_8380 M v,
    fun j => sum_of_complex_lem_31 aux_sym_7527 f aux_sym_6589 aux_sym_4847 hM p (aux_lem_2488 aux_sym_7527 j), fun k => ?_⟩
  have c := fun z i => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 z) (aux_lem_2794 aux_sym_7527 M v i)
  have e : ∀ i j, ∑ l, μ (fun u => aux_sym_2416 M v i j u * u l) v / aux_sym_8380 M v * (aux_sym_5487 M v)⁻¹ l k = μ (aux_sym_9490 M v i j k) v / aux_sym_8380 M v +
      (aux_sym_260 M v i k * (μ (aux_sym_10534 M v j) v / aux_sym_8380 M v) + aux_sym_260 M v j k * (μ (aux_sym_10534 M v i) v / aux_sym_8380 M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← aux_sym_719 aux_sym_7527 f aux_sym_6589 (aux_lem_10104 aux_sym_7527 v i j), ← f.aux_sym_828, ← f.aux_sym_828, ← f.add' (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) (c _ _) (c _ _),
      ← f.add' (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) (aux_lem_19817 aux_sym_7527 v i j k) (aux_sym_5575 aux_sym_7527 (c _ _) (c _ _))]
    congr 2; funext u; simp only [aux_sym_2416, aux_sym_9490]; ring
  refine (sum_eq_of_complex_lem_16 p (fun l i j => μ (fun u => aux_sym_2416 M v i j u * u l) v / aux_sym_8380 M v) _).trans ?_
  simp only [e]
  rw [eq_of_complex_lem_253, eq_of_complex_lem_957 p _ fun i => aux_sym_260 M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem aux_lem_13904 : auxDef_9676 := by
  intro aux_sym_7527 aux_sym_1193 aux_sym_4847 aux_sym_7230 g M hM
  have aux_sym_8091 := aux_lem_3604 aux_sym_7527 aux_sym_1193 aux_sym_7230 hM
  have aux_sym_3215 := aux_lem_19788 aux_sym_7527 aux_sym_7230 hM
  have nb : ∀ v ∈ aux_sym_6687 g, ∀ᶠ u in 𝓝 v, u ∈ aux_sym_6687 g := fun v aux_sym_6589 => (aux_sym_7527 g).2.2.2.2.1.mem_nhds aux_sym_6589
  have ne : ∀ v ∈ aux_sym_6687 g, ∀ i j c, aux_sym_4578 M (aux_sym_2758 i + aux_sym_2758 j) c 1 v ≠ 0 := fun v aux_sym_6589 => ((aux_sym_4847 g M hM).2.2 v aux_sym_6589).1
  have n1 : ∀ v ∈ aux_sym_6687 g, ∀ i, aux_sym_4578 M (aux_sym_2758 (some i)) 0 1 v ≠ 0 := fun v aux_sym_6589 i => by simpa [aux_sym_2758] using ne v aux_sym_6589 (some i) none 0
  have n0 : ∀ v ∈ aux_sym_6687 g, aux_sym_8380 M v ≠ 0 := fun v aux_sym_6589 => aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0
  have aux_sym_6050 : ∀ v ∈ aux_sym_6687 g, (aux_sym_5487 M v).det ≠ 0 := fun v aux_sym_6589 => ((aux_sym_4847 g M hM).2.2 v aux_sym_6589).2.1
  let o : aux_sym_6119 g M := fun _ => ⟨0, hM.aux_sym_233⟩
  have aux_sym_1850 : ∀ i j, aux_sym_360 (aux_sym_4184 M) 1 fun v => aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 i + aux_sym_2758 j) 0 1 v := fun i j =>
    aux_sym_360.aux_sym_353 (φ := aux_sym_4184 M) (.inr (.inr ((i, j), o)))
  have aux_sym_7635 : ∀ i, aux_sym_360 (aux_sym_4184 M) 1 fun v => aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 (some i)) 0 1 v := fun i => by simpa [aux_sym_2758] using aux_sym_1850 (some i) none
  have h_step_46327 : ∀ {μ}, AuxNs1027 μ → ∀ v ∈ aux_sym_6687 g, ∀ k, μ (aux_sym_10534 M v k) v / aux_sym_8380 M v =
      ∑ j, μ (fun x => x j) v / aux_sym_8380 M v * (aux_sym_5487 M v)⁻¹ j k := fun f v aux_sym_6589 k => by
    have := aux_sym_719 (M := M) aux_sym_7527 f aux_sym_6589 (complex_lem_246 aux_sym_7527) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : aux_sym_6959 g) (μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) v => aux_sym_9789 p fun i j => μ (aux_sym_2416 M v i j) v / aux_sym_8380 M v
  let d3 := fun (p : aux_sym_6959 g) (μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) k v => aux_sym_9789 p fun i j => μ (aux_sym_9490 M v i j k) v / aux_sym_8380 M v
  let ρ : aux_sym_6959 g → complexDef_360 g → aux_sym_3628 g := fun p v => of fun l k => (d3 p (aux_sym_4578 M (aux_sym_2758 (some l)) 0) k v -
    (1 : aux_sym_3628 g) l k * d2 p (aux_sym_4578 M (aux_sym_2758 (some l)) 0) v) * (aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 (some l)) 0 1 v)
  have h_step_43581 : ∀ p l k, aux_sym_360 (aux_sym_4184 M) 91 fun v => ρ p v l k := fun p l k =>
    ((of_complex_lem_301 p fun i j => (aux_sym_8091 _ _).aux_sym_725 i j k).aux_sym_60 ((of_complex_lem_301 p (aux_sym_8091 _ _).aux_sym_4350).aux_sym_828 _)).mul (aux_sym_7635 l)
  let h : complexDef_360 g → aux_sym_3628 g := fun v => (2 * Real.pi * I : ℂ) • aux_sym_260 M v
  have h_step_10505 : ∀ p, ∀ v ∈ aux_sym_6687 g, AuxNs6498 v (aux_sym_7814 M p v) (aux_sym_5487 M) ((ρ p v + aux_sym_8258 p * h v) * aux_sym_5487 M v) := fun p v aux_sym_6589 => by
    have hB := mul_nonsing_inv _ (aux_sym_6050 v aux_sym_6589).isUnit
    choose d hd e using fun l => aux_sym_1538 aux_sym_7527 aux_sym_4847 hM p (aux_sym_8091 (aux_sym_2758 (some l)) 0).f aux_sym_6589
    have k : AuxNs6498 v (aux_sym_7814 M p v) (aux_sym_5487 M) (of fun l j => (d l j - aux_sym_5487 M v l j * d2 p (aux_sym_4578 M (aux_sym_2758 (some l)) 0) v) *
        (aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 (some l)) 0 1 v)) := fun l j => by
      have a := n1 v aux_sym_6589 l
      have b := n0 v aux_sym_6589
      refine (((hd l j).aux_decl_448 (aux_sym_6653 aux_sym_7527 aux_sym_4847 hM p (aux_sym_8091 _ _).f aux_sym_6589) (div_ne_zero a b)).congr
        ((nb v aux_sym_6589).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [aux_sym_5487, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * aux_sym_5487 M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (aux_sym_6050 v aux_sym_6589).isUnit)
    ext l k
    have a := n1 v aux_sym_6589 l
    have b := n0 v aux_sym_6589
    have q : (fun i => aux_sym_4578 M (aux_sym_2758 (some l)) 0 (aux_sym_10534 M v i) v / aux_sym_8380 M v) =
        (aux_sym_4578 M (aux_sym_2758 (some l)) 0 1 v / aux_sym_8380 M v) • Pi.single l 1 := by
      funext i
      rw [h_step_46327 (aux_sym_8091 _ _).f v aux_sym_6589, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [aux_sym_5487, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - aux_sym_5487 M v l j * d2 p (aux_sym_4578 M (aux_sym_2758 (some l)) 0) v) * (aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 (some l)) 0 1 v)) *
        (aux_sym_5487 M v)⁻¹) l k = ((d l ᵥ* (aux_sym_5487 M v)⁻¹) k - (aux_sym_5487 M v * (aux_sym_5487 M v)⁻¹) l k * d2 p (aux_sym_4578 M (aux_sym_2758 (some l)) 0) v) *
          (aux_sym_8380 M v / aux_sym_4578 M (aux_sym_2758 (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ aux_sym_6687 g, AuxNs6498 v (aux_sym_7814 M p v) (fun u => (aux_sym_5487 M u)⁻¹) (-((aux_sym_5487 M v)⁻¹ * (ρ p v + aux_sym_8258 p * h v))) := fun p v aux_sym_6589 => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (aux_sym_6050 v aux_sym_6589).isUnit, Matrix.mul_one] using (h_step_10505 p v aux_sym_6589).aux_decl_130 (aux_sym_6050 v aux_sym_6589)
  have h_step_7180 : ∀ p a, ∃ D, aux_sym_360 (aux_sym_4184 M) 200 D ∧ ∀ v ∈ aux_sym_6687 g, AuxNs242 v (aux_sym_7814 M p v) (aux_sym_4184 M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (of_complex_lem_301 p (aux_sym_3215 c).aux_sym_4350).mono, fun v aux_sym_6589 => aux_sym_6653 aux_sym_7527 aux_sym_4847 hM p (aux_sym_3215 c).f aux_sym_6589⟩
    · refine ⟨_, ((of_complex_lem_301 p fun i j => (aux_sym_3215 c).aux_sym_725 i j k).mono.aux_sym_60 (aux_sym_360.aux_sym_39 Finset.univ fun l => ((aux_sym_3215 c).aux_sym_7167 l).mul (h_step_43581 p l k))).mono,
        fun v aux_sym_6589 => ?_⟩
      obtain ⟨d, hd, e⟩ := aux_sym_1538 aux_sym_7527 aux_sym_4847 hM p (aux_sym_3215 c).f aux_sym_6589
      refine ((AuxNs242.aux_sym_39 Finset.univ fun j => (hd j).mul (dA p v aux_sym_6589 j k)).congr
        ((nb v aux_sym_6589).mono fun u hu => (h_step_46327 (aux_sym_3215 c).f u hu k).symm)).eq ?_
      have q : (fun l => aux_sym_3296 M c (aux_sym_10534 M v l) v / aux_sym_8380 M v) = (fun j => aux_sym_3296 M c (fun x => x j) v / aux_sym_8380 M v) ᵥ* (aux_sym_5487 M v)⁻¹ :=
        funext (h_step_46327 (aux_sym_3215 c).f v aux_sym_6589)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => aux_sym_3296 M c (fun x => x j) v / aux_sym_8380 M v) ᵥ* _) k =
        _ - ((fun l => aux_sym_3296 M c (aux_sym_10534 M v l) v / aux_sym_8380 M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : aux_sym_3759 g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((of_complex_lem_301 p (aux_sym_8091 (aux_sym_2758 i + aux_sym_2758 j) fun i => c i).aux_sym_4350).mul ((aux_sym_360.aux_sym_353 a).mul (aux_sym_360.aux_sym_353 a))).aux_sym_191).mono, fun v aux_sym_6589 => ?_⟩
      have a1 := ne v aux_sym_6589 i j fun i => c i
      have b := n0 v aux_sym_6589
      refine (((AuxNs242.const 1).aux_decl_448 (aux_sym_6653 aux_sym_7527 aux_sym_4847 hM p (aux_sym_8091 _ _).f aux_sym_6589) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, aux_sym_4184]; field_simp; ring
  refine ⟨fun a v aux_sym_6589 => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((aux_sym_3215 c).f.aux_sym_5420 _ (complex_lem_246 aux_sym_7527) v (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)).fun_div ((aux_sym_8091 0 0).f.aux_sym_5420 _ (complex_lem_246 aux_sym_7527) v (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)) (n0 v aux_sym_6589)
    · obtain ⟨D, -, hD⟩ := h_step_7180 ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v aux_sym_6589).1
    · exact ((aux_sym_8091 0 0).f.aux_sym_5420 _ (complex_lem_246 aux_sym_7527) v (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)).fun_div ((aux_sym_8091 _ _).f.aux_sym_5420 _ (complex_lem_246 aux_sym_7527) v (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589))
        (ne v aux_sym_6589 i j _)
  · obtain ⟨D, h1, h2⟩ := h_step_7180 p a
    exact h1.congr fun v aux_sym_6589 => (h2 v aux_sym_6589).2
  · refine (((((of_complex_lem_301 p (aux_sym_8091 (aux_sym_2758 (some k.1.1) + aux_sym_2758 (some k.1.2)) 0).aux_sym_4350).mul (aux_sym_1850 (some k.1.1) (some k.1.2))).aux_sym_60
      ((of_complex_lem_301 p (aux_sym_8091 (aux_sym_2758 (some k.1.1)) 0).aux_sym_4350).mul (aux_sym_7635 k.1.1))).aux_sym_60
      ((of_complex_lem_301 p (aux_sym_8091 (aux_sym_2758 (some k.1.2)) 0).aux_sym_4350).mul (aux_sym_7635 k.1.2))).aux_sym_828 (2 * Real.pi * I)⁻¹).mono.congr fun v aux_sym_6589 => ?_
    have aux_sym_5420 := fun q => ((aux_sym_4847 g M hM).1 q v aux_sym_6589).1
    have s : AuxNs242 v (aux_sym_7814 M p v) (fun u => u k + aux_sym_18 M u k) (aux_sym_6141 M v p k) := (AuxNs242.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_6959 g => ℂ) k).analyticAt v, rfl⟩ ⟨aux_sym_5420 k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, aux_sym_6141, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => aux_sym_18 M u q) fun q => (aux_sym_5420 q).differentiableAt]
        rfl)
    have x := ((AuxNs242.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => aux_sym_6653 aux_sym_7527 aux_sym_4847 hM p (aux_sym_8091 k 0).f aux_sym_6589
    have a1 := n1 v aux_sym_6589 k.1.1
    have a2 := n1 v aux_sym_6589 k.1.2
    have a3 := ne v aux_sym_6589 (some k.1.1) (some k.1.2) 0
    have b := n0 v aux_sym_6589
    have y := ((H (aux_sym_2758 (some k.1.1) + aux_sym_2758 (some k.1.2))).aux_decl_448 ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + aux_sym_18 M u k))
      ((nb v aux_sym_6589).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((aux_sym_4847 g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + aux_sym_18 M v k)) = _ := ((aux_sym_4847 g M hM).2.2 v aux_sym_6589).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : complexDef_360 g → aux_sym_3628 g := fun v => of fun k l => 2 * Real.pi * I * aux_sym_9789 p fun i j => aux_sym_4578 M 0 0 (aux_sym_4648 M v i j k l) v / aux_sym_8380 M v
    refine ⟨fun v => fromBlocks (-ρ p v) (aux_sym_8258 p) (β v) (ρ p v)ᵀ, ?_, fun v aux_sym_6589 i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(h_step_43581 p i j).aux_sym_191.mono, aux_sym_360.const _, ((of_complex_lem_301 p fun a b => (aux_sym_8091 0 0).aux_sym_5151 a b i j).aux_sym_828 _).mono, (h_step_43581 p j i).mono]
    have h1 := nonsing_inv_mul _ (aux_sym_6050 v aux_sym_6589).isUnit
    have h2 := mul_nonsing_inv _ (aux_sym_6050 v aux_sym_6589).isUnit
    have h3 : (aux_sym_5487 M v)⁻¹ᵀ * (aux_sym_5487 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (aux_sym_5487 M v)ᵀ * (aux_sym_5487 M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : aux_sym_3628 g, (aux_sym_5487 M v)ᵀ * ((aux_sym_5487 M v)⁻¹ᵀ * X * (aux_sym_5487 M v)⁻¹) * aux_sym_5487 M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have aux_sym_2954 : (2 * Real.pi * I : ℂ) • aux_decl_370 M v = (aux_sym_5487 M v)ᵀ * h v * aux_sym_5487 M v := by
      simp only [h, aux_sym_260, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, aux_eq_lem_11870 M v i j]
    have aux_sym_3552 : AuxNs6498 v (aux_sym_7814 M p v) sym ((aux_sym_5487 M v)⁻¹ * aux_sym_8258 p * (aux_sym_5487 M v)⁻¹ᵀ) := fun i j => ⟨complex_analytic_lem_51 i j v, by
      rw [← aux_eq_lem_13595 (X := _ * _ * _) (by simp [transpose_mul, aux_lem_21318, Matrix.mul_assoc])]
      change _ = sym (aux_sym_7814 M p v) i j
      generalize aux_sym_7814 M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_6959 g => ℂ) _).fderiv Δ⟩
    have h_step_44952 : AuxNs6498 v (aux_sym_7814 M p v) (fun u => (2 * Real.pi * I : ℂ) • aux_decl_370 M u) ((aux_sym_5487 M v)ᵀ * (β v + h v * aux_sym_8258 p * h v) * aux_sym_5487 M v) := by
      have f := (aux_sym_8091 0 0).f
      have hH := aux_mem_lem_1557 aux_sym_7527 aux_sym_6589
      let D : aux_sym_3628 g := of fun k l => aux_sym_9789 p fun i j => aux_sym_4578 M 0 0 (fun u => aux_sym_2416 M v i j u * (u k * u l)) v / aux_sym_8380 M v
      have e : (2 * Real.pi * I : ℂ) • ((aux_sym_5487 M v)⁻¹ᵀ * D * (aux_sym_5487 M v)⁻¹) = β v + h v * aux_sym_8258 p * h v := by
        ext k l
        have c := fun z i j => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 z) (aux_lem_10104 (M := M) aux_sym_7527 v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, aux_sym_4578 M 0 0 (fun u => aux_sym_2416 M v i j u * (u a * u b)) v / aux_sym_8380 M v * (aux_sym_5487 M v)⁻¹ a k) *
            (aux_sym_5487 M v)⁻¹ b l = aux_sym_4578 M 0 0 (aux_sym_4648 M v i j k l) v / aux_sym_8380 M v + (aux_sym_260 M v i l * aux_sym_260 M v k j + aux_sym_260 M v j l * aux_sym_260 M v k i) := by
          intro i j
          have b := n0 v aux_sym_6589
          have r : ∀ b, ∑ a, aux_sym_4578 M 0 0 (fun u => aux_sym_2416 M v i j u * (u a * u b)) v * (aux_sym_5487 M v)⁻¹ a k =
              aux_sym_4578 M 0 0 (fun u => aux_sym_2416 M v i j u * aux_sym_10534 M v k u * u b) v := fun b => by
            have := aux_sym_719 (M := M) aux_sym_7527 f aux_sym_6589 (aux_lem_23421 aux_sym_7527 (aux_lem_10104 (M := M) aux_sym_7527 v i j) (aux_lem_2488 aux_sym_7527 b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← aux_sym_719 aux_sym_7527 f aux_sym_6589 (aux_lem_23421 aux_sym_7527 (aux_lem_10104 aux_sym_7527 v i j) (aux_lem_2794 aux_sym_7527 M v k)), div_add' _ _ _ b]
          have s := f.aux_sym_39 aux_sym_7527 hH Finset.univ ![1, aux_sym_260 M v i k, aux_sym_260 M v i l, aux_sym_260 M v j k, aux_sym_260 M v j l, aux_sym_260 M v k l,
            aux_sym_260 M v i l * aux_sym_260 M v k j + aux_sym_260 M v j l * aux_sym_260 M v k i]
            (F := ![aux_sym_4648 M v i j k l, aux_sym_2416 M v j l, aux_sym_2416 M v j k, aux_sym_2416 M v i l, aux_sym_2416 M v i k, aux_sym_2416 M v i j, 1]) fun r => by
              fin_cases r
              exacts [aux_lem_24273 aux_sym_7527 v _ _ _ _, aux_lem_10104 aux_sym_7527 v _ _, aux_lem_10104 aux_sym_7527 v _ _, aux_lem_10104 aux_sym_7527 v _ _, aux_lem_10104 aux_sym_7527 v _ _, aux_lem_10104 aux_sym_7527 v _ _,
                complex_lem_246 aux_sym_7527]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, aux_eq_zero_lem_2155 aux_sym_7527 aux_sym_6589 aux_sym_4847 hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [aux_sym_8380, ← s]; congr 2; funext u
          simp only [aux_sym_4648, aux_sym_2416, Pi.one_apply, aux_eq_lem_11870 M v j k, aux_eq_lem_11870 M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((aux_sym_5487 M v)⁻¹ _ k), sum_eq_of_complex_lem_16, e1]
        rw [eq_of_complex_lem_253, eq_of_complex_lem_957 p (fun j => aux_sym_260 M v k j) fun i => aux_sym_260 M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((AuxNs242.const _).mul (sum_of_complex_lem_31 aux_sym_7527 f aux_sym_6589 aux_sym_4847 hM p (aux_lem_23421 aux_sym_7527 (aux_lem_2488 aux_sym_7527 k) (aux_lem_2488 aux_sym_7527 l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have aux_sym_3391 : AuxNs6498 v (aux_sym_7814 M p v) (fun u => (aux_sym_5487 M u)ᵀ) ((aux_sym_5487 M v)ᵀ * ((ρ p v)ᵀ + h v * aux_sym_8258 p)) := fun i j =>
      (h_step_10505 p v aux_sym_6589 j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, aux_lem_21318])
    have := ((((AuxNs6498.const 1).aux_sym_97 aux_sym_3552 (AuxNs6498.const 0) (AuxNs6498.const 1)).mul ((AuxNs6498.const 1).aux_sym_97 (AuxNs6498.const 0) h_step_44952 (AuxNs6498.const 1))).mul
      ((dA p v aux_sym_6589).aux_sym_97 (AuxNs6498.const 0) (AuxNs6498.const 0) aux_sym_3391) i j).2
    rw [aux_sym_2954, complex_lem_134 h1 h2 h3, ← aux_sym_2954] at this
    exact this

end aux_sym_3620.P
