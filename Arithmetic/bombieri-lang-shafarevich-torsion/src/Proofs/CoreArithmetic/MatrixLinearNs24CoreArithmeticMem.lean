module

public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {p : ℕ} {A K V : Type} [CommRing A] [CommRing K] [CommRing V]

private theorem core_arithmetic_mem_lem_842 {T : Type} [SetLike T K] [SubringClass T K] (s : T) {a b : K}
    (ha : a ∈ s) (hb : b ∈ s) : sumDef_32 p a b ∈ s :=
  sum_mem fun _ _ => mul_mem (mul_mem (pow_mem ha _) (pow_mem hb _)) (natCast_mem _ _)

private theorem core_arithmetic_eq_lem_862 {π : A →+* K} {ε : K} {δ : A → K} (h : CoreArithmeticNs1076 p π ε δ) (a : A) :
    δ (-a) = ε * sumDef_32 p (π a) (π (-a)) - δ a := by
  have := h.map_add a (-a)
  rw [add_neg_cancel, h.core_arithmetic_eq_zero_lem_6] at this
  linear_combination -this

private theorem core_arithmetic_eq_of_bij_lem {first : V →+* K} {second : V → K} {ε : K}
    (hV : CoreArithmeticNs1076 p first ε second) (hbij : Function.Bijective fun v => (first v, second v))
    {π : A →+* K} {δ : A → K} (hδ : CoreArithmeticNs1076 p π ε δ) :
    ∃ ξ : A →+* V, ∀ a, first (ξ a) = π a ∧ second (ξ a) = δ a := by
  choose f hf using fun a => hbij.2 (π a, δ a)
  simp only [Prod.ext_iff] at hf
  have prime_spectrum_fin_place_log_height_ne_zero_lem {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  refine ⟨{
      toFun := f
      map_one' := prime_spectrum_fin_place_log_height_ne_zero_lem ?_ ?_
      map_mul' a b := prime_spectrum_fin_place_log_height_ne_zero_lem ?_ ?_
      map_zero' := prime_spectrum_fin_place_log_height_ne_zero_lem ?_ ?_
      map_add' a b := prime_spectrum_fin_place_log_height_ne_zero_lem ?_ ?_ }, hf⟩ <;>
  simp only [hf, map_one, map_mul, map_zero, map_add, hV.matrix_eq_lem, hV.map_mul, hV.core_arithmetic_eq_zero_lem_6,
    hV.map_add, hδ.matrix_eq_lem, hδ.map_mul, hδ.core_arithmetic_eq_zero_lem_6, hδ.map_add]

theorem prime_eq_lem_38 : IsMatrixLinearEqPred834 := by
  intro h_step_hyp_23912 h_step_hyp_26662 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 Γ φ t z δ ϖ hφ h_step_hyp_44314
  have hp : p.Prime := Fact.out
  obtain ⟨δ₀, hlift, heq⟩ := h_step_hyp_44314
  obtain ⟨V, _, first, second, hV, hbij⟩ := h_step_hyp_23912 p K 1
  have prime_spectrum_fin_place_log_height_ne_zero_lem {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  set K₀ := (algebraMap R K).range
  obtain ⟨τ₀, h_step_hyp_15398⟩ := hbij.2 (algebraMap R K t, algebraMap R K z)
  obtain ⟨τ₁, hτ₁⟩ := hbij.2
    (algebraMap R K ↑t⁻¹, algebraMap R K (-((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z)))
  simp only [Prod.ext_iff] at h_step_hyp_15398 hτ₁
  have h_step_hyp_5412 : τ₀ * τ₁ = 1 := by
    have ht : (t : R) ^ p * (↑t⁻¹ : R) ^ p = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    refine prime_spectrum_fin_place_log_height_ne_zero_lem ?_ ?_
    · rw [map_mul, h_step_hyp_15398.1, hτ₁.1, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [hV.map_mul, h_step_hyp_15398.1, h_step_hyp_15398.2, hτ₁.1, hτ₁.2, hV.matrix_eq_lem, ← map_pow, ← map_pow, ← map_mul,
        ← map_mul, ← map_add]
      rw [show (t : R) ^ p * -((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z) + (↑t⁻¹ : R) ^ p * z = 0 by
        linear_combination (-((↑t⁻¹ : R) ^ p * z)) * ht, map_zero]
  let τ : Vˣ := ⟨τ₀, τ₁, h_step_hyp_5412, by rwa [mul_comm]⟩
  have h_eq_hyp_6100 (d : ℤ) : first ((τ ^ d : Vˣ) : V) = algebraMap R K ((t ^ d : Rˣ) : R) := by
    have h₁ : Units.map (first : V →* K) τ = Units.map (algebraMap R K : R →* K) t :=
      Units.ext h_step_hyp_15398.1
    have := congrArg (fun u : Kˣ => ((u ^ d : Kˣ) : K)) h₁
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using this
  have hτ : (τ : V) = τ₀ := rfl
  have hτ' : ((τ⁻¹ : Vˣ) : V) = τ₁ := rfl
  have hK {x : R} : algebraMap R K x ∈ K₀ := ⟨x, rfl⟩
  have h_mem_hyp_2252 (d : ℤ) : second ((τ ^ d : Vˣ) : V) ∈ K₀ := by
    have hmul {v w : V} (core_arithmetic_eq_lem_15176 : first v ∈ K₀) (hv' : second v ∈ K₀) (hw : first w ∈ K₀)
        (hw' : second w ∈ K₀) : second (v * w) ∈ K₀ := by
      rw [hV.map_mul]
      exact add_mem (mul_mem (pow_mem core_arithmetic_eq_lem_15176 _) hw') (mul_mem (pow_mem hw _) hv')
    induction d using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, hV.matrix_eq_lem]; exact zero_mem _
    | succ i hi =>
      rw [zpow_add_one, Units.val_mul]
      exact hmul (by rw [h_eq_hyp_6100]; exact hK) hi (by rw [hτ, h_step_hyp_15398.1]; exact hK)
        (by rw [hτ, h_step_hyp_15398.2]; exact hK)
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul]
      exact hmul (by rw [h_eq_hyp_6100]; exact hK) hi (by rw [hτ', hτ₁.1]; exact hK)
        (by rw [hτ', hτ₁.2]; exact hK)
  obtain ⟨ξ, hξ⟩ := core_arithmetic_eq_of_bij_lem hV hbij (π := 𝒟.red) (δ := δ₀)
    (by simpa only [map_one] using hlift.val_fld_4858)
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ := Γ.twist V ξ τ
  have hhom (d : ℤ) (v : S) (core_arithmetic_eq_lem_15176 : v ∈ Γ.degree d) : first (val_fld_48 v) = φ.onFun (𝒟.red v) ∧
      second (val_fld_48 v) = algebraMap R K ((t ^ d : Rˣ) : R) ^ p * δ₀ v +
        𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := by
    rw [h_step_hyp_30254 d v core_arithmetic_eq_lem_15176, map_mul, hV.map_mul, h_eq_hyp_6100, (hξ v).1, (hξ v).2, hφ d v core_arithmetic_eq_lem_15176,
      Algebra.smul_def]
    exact ⟨rfl, rfl⟩
  have hρ : ∀ v, first (val_fld_48 v) = φ.onFun (𝒟.red v) := DFunLike.congr_fun
    (AddMonoidHom.eq_of_eqOn_dense (f := (first.comp val_fld_48).toAddMonoidHom)
      (g := (φ.onFun.comp 𝒟.red).toAddMonoidHom) Γ.deg_eq_fld_2 fun v core_arithmetic_eq_lem_15176 =>
        (hhom _ v (Set.mem_iUnion.1 core_arithmetic_eq_lem_15176).choose_spec).1)
  set η : S → K := fun v => second (val_fld_48 v)
  have h_deg_mem_hyp_2 (d : ℤ) (v : S) (core_arithmetic_eq_lem_15176 : v ∈ Γ.degree d) : η v = algebraMap R K ((t ^ d : Rˣ) : R) ^ p *
      δ₀ v + 𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := (hhom d v core_arithmetic_eq_lem_15176).2
  have hη : CoreArithmeticNs1076 p (φ.onFun.comp 𝒟.red) 1 η := by
    rw [show φ.onFun.comp 𝒟.red = first.comp val_fld_48 from RingHom.ext fun v => (hρ v).symm]
    exact hV.comp val_fld_48
  have hK₀ (b : B) : φ.onFun (𝒟.red (algebraMap B S b)) ∈ K₀ :=
    ⟨φ.mvpolyPolySuppDef_80 (𝒟.base b), by rw [𝒟.artin_galois_eq_lem_5758, φ.prop_fld_790]⟩
  have hbase (b : B) : η (algebraMap B S b) ∈ K₀ := by
    have hb : b ∈ AddSubgroup.closure (⋃ d, Γ.val_fld_1308 d) := Γ.prop_fld_1448 ▸ trivial
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      rw [h_deg_mem_hyp_2 d _ (Γ.algebraMap_mem d x hx), hlift.map_algebraMap, 𝒟.artin_galois_eq_lem_5758]
      exact add_mem (mul_mem (pow_mem hK _) hK) (mul_mem (pow_mem hK _) (h_mem_hyp_2252 d))
    | zero => rw [map_zero, hη.core_arithmetic_eq_zero_lem_6]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, hη.map_add]
      exact sub_mem (add_mem hx hy) (mul_mem (one_mem _) (core_arithmetic_mem_lem_842 _ (hK₀ x) (hK₀ y)))
    | neg x _ hx =>
      rw [map_neg, core_arithmetic_eq_lem_862 hη]
      exact sub_mem (mul_mem (one_mem _) (core_arithmetic_mem_lem_842 _ (hK₀ x) (map_neg (algebraMap B S) x ▸
        hK₀ (-x)))) hx
  choose δ' prop_fld_1140 using hbase
  refine ⟨δ', ⟨fun a b => 𝒟.injective ?_, fun a b => 𝒟.injective ?_⟩, fun b hb => 𝒟.injective ?_,
    η, by rw [map_one]; exact hη, fun b => (prop_fld_1140 b).symm, ?_, ?_⟩
  · simp only [prop_fld_1140, map_add, hη.map_add, map_sub, map_mul, map_one, RingHom.comp_apply,
      prime_eq_lem_102, 𝒟.artin_galois_eq_lem_5758, φ.prop_fld_790]
  · simp only [prop_fld_1140, map_mul, hη.map_mul, map_add, map_pow, RingHom.comp_apply,
      𝒟.artin_galois_eq_lem_5758, φ.prop_fld_790]
  · rw [prop_fld_1140, h_deg_mem_hyp_2 1 _ (Γ.algebraMap_mem 1 b hb), zpow_one, zpow_one, hτ, h_step_hyp_15398.2,
      hlift.map_algebraMap, 𝒟.artin_galois_eq_lem_5758]
    simp only [map_add, map_mul, map_pow]
    ring
  · intro c v core_arithmetic_eq_lem_15176
    have h_mem_hyp_3336 (x : S) (hx : x ∈ 𝒟.matrixLinearDef_612 c) : φ.onFun (𝒟.red x) ∈ 𝒟.artin_galois_eq_lem_7100 c :=
      φ.prop_fld_2246 c _ (𝒟.prop_fld_2044 c x hx)
    suffices ∀ x ∈ AddSubgroup.closure ((⋃ d, Γ.degree d) ∩ 𝒟.matrixLinearDef_612 c),
        x ∈ 𝒟.matrixLinearDef_612 c ∧ 𝒟.pole c ^ n * η x ∈ 𝒟.artin_galois_eq_lem_7100 c from
      (this v (Γ.prop_fld_1968 c v core_arithmetic_eq_lem_15176)).2
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx.1
      obtain ⟨r, hr⟩ := h_mem_hyp_2252 d
      refine ⟨hx.2, ?_⟩
      rw [h_deg_mem_hyp_2 d x hd, ← hr]
      rw [mul_add, mul_left_comm]
      exact add_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
        (hlift.prop_fld_748 c x hx.2)) (mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) _)
          (mul_mem (pow_mem (𝒟.prop_fld_2044 c x hx.2) _) (Subalgebra.algebraMap_mem _ _)))
    | zero => exact ⟨zero_mem _, by rw [hη.core_arithmetic_eq_zero_lem_6, mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, ?_⟩
      rw [hη.map_add, mul_sub, mul_add]
      exact sub_mem (add_mem hx.2 hy.2) (mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) _)
        (mul_mem (one_mem _) (core_arithmetic_mem_lem_842 _ (h_mem_hyp_3336 x hx.1) (h_mem_hyp_3336 y hy.1))))
    | neg x _ hx =>
      refine ⟨neg_mem hx.1, ?_⟩
      rw [core_arithmetic_eq_lem_862 hη, mul_sub]
      exact sub_mem (mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) _)
        (mul_mem (one_mem _) (core_arithmetic_mem_lem_842 _ (h_mem_hyp_3336 x hx.1) (h_mem_hyp_3336 _ (neg_mem hx.1))))) hx.2
  · intro v b
    set D := 𝒟.field b
    let F : S →+ K := AddMonoidHom.mk' (fun v => φ.onFun (𝒟.red v) ^ (p - 1) *
        D (φ.onFun (𝒟.red v)) + D (η v) - ∑ a, 𝒟.field a (φ.onFun (𝒟.red v)) ^ p *
          (ϖ a : Fin g → K) b) fun v w => by
      simp only [map_add, hη.map_add, map_sub, one_mul, RingHom.comp_apply,
        h_step_hyp_26662 p hp R K, add_pow_char, add_mul, Finset.sum_add_distrib]
      ring
    have hF : F = 0 := AddMonoidHom.eq_of_eqOn_dense Γ.deg_eq_fld_2 fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 core_arithmetic_eq_lem_15176
      obtain ⟨r, hr⟩ := h_mem_hyp_2252 d
      have e := heq v b
      rw [map_one, one_mul] at e
      have h_step_hyp_3686 (f : Derivation R K K) (c : R) (x : K) :
          f (algebraMap R K c * x) = algebraMap R K c * f x := by
        rw [f.leibniz, f.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      have h_step_hyp_15138 : D (𝒟.red v ^ p * algebraMap R K r) = 0 := by
        rw [D.leibniz, D.map_algebraMap, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero,
          zero_mul, smul_zero, smul_zero, zero_add]
      have hu : algebraMap R K ((t ^ d : Rˣ) : R) ^ (p - 1) * algebraMap R K ((t ^ d : Rˣ) : R) =
          algebraMap R K ((t ^ d : Rˣ) : R) ^ p := pow_sub_one_mul hp.ne_zero _
      simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, h_deg_mem_hyp_2 d v hd, ← hr,
        hφ d v hd, Algebra.smul_def]
      rw [map_add, h_step_hyp_15138, add_zero, ← map_pow, h_step_hyp_3686, h_step_hyp_3686, map_pow]
      simp only [h_step_hyp_3686, mul_pow, mul_assoc, ← Finset.mul_sum]
      linear_combination algebraMap R K ((t ^ d : Rˣ) : R) ^ p * e +
        𝒟.red v ^ (p - 1) * D (𝒟.red v) * hu
    have := DFunLike.congr_fun hF v
    simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, sub_eq_zero] at this
    rw [map_one, one_mul]
    exact this

end Arithmetic2.AbelianHeights.MatrixLinearNs24
