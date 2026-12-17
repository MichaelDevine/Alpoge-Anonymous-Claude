module

public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {p : ℕ} {A K V : Type} [CommRing A] [CommRing K] [CommRing V]

private theorem aux_mem_lem_1764 {T : Type} [SetLike T K] [SubringClass T K] (s : T) {a b : K}
    (ha : a ∈ s) (hb : b ∈ s) : aux_decl_454 p a b ∈ s :=
  sum_mem fun _ _ => mul_mem (mul_mem (pow_mem ha _) (pow_mem hb _)) (natCast_mem _ _)

private theorem eq_of_ring_hom_lem_16 {π : A →+* K} {ε : K} {δ : A → K} (h : AuxNs1965 p π ε δ) (a : A) :
    δ (-a) = ε * aux_decl_454 p (π a) (π (-a)) - δ a := by
  have := h.map_add a (-a)
  rw [add_neg_cancel, h.aux_eq_zero_lem_15] at this
  linear_combination -this

private theorem ring_hom_eq_lem_13 {first : V →+* K} {second : V → K} {ε : K}
    (hV : AuxNs1965 p first ε second) (hbij : Function.Bijective fun v => (first v, second v))
    {π : A →+* K} {δ : A → K} (hδ : AuxNs1965 p π ε δ) :
    ∃ ξ : A →+* V, ∀ a, first (ξ a) = π a ∧ second (ξ a) = δ a := by
  choose f hf using fun a => hbij.2 (π a, δ a)
  simp only [Prod.ext_iff] at hf
  have aux_sym_5763 {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  refine ⟨{
      toFun := f
      map_one' := aux_sym_5763 ?_ ?_
      map_mul' a b := aux_sym_5763 ?_ ?_
      map_zero' := aux_sym_5763 ?_ ?_
      map_add' a b := aux_sym_5763 ?_ ?_ }, hf⟩ <;>
  simp only [hf, map_one, map_mul, map_zero, map_add, hV.aux_lem_78, hV.map_mul, hV.aux_eq_zero_lem_15,
    hV.map_add, hδ.aux_lem_78, hδ.map_mul, hδ.aux_eq_zero_lem_15, hδ.map_add]

theorem aux_lem_5205 : auxDef_6067 := by
  intro h_step_21189 h_step_23589 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 Γ φ t z δ ϖ hφ h_step_39156
  have hp : p.Prime := Fact.out
  obtain ⟨δ₀, hlift, heq⟩ := h_step_39156
  obtain ⟨V, _, first, second, hV, hbij⟩ := h_step_21189 p K 1
  have aux_sym_5763 {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  set K₀ := (algebraMap R K).range
  obtain ⟨τ₀, h_step_13602⟩ := hbij.2 (algebraMap R K t, algebraMap R K z)
  obtain ⟨τ₁, hτ₁⟩ := hbij.2
    (algebraMap R K ↑t⁻¹, algebraMap R K (-((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z)))
  simp only [Prod.ext_iff] at h_step_13602 hτ₁
  have h_step_4749 : τ₀ * τ₁ = 1 := by
    have ht : (t : R) ^ p * (↑t⁻¹ : R) ^ p = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    refine aux_sym_5763 ?_ ?_
    · rw [map_mul, h_step_13602.1, hτ₁.1, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [hV.map_mul, h_step_13602.1, h_step_13602.2, hτ₁.1, hτ₁.2, hV.aux_lem_78, ← map_pow, ← map_pow, ← map_mul,
        ← map_mul, ← map_add]
      rw [show (t : R) ^ p * -((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z) + (↑t⁻¹ : R) ^ p * z = 0 by
        linear_combination (-((↑t⁻¹ : R) ^ p * z)) * ht, map_zero]
  let τ : Vˣ := ⟨τ₀, τ₁, h_step_4749, by rwa [mul_comm]⟩
  have h_step_35130 (d : ℤ) : first ((τ ^ d : Vˣ) : V) = algebraMap R K ((t ^ d : Rˣ) : R) := by
    have h₁ : Units.map (first : V →* K) τ = Units.map (algebraMap R K : R →* K) t :=
      Units.ext h_step_13602.1
    have := congrArg (fun u : Kˣ => ((u ^ d : Kˣ) : K)) h₁
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using this
  have hτ : (τ : V) = τ₀ := rfl
  have hτ' : ((τ⁻¹ : Vˣ) : V) = τ₁ := rfl
  have hK {x : R} : algebraMap R K x ∈ K₀ := ⟨x, rfl⟩
  have h_step_29447 (d : ℤ) : second ((τ ^ d : Vˣ) : V) ∈ K₀ := by
    have hmul {v w : V} (aux_sym_6589 : first v ∈ K₀) (hv' : second v ∈ K₀) (hw : first w ∈ K₀)
        (hw' : second w ∈ K₀) : second (v * w) ∈ K₀ := by
      rw [hV.map_mul]
      exact add_mem (mul_mem (pow_mem aux_sym_6589 _) hw') (mul_mem (pow_mem hw _) hv')
    induction d using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, hV.aux_lem_78]; exact zero_mem _
    | succ i hi =>
      rw [zpow_add_one, Units.val_mul]
      exact hmul (by rw [h_step_35130]; exact hK) hi (by rw [hτ, h_step_13602.1]; exact hK)
        (by rw [hτ, h_step_13602.2]; exact hK)
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul]
      exact hmul (by rw [h_step_35130]; exact hK) hi (by rw [hτ', hτ₁.1]; exact hK)
        (by rw [hτ', hτ₁.2]; exact hK)
  obtain ⟨ξ, hξ⟩ := ring_hom_eq_lem_13 hV hbij (π := 𝒟.red) (δ := δ₀)
    (by simpa only [map_one] using hlift.alg_hom_fld_31)
  obtain ⟨aux_sym_444, h_step_26704⟩ := Γ.twist V ξ τ
  have hhom (d : ℤ) (v : S) (aux_sym_6589 : v ∈ Γ.degree d) : first (aux_sym_444 v) = φ.onFun (𝒟.red v) ∧
      second (aux_sym_444 v) = algebraMap R K ((t ^ d : Rˣ) : R) ^ p * δ₀ v +
        𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := by
    rw [h_step_26704 d v aux_sym_6589, map_mul, hV.map_mul, h_step_35130, (hξ v).1, (hξ v).2, hφ d v aux_sym_6589,
      Algebra.smul_def]
    exact ⟨rfl, rfl⟩
  have hρ : ∀ v, first (aux_sym_444 v) = φ.onFun (𝒟.red v) := DFunLike.congr_fun
    (AddMonoidHom.eq_of_eqOn_dense (f := (first.comp aux_sym_444).toAddMonoidHom)
      (g := (φ.onFun.comp 𝒟.red).toAddMonoidHom) Γ.i_union_fld fun v aux_sym_6589 =>
        (hhom _ v (Set.mem_iUnion.1 aux_sym_6589).choose_spec).1)
  set η : S → K := fun v => second (aux_sym_444 v)
  have h_step_13322 (d : ℤ) (v : S) (aux_sym_6589 : v ∈ Γ.degree d) : η v = algebraMap R K ((t ^ d : Rˣ) : R) ^ p *
      δ₀ v + 𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := (hhom d v aux_sym_6589).2
  have hη : AuxNs1965 p (φ.onFun.comp 𝒟.red) 1 η := by
    rw [show φ.onFun.comp 𝒟.red = first.comp aux_sym_444 from RingHom.ext fun v => (hρ v).symm]
    exact hV.comp aux_sym_444
  have hK₀ (b : B) : φ.onFun (𝒟.red (algebraMap B S b)) ∈ K₀ :=
    ⟨φ.aux_sym_9295 (𝒟.base b), by rw [𝒟.aux_sym_6228, φ.alg_hom_fld_15]⟩
  have hbase (b : B) : η (algebraMap B S b) ∈ K₀ := by
    have hb : b ∈ AddSubgroup.closure (⋃ d, Γ.fld_600 d) := Γ.i_union_fld_3 ▸ trivial
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      rw [h_step_13322 d _ (Γ.algebraMap_mem d x hx), hlift.map_algebraMap, 𝒟.aux_sym_6228]
      exact add_mem (mul_mem (pow_mem hK _) hK) (mul_mem (pow_mem hK _) (h_step_29447 d))
    | zero => rw [map_zero, hη.aux_eq_zero_lem_15]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, hη.map_add]
      exact sub_mem (add_mem hx hy) (mul_mem (one_mem _) (aux_mem_lem_1764 _ (hK₀ x) (hK₀ y)))
    | neg x _ hx =>
      rw [map_neg, eq_of_ring_hom_lem_16 hη]
      exact sub_mem (mul_mem (one_mem _) (aux_mem_lem_1764 _ (hK₀ x) (map_neg (algebraMap B S) x ▸
        hK₀ (-x)))) hx
  choose δ' aux_sym_5513 using hbase
  refine ⟨δ', ⟨fun a b => 𝒟.injective ?_, fun a b => 𝒟.injective ?_⟩, fun b hb => 𝒟.injective ?_,
    η, by rw [map_one]; exact hη, fun b => (aux_sym_5513 b).symm, ?_, ?_⟩
  · simp only [aux_sym_5513, map_add, hη.map_add, map_sub, map_mul, map_one, RingHom.comp_apply,
      aux_eq_lem_5860, 𝒟.aux_sym_6228, φ.alg_hom_fld_15]
  · simp only [aux_sym_5513, map_mul, hη.map_mul, map_add, map_pow, RingHom.comp_apply,
      𝒟.aux_sym_6228, φ.alg_hom_fld_15]
  · rw [aux_sym_5513, h_step_13322 1 _ (Γ.algebraMap_mem 1 b hb), zpow_one, zpow_one, hτ, h_step_13602.2,
      hlift.map_algebraMap, 𝒟.aux_sym_6228]
    simp only [map_add, map_mul, map_pow]
    ring
  · intro c v aux_sym_6589
    have h_step_43467 (x : S) (hx : x ∈ 𝒟.aux_sym_4269 c) : φ.onFun (𝒟.red x) ∈ 𝒟.aux_sym_7565 c :=
      φ.fld_2804 c _ (𝒟.aux_sym_9511 c x hx)
    suffices ∀ x ∈ AddSubgroup.closure ((⋃ d, Γ.degree d) ∩ 𝒟.aux_sym_4269 c),
        x ∈ 𝒟.aux_sym_4269 c ∧ 𝒟.pole c ^ n * η x ∈ 𝒟.aux_sym_7565 c from
      (this v (Γ.fld_2468 c v aux_sym_6589)).2
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx.1
      obtain ⟨r, hr⟩ := h_step_29447 d
      refine ⟨hx.2, ?_⟩
      rw [h_step_13322 d x hd, ← hr]
      rw [mul_add, mul_left_comm]
      exact add_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
        (hlift.fld_1015 c x hx.2)) (mul_mem (pow_mem (𝒟.aux_sym_622 c) _)
          (mul_mem (pow_mem (𝒟.aux_sym_9511 c x hx.2) _) (Subalgebra.algebraMap_mem _ _)))
    | zero => exact ⟨zero_mem _, by rw [hη.aux_eq_zero_lem_15, mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, ?_⟩
      rw [hη.map_add, mul_sub, mul_add]
      exact sub_mem (add_mem hx.2 hy.2) (mul_mem (pow_mem (𝒟.aux_sym_622 c) _)
        (mul_mem (one_mem _) (aux_mem_lem_1764 _ (h_step_43467 x hx.1) (h_step_43467 y hy.1))))
    | neg x _ hx =>
      refine ⟨neg_mem hx.1, ?_⟩
      rw [eq_of_ring_hom_lem_16 hη, mul_sub]
      exact sub_mem (mul_mem (pow_mem (𝒟.aux_sym_622 c) _)
        (mul_mem (one_mem _) (aux_mem_lem_1764 _ (h_step_43467 x hx.1) (h_step_43467 _ (neg_mem hx.1))))) hx.2
  · intro v b
    set D := 𝒟.field b
    let F : S →+ K := AddMonoidHom.mk' (fun v => φ.onFun (𝒟.red v) ^ (p - 1) *
        D (φ.onFun (𝒟.red v)) + D (η v) - ∑ a, 𝒟.field a (φ.onFun (𝒟.red v)) ^ p *
          (ϖ a : Fin g → K) b) fun v w => by
      simp only [map_add, hη.map_add, map_sub, one_mul, RingHom.comp_apply,
        h_step_23589 p hp R K, add_pow_char, add_mul, Finset.sum_add_distrib]
      ring
    have hF : F = 0 := AddMonoidHom.eq_of_eqOn_dense Γ.i_union_fld fun v aux_sym_6589 => by
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 aux_sym_6589
      obtain ⟨r, hr⟩ := h_step_29447 d
      have e := heq v b
      rw [map_one, one_mul] at e
      have h_step_3241 (f : Derivation R K K) (c : R) (x : K) :
          f (algebraMap R K c * x) = algebraMap R K c * f x := by
        rw [f.leibniz, f.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      have h_step_13365 : D (𝒟.red v ^ p * algebraMap R K r) = 0 := by
        rw [D.leibniz, D.map_algebraMap, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero,
          zero_mul, smul_zero, smul_zero, zero_add]
      have hu : algebraMap R K ((t ^ d : Rˣ) : R) ^ (p - 1) * algebraMap R K ((t ^ d : Rˣ) : R) =
          algebraMap R K ((t ^ d : Rˣ) : R) ^ p := pow_sub_one_mul hp.ne_zero _
      simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, h_step_13322 d v hd, ← hr,
        hφ d v hd, Algebra.smul_def]
      rw [map_add, h_step_13365, add_zero, ← map_pow, h_step_3241, h_step_3241, map_pow]
      simp only [h_step_3241, mul_pow, mul_assoc, ← Finset.mul_sum]
      linear_combination algebraMap R K ((t ^ d : Rˣ) : R) ^ p * e +
        𝒟.red v ^ (p - 1) * D (𝒟.red v) * hu
    have := DFunLike.congr_fun hF v
    simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, sub_eq_zero] at this
    rw [map_one, one_mul]
    exact this

end aux_sym_5167.aux_sym_6953.AuxNs60
