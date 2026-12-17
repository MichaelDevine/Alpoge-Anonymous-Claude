import Proofs.NumberField.NumberFieldMatrixDetDefs2
import Proofs.Computability.Computable42
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq6

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K CategoryTheory AlgebraicGeometry Matrix

variable {K : AuxStruct297} {A A' : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ} {ι : Type}

private theorem AuxNs6103.of_complex_continuous_lem_10 (c : AuxNs6103 A.X ι) {σ U} {t : Fin g → _} {u : _ →+ aux_sym_3628 A σ}
    (x : RingHomComplexDerivStruct (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.AuxNs2941 (u z).aux_decl_92 (y z)) (z : Fin g → ℂ) : c.AuxNs2941 (u z).aux_decl_92 (y z) := by
  let c' : aux_sym_1701.AuxStruct9 A.X ι :=
    { U := c.domain, t := c.ratio, aux_sym_3151 := c.affine, cover := c.cover, one := c.aux_sym_6992, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.aux_sym_4273 (u z).aux_decl_92
  have key (i) : y z i = y z j * ev (u z).aux_decl_92 (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.aux_sym_5811 (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).aux_decl_92 (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_7565 c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem AuxNs4899.complex_lem_2 (F : AuxNs4899 A e g) :
    DenseRange fun q : AuxNs257 g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.fld_501.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private AuxNs4899.aux_lem_16274 AuxNs5872.aux_eq_lem_43 AuxNs4899.aux_lem_913
  from Proofs.Scheme.SchemeNumberFieldMatrixEq2 in
private theorem AuxNs4899.aux_lem_11617 (F : AuxNs4899 A e g) (F' : AuxNs4899 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : AuxNs181 K) (P : AuxStruct92 A) (P' : AuxStruct92 A') z w, IsOfFinAddOrder P → aux_sym_3628.map A e rfl P = F.exp z →
      aux_sym_3628.map A' e rfl P' = F'.exp (T z) → aux_sym_3628.map A e rfl (s • P) = F.exp w → aux_sym_3628.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : AuxNs257 g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).aux_decl_92 ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).aux_decl_92 := by
  obtain ⟨a, ha⟩ := AuxNs4899.aux_lem_16274 F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := AuxNs4899.aux_lem_16274 F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (AuxNs5872.aux_eq_lem_43 F.fld_501 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_complex_iff_lem F.fld_501 F'.fld_501).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_of_number_field_lem_3 F' linear
  have value : ∀ q, aux_sym_3628.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (aux_sym_3628.map A' e rfl : AuxStruct92 A' →+ _) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (aux_lem_28313 K A A' e g F F' a linear).2 unit fun s =>
    (AuxNs4899.aux_iff_lem_2012 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.fld_491 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (AuxNs4899.aux_lem_913 F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (schemeRingHomDef_27 e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private AuxNs6103.aux_sym_254 AuxNs6103.iff_of_scheme_lem_21 from Proofs.Scheme.SchemeNumberFieldMatrixEq2 in
private theorem AuxNs4899.AuxNs151.aux_lem_15981 [Fintype ι] {F : AuxNs4899 A e g} {X : aux_sym_280 g k _ _}
    (cover : F.AuxNs151 X) {ψ : ι → V (Fin g) → ℂ} (s : X.AuxNs3886 ψ)
    (aux_sym_4310 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : AuxNs6103 A.X ι, ∀ a, c.AuxNs2941 (X.map a).aux_decl_92 fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have tor := h.tor (e := e) aux_sym_4310
  obtain ⟨B, c, u, hu⟩ := tor.aux_lem_16956 K fun σ hσ =>
    h.aux_exists_lem_590 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((aux_lem_23764 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (aux_sym_5201 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.aux_lem_11617 F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := aux_sym_2950.T.aux_lem_5192 e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.aux_sym_7594 (g := γ) hσ (hQ'.trans ha') _).2 (h.aux_sym_114 s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.aux_eq_lem_11567 hσ Q
  let c' : AuxNs6103 B.X ι := ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (AuxNs6103.aux_sym_254 c' φ).of_complex_continuous_lem_10 F.exp_fld_19 (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.complex_lem_2 (by
      rintro _ ⟨q, rfl⟩
      rw [AuxNs6103.iff_of_scheme_lem_21, hφ, val]
      exact hu.co _)
  refine ⟨AuxNs6103.aux_sym_254 c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (aux_sym_5201 X.Ω a))
  rw [L.symm_apply_apply, hd, AuxNs6103.iff_of_scheme_lem_21] at this
  rw [hN, AuxNs6103.iff_of_scheme_lem_21]
  exact (aux_sym_1701.AuxStruct9.aux_sym_6738.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem aux_lem_27732 : numberFieldRingHomAlgHomDef_11 := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.aux_lem_19667 hχ hE k₀ inv
  obtain ⟨Y, h_step_54887, hact, hY⟩ := X.aux_lem_22708 n₀
  have cover : F.AuxNs151 Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, h_step_54887, complex_eq_lem_304, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, aux_sym_6518, split, low⟩ := cover.aux_lem_15580 M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := aux_sym_280.complex_le_lem_25 M₀ dvd_rfl split aux_sym_6518 (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.aux_lem_15981 s fun i => (hψ i).aux_sym_4310
  obtain ⟨ker, exp⟩ := X.eq_zero_of_complex_lem_92 (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ aux_sym_5201 X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.aux_sym_7565, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.exp_fld_19,
    X.aux_sym_5808, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, h_step_54887, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, aux_sym_79, aux_sym_79, smul_add, aux_eq_lem_12879, aux_eq_lem_5470]
    congr 2
    push_cast
    ring
  · obtain ⟨v, aux_sym_6589⟩ := s.complex_eq_lem_380 (t := aux_sym_283 b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, aux_sym_6445.aux_sym_10726, smul_smul, aux_eq_lem_12879, aux_eq_lem_5470, aux_eq_lem_11575]
      generalize (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [aux_eq_lem_13289 X.aux_sym_5808, ← h_step_54887, aux_sym_6589, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end AuxNs4304
