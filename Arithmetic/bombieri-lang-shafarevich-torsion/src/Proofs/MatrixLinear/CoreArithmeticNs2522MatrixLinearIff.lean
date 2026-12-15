import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1810
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticFinite
import Proofs.MatrixLinear.CoreArithmeticNs2522LinIndepEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart31

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def IsMatrixLinearIffPred32 (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (coreArithmeticDef_724 g).comap T.toAddMonoidHom

theorem matrix_linear_iff_lem_1070 {a : V (Fin c)} : a ∈ IsMatrixLinearIffPred32 T ↔ ∃ l, T a = polynomial_rings_ne_zero_of_matrix_abs_lem l :=
  exists_congr fun _ => eq_comm

namespace MatrixLinearNs2426

theorem matrix_linear_exists_lem_830 (h : MatrixLinearNs2426 Ω Ω' T) : IsMatrixLinearIffPred32 T ≤ coreArithmeticDef_724 c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem matrix_linear_exists_lem_628 (h : MatrixLinearNs2426 Ω Ω' T) (he : ComplexAnalyticNs156 Ω e) (δ₀ : δ ≠ 0)
    (nat_deg_ne_zero_of_coeff_lem : ∀ l, ∃ l', δ • e (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • polynomial_rings_ne_zero_of_matrix_abs_lem l ∈ IsMatrixLinearIffPred32 T) ∧ ∀ b ∈ coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T), ∃ l, T b = e (polynomial_rings_ne_zero_of_matrix_abs_lem l) := by
  let D := ((coreArithmeticDef_724 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (nat_deg_ne_zero_of_coeff_lem l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : TorusFourierNs6 D x) : δ • x ∈ IsMatrixLinearIffPred32 T := by
    refine matrix_linear_iff_lem_1070.2 (torus_fourier_exists_lem_2 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • polynomial_rings_ne_zero_of_matrix_abs_lem l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_7888] at hn
    rw [matrix_linear_eq_zero_lem_214, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5380, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ matrix_linear_eq_lem_4696 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := torus_fourier_mem_lem le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_7888] at hn ⊢
    rw [matrix_linear_eq_zero_lem_214, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem sum_exists_lem_64 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : MatrixLinearNs2426 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • polynomial_rings_ne_zero_of_matrix_abs_lem l ∈ IsMatrixLinearIffPred32 T) (L : (MatrixLinearNs1568 (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (wittSubspaceDef_174 c N * (coreArithmeticDef_724 c).relIndex (coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T))) ∧
      ∀ a, eval (L (core_arithmetic_nonempty_lem N Ω (T a))) Q = 0 := by
  have J₀ := (matrix_linear_ne_zero_lem_354 δ₀ h.matrix_linear_exists_lem_830 exponent).1
  obtain ⟨R, hR, hi⟩ := MatrixLinearNs122.mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (coreArithmeticDef_724 c).relIndex (coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [wittSubspaceDef_174, mul_assoc]
  refine MatrixLinearNs122.mvpoly_poly_ne_zero_lem_94 (fun a => L (core_arithmetic_nonempty_lem N Ω (T a))) hR hi fun hi => ?_
  have form (u) := AbelianHeightsNs520.eval (N := N) (Ω := Ω) (x := fun a => L (core_arithmetic_nonempty_lem N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (core_arithmetic_nonempty_lem N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => core_arithmetic_nonempty_lem N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => AbelianHeightsNs520.add) AbelianHeightsNs520.mvpoly_poly_eq_lem_20 fun b _ =>
      (AbelianHeightsNs520.const _).mul (witt_subspace_eq_lem_2652 h_step_hyp_61992 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := card_le_of_lin_indep_lem h.absDef_314 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.matrix_linear_exists_lem_830 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h.absDef_314 (α := Unit) (fun _ => h_step_hyp_61992) (fun _ => (form u).artin_galois_prop_lem_1672)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := matrix_linear_iff_lem_1070.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [mvpoly_poly_eq_lem_4, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem matrix_linear_le_lem_2296 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : MatrixLinearNs2426 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • polynomial_rings_ne_zero_of_matrix_abs_lem l ∈ IsMatrixLinearIffPred32 T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, AbelianHeightsNs520 N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : IsMatrixLinearIffPred32 T ≤ H)
    (finite : (IsMatrixLinearIffPred32 T).relIndex H ≠ 0) : (IsMatrixLinearIffPred32 T).relIndex H ≤
      wittSubspaceDef_174 c N * (coreArithmeticDef_724 c).relIndex (coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.matrix_linear_ne_zero_lem_524 h_step_hyp_61992 hN N₀ δ₀ fun l => matrix_linear_iff_lem_1070.1 (exponent l)
  obtain ⟨P, hP⟩ := h.absDef_314.polynomial_rings_prop_lem_1754
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (convex_measure_exists_lem_240 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = IsMatrixLinearIffPred32 T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, matrix_linear_iff_lem_1070,
      smul_right_inj N₁]
  have combinatorics_graph_eq_lem_462 (z) : ∃ a, z = convex_measure_exists_lem_240 Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (IsMatrixLinearIffPred32 T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.card_le_of_matrix_lem_2 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ core_arithmetic_nonempty_lem N Ω a) ∈ S}) fun z => ?_)
  · refine (h.sum_exists_lem_64 h_step_hyp_61992 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, mvpoly_poly_eq_lem_864 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    obtain ⟨κ, inf_place_fld_8, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right inf_place_fld_8]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := h_step_hyp_61992.submodule_abs_le_of_matrix_lem hN N₀ (F := F) (by simpa using (hS F hF).artin_galois_prop_lem_1672) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ core_arithmetic_nonempty_lem N Ω a := hs.trans (funext fun a => by simp [dotProduct, witt_subspace_ne_zero_lem_248 h_step_hyp_61992])
    exact k s hF

end MatrixLinearNs2426

theorem matrix_linear_ne_zero_lem_124 : IsMatrixIffPred18 := by
  intro g N Ω H S h_step_hyp_61992 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).artin_galois_prop_lem_1672.cont_eq_lem_16 continuous_const
  have period (l) : (N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l ∈ H := (hH _).2 fun F hF => by
    simpa [mvpoly_poly_eq_lem_4, torus_fourier_ne_zero_lem_4, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v core_arithmetic_eq_lem_15176 t => (smul_smul t s v).symm ▸ core_arithmetic_eq_lem_15176 _ }
  obtain ⟨e, he, hW⟩ := complex_analytic_iff_of_submodule_lem h_step_hyp_61992 W fun v core_arithmetic_eq_lem_15176 w hw t => (hH _).2 fun F hF =>
    ComplexAnalyticNs154.complex_analytic_eq_zero_lem_4 (hS F hF).artin_galois_prop_lem_1672 hw (fun s => (hH _).1 (core_arithmetic_eq_lem_15176 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (polynomial_rings_ne_zero_of_matrix_abs_lem l - e (polynomial_rings_ne_zero_of_matrix_abs_lem l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.mvpoly_poly_ne_zero_lem_194 fun K hK => by
    refine ((core_arithmetic_finite_of_compact_closed_lem (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v core_arithmetic_eq_lem_15176 => ((hW v).2 fun t => (core_arithmetic_eq_lem_15176 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (core_arithmetic_eq_lem_15176 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have nat_deg_ne_zero_of_coeff_lem (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.complex_analytic_eq_lem_8.matrix_exists_lem_4 h_step_hyp_61992 δ₀ nat_deg_ne_zero_of_coeff_lem
  obtain ⟨exponent, dual⟩ := hT.matrix_linear_exists_lem_628 he.complex_analytic_eq_lem_8 δ₀ nat_deg_ne_zero_of_coeff_lem range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : IsMatrixLinearIffPred32 T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := core_arithmetic_ne_zero_of_closed_lem δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using core_arithmetic_eq_lem_15176 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, matrix_linear_eq_zero_lem_214, complex_analytic_eq_zero_lem_28, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.matrix_linear_le_lem_2296 h_step_hyp_61992 hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := matrix_linear_ne_zero_lem_354 δ₀ hT.matrix_linear_exists_lem_830 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (IsMatrixLinearIffPred32 T).relIndex H' ≤ wittSubspaceDef_174 g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold wittSubspaceDef_174
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := matrix_linear_iff_lem_1070.1 (nsmul_mem ((IsMatrixLinearIffPred32 T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end CoreArithmeticNs2522
