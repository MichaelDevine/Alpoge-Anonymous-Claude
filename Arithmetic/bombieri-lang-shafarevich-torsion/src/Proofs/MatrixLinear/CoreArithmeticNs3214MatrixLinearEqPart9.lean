import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.MatrixLinear.CoreArithmeticNs2152MatrixLinearExistsPart2

noncomputable section

open Filter Topology

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem matrix_linear_eq_lem_6018 : PolynomialRingsNs32 → IsDetExistsPred36 := by
  intro C n a Z
  obtain ⟨d1, -, d3, core_arithmetic_le_lem_3474, -⟩ := C.D1 n Z
  have matrixLinearDef_936 := (C.MatrixLinearNs1222 n).1
  have ne : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, (matrix_linear_eq_lem_128 (toP c y)).det ≠ 0 := fun c h y m z => by
    have := (d3 c (d1 c h).1 y m).2.2
    rw [(matrixLinearDef_936 _ ((d1 c h).2 y m).1).1, z] at this
    simp at this
  have polynomial_rings_prop_of_matrix_det_lem_6 : ∀ c c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → IsDiffMemPred c' → ∀ x ∈ c.source, x ∈ c'.source →
      (matrix_linear_eq_lem_128 (toP c (c x))).det = (matrix_linear_eq_lem_128 (toP c' (c' x))).det * (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c' (c x))).det := fun c c' h h' x m m' => by
    rw [(core_arithmetic_le_lem_3474 c c' (d1 c h).1 (d1 c' h').1 x ⟨m, m'⟩).2.2.1, (matrixLinearDef_936 _ ((d1 c' h').2 _ (c'.map_source m')).1).2.2.1, Matrix.det_mul]
  have op : ∀ c c' : ComplexAnalyticNs64 n Z.M, IsOpen (c.target ∩ c.symm ⁻¹' c'.source) := fun c c' => c.isOpen_inter_preimage_symm c'.open_source
  have nb : ∀ c c' : ComplexAnalyticNs64 n Z.M, ∀ x ∈ c.source, x ∈ c'.source → c.target ∩ c.symm ⁻¹' c'.source ∈ 𝓝 (c x) := fun c c' x m m' =>
    (op c c').mem_nhds ⟨c.map_source m, by rw [Set.mem_preimage, c.left_inv m]; exact m'⟩
  have artin_galois_prop_lem_1672 : ∀ c c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → IsDiffMemPred c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source, DifferentiableAt ℂ (c' ∘ c.symm) y :=
    fun c c' h h' y m => by
      have := ((core_arithmetic_le_lem_3474 c c' (d1 c h).1 (d1 c' h').1 (c.symm y) ⟨c.map_target m.1, m.2⟩).2.2.2.2.2 h h').1
      rwa [c.right_inv m.1] at this
  have hd : ∀ c c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → IsDiffMemPred c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source,
      DifferentiableAt ℂ (fun y => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c' y)).det) y := fun c c' h h' y m =>
    CoreArithmeticNs2152.diff_det_eq_of_matrix_lem_6 fun i j => differentiableAt_pi.1 (CoreArithmeticNs2152.diff_deriv_eq_lem_12 ((C.PolynomialRingsNs498 _ _ _ _ (op c c') fun z q =>
      (artin_galois_prop_lem_1672 c c' h h' z q).differentiableWithinAt).contDiffAt ((op c c').mem_nhds m)) (Pi.single j 1)) i
  have hp : ∀ Γ, IsTensorLiouvilleExistsPred8 a Z Γ → ∀ (c : ComplexAnalyticNs64 n Z.M) x, IsDiffMemPred c → x ∈ c.source →
      ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (detDef_6 a Γ c) y := fun Γ p c x h m => by
    obtain ⟨-, c', h', m', q⟩ := p.2 x
    have q' : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (detDef_6 a Γ c') ((c' ∘ c.symm) y) :=
      (artin_galois_prop_lem_1672 c c' h h' _ (mem_of_mem_nhds (nb c c' x m m'))).continuousAt.eventually (by rw [Function.comp_apply, c.left_inv m]; exact q)
    filter_upwards [nb c c' x m m', q'] with y u v
    refine (((hd c c' h h' y u).pow a).mul (v.comp y (artin_galois_prop_lem_1672 c c' h h' y u))).congr_of_eventuallyEq ?_
    filter_upwards [(op c c').mem_nhds u] with z w
    have := polynomial_rings_prop_of_matrix_det_lem_6 c c' h h' _ (c.map_target w.1) w.2
    rw [c.right_inv w.1] at this
    change detDef_6 a Γ c z = (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c' z)).det ^ a * detDef_6 a Γ c' (c' (c.symm z))
    simp only [detDef_6]
    rw [this, c'.left_inv w.2]
    ring
  intro Γ p
  have nz : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, detDef_6 a Γ c y ≠ 0 := fun c h y m =>
    mul_ne_zero (pow_ne_zero a (ne c h y m)) (p.2 _).1
  refine ⟨fun c x h m => ⟨hp Γ p c x h m, nz c h _ (c.map_source m), fun c' h' m' => ⟨polynomial_rings_prop_of_matrix_det_lem_6 c c' h h' x m m',
    eventually_of_mem (nb c c' x m m') (hd c c' h h')⟩, fun ζ e => CoreArithmeticNs2152.matrix_linear_exists_of_poly_lem (hp Γ p c x h m) (nz c h _ (c.map_source m)) p.1 e⟩,
    fun Γ' p' => CoreArithmeticNs2152.matrix_linear_prop_of_diff_lem_2 (E := E n) fun x => ?_⟩
  have m := mem_chart_source (E n) x
  have h := Z.artin_galois_prop_lem_1672 x
  generalize chartAt (E n) x = c at m h
  filter_upwards [hp Γ' p' c x h m, hp Γ p c x h m, c.open_target.mem_nhds (c.map_source m)] with y u v w
  refine (u.mul (v.inv (nz c h y w))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds w] with z k
  exact (mul_div_mul_left _ _ (pow_ne_zero a (ne c h z k))).symm.trans (div_eq_mul_inv _ _)

end ProjectiveVarieties.CoreArithmeticNs3214
