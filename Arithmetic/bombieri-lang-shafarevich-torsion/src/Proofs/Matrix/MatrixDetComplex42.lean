import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Matrix.MatrixDetComplexEq5

noncomputable section

open Filter Topology

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_14190 : AuxStruct12 → detComplexEventuallyDef_2 := by
  intro C n a Z
  obtain ⟨d1, -, d3, aux_sym_5663, -⟩ := C.D1 n Z
  have aux_sym_6713 := (C.aux_sym_4746 n).1
  have ne : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, (aux_sym_211 (toP c y)).det ≠ 0 := fun c h y m z => by
    have := (d3 c (d1 c h).1 y m).2.2
    rw [(aux_sym_6713 _ ((d1 c h).2 y m).1).1, z] at this
    simp at this
  have aux_sym_7737 : ∀ c c' : AuxStruct121 n Z.M, complexDerivDef_28 c → complexDerivDef_28 c' → ∀ x ∈ c.source, x ∈ c'.source →
      (aux_sym_211 (toP c (c x))).det = (aux_sym_211 (toP c' (c' x))).det * (aux_sym_211 (aux_sym_79 c c' (c x))).det := fun c c' h h' x m m' => by
    rw [(aux_sym_5663 c c' (d1 c h).1 (d1 c' h').1 x ⟨m, m'⟩).2.2.1, (aux_sym_6713 _ ((d1 c' h').2 _ (c'.map_source m')).1).2.2.1, Matrix.det_mul]
  have op : ∀ c c' : AuxStruct121 n Z.M, IsOpen (c.target ∩ c.symm ⁻¹' c'.source) := fun c c' => c.isOpen_inter_preimage_symm c'.open_source
  have nb : ∀ c c' : AuxStruct121 n Z.M, ∀ x ∈ c.source, x ∈ c'.source → c.target ∩ c.symm ⁻¹' c'.source ∈ 𝓝 (c x) := fun c c' x m m' =>
    (op c c').mem_nhds ⟨c.map_source m, by rw [Set.mem_preimage, c.left_inv m]; exact m'⟩
  have aux_sym_5811 : ∀ c c' : AuxStruct121 n Z.M, complexDerivDef_28 c → complexDerivDef_28 c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source, DifferentiableAt ℂ (c' ∘ c.symm) y :=
    fun c c' h h' y m => by
      have := ((aux_sym_5663 c c' (d1 c h).1 (d1 c' h').1 (c.symm y) ⟨c.map_target m.1, m.2⟩).2.2.2.2.2 h h').1
      rwa [c.right_inv m.1] at this
  have hd : ∀ c c' : AuxStruct121 n Z.M, complexDerivDef_28 c → complexDerivDef_28 c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source,
      DifferentiableAt ℂ (fun y => (aux_sym_211 (aux_sym_79 c c' y)).det) y := fun c c' h h' y m =>
    aux_sym_5737.aux_sym_6395 fun i j => differentiableAt_pi.1 (aux_sym_5737.aux_sym_2511 ((C.aux_sym_2105 _ _ _ _ (op c c') fun z q =>
      (aux_sym_5811 c c' h h' z q).differentiableWithinAt).contDiffAt ((op c c').mem_nhds m)) (Pi.single j 1)) i
  have hp : ∀ Γ, auxDef_2363 a Z Γ → ∀ (c : AuxStruct121 n Z.M) x, complexDerivDef_28 c → x ∈ c.source →
      ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (aux_sym_4476 a Γ c) y := fun Γ p c x h m => by
    obtain ⟨-, c', h', m', q⟩ := p.2 x
    have q' : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (aux_sym_4476 a Γ c') ((c' ∘ c.symm) y) :=
      (aux_sym_5811 c c' h h' _ (mem_of_mem_nhds (nb c c' x m m'))).continuousAt.eventually (by rw [Function.comp_apply, c.left_inv m]; exact q)
    filter_upwards [nb c c' x m m', q'] with y u v
    refine (((hd c c' h h' y u).pow a).mul (v.comp y (aux_sym_5811 c c' h h' y u))).congr_of_eventuallyEq ?_
    filter_upwards [(op c c').mem_nhds u] with z w
    have := aux_sym_7737 c c' h h' _ (c.map_target w.1) w.2
    rw [c.right_inv w.1] at this
    change aux_sym_4476 a Γ c z = (aux_sym_211 (aux_sym_79 c c' z)).det ^ a * aux_sym_4476 a Γ c' (c' (c.symm z))
    simp only [aux_sym_4476]
    rw [this, c'.left_inv w.2]
    ring
  intro Γ p
  have nz : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, aux_sym_4476 a Γ c y ≠ 0 := fun c h y m =>
    mul_ne_zero (pow_ne_zero a (ne c h y m)) (p.2 _).1
  refine ⟨fun c x h m => ⟨hp Γ p c x h m, nz c h _ (c.map_source m), fun c' h' m' => ⟨aux_sym_7737 c c' h h' x m m',
    eventually_of_mem (nb c c' x m m') (hd c c' h h')⟩, fun ζ e => aux_sym_5737.aux_sym_196 (hp Γ p c x h m) (nz c h _ (c.map_source m)) p.1 e⟩,
    fun Γ' p' => aux_sym_5737.aux_sym_7991 (E := E n) fun x => ?_⟩
  have m := mem_chart_source (E n) x
  have h := Z.aux_sym_5811 x
  generalize chartAt (E n) x = c at m h
  filter_upwards [hp Γ' p' c x h m, hp Γ p c x h m, c.open_target.mem_nhds (c.map_source m)] with y u v w
  refine (u.mul (v.inv (nz c h y w))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds w] with z k
  exact (mul_div_mul_left _ _ (pow_ne_zero a (ne c h z k))).symm.trans (div_eq_mul_inv _ _)

end aux_sym_7646.aux_sym_8701
