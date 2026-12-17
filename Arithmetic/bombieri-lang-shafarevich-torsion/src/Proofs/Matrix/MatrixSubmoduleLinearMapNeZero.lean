import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace aux_sym_3085.P.MatrixSubmoduleNs10
open aux_sym_2950.T Matrix

section
variable {ι κ μ : Type}

theorem aux_sym_9244 {x : ι → ℂ} {y : κ → ℂ} (σ : μ ≃ ι × κ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun k => x (σ k).1 * y (σ k).2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h
  have h1 := congrFun h (σ.symm (i, j))
  simp only [Equiv.apply_symm_apply] at h1
  exact mul_ne_zero hi hj h1

theorem aux_lem_27292 {x x' : ι → ℂ} {y y' : κ → ℂ} {c : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ i j, x i * y j = c * (x' i * y' j)) : (∃ a : ℂ, x = a • x') ∧ ∃ b : ℂ, y = b • y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨c * y' j / y j, funext fun i' => ?_⟩, c * x' i / x i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination h i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination h i j'

variable [Fintype ι] [Fintype κ] [Fintype μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : E → ι → ℂ} {Y : E → κ → ℂ}

theorem complex_deriv_lem_26 (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    Differentiable ℂ fun w k => X w (σ k).1 * Y w (σ k).2 :=
  differentiable_pi.2 fun k => (differentiable_pi.1 hX (σ k).1).mul (differentiable_pi.1 hY (σ k).2)

theorem complex_deriv_eq_lem_51 (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) {z t : E} {c : ℂ} (hx : X z ≠ 0)
    (hy : Y z ≠ 0) (h : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t = c • fun k => X z (σ k).1 * Y z (σ k).2) :
    (∃ a : ℂ, fderiv ℂ X z t = a • X z) ∧ ∃ b : ℂ, fderiv ℂ Y z t = b • Y z := by
  have aux_sym_4918 : ∀ k, X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 =
      c * (X z (σ k).1 * Y z (σ k).2) := by
    intro k
    have a1 := hasFDerivAt_pi'.1 (hX z).hasFDerivAt (σ k).1
    have a2 := hasFDerivAt_pi'.1 (hY z).hasFDerivAt (σ k).2
    have a3 := hasFDerivAt_pi'.1 (complex_deriv_lem_26 σ hX hY z).hasFDerivAt k
    have aux_sym_6135 : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t k =
        X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 :=
      DFunLike.congr_fun (a3.unique (a1.mul a2)) t
    rw [← aux_sym_6135, h]
    rfl
  have key : ∀ i j, X z i * fderiv ℂ Y z t j + Y z j * fderiv ℂ X z t i = c * (X z i * Y z j) := fun i j => by
    have := aux_sym_4918 (σ.symm (i, j))
    simpa only [Equiv.apply_symm_apply] using this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨(c * Y z j - fderiv ℂ Y z t j) / Y z j, funext fun i' => ?_⟩,
    (c * X z i - fderiv ℂ X z t i) / X z i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination key i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination key i j'
end

variable {g g' m : ℕ} {I I' : Type} [Fintype I] [Fintype I']

theorem aux_sym_10127 (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z l : Fin g → ℂ) :
    aux_sym_106 (Nᴴ * H * N) z l = aux_sym_106 H (N *ᵥ z) (N *ᵥ l) := by
  unfold aux_sym_106
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem eq_of_complex_lem_586 (H H' : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : aux_sym_106 (H + H') z l = aux_sym_106 H z l + aux_sym_106 H' z l := by
  unfold aux_sym_106
  rw [add_mulVec, dotProduct_add]

theorem of_matrix_complex_lem_66 {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {H : Matrix (Fin g') (Fin g') ℂ}
    {ϑ : (Fin g' → ℂ) → I → ℂ} (t : aux_sym_3548 Λ' H ϑ) (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') :
    aux_sym_3548 Λ (Nᴴ * H * N) fun z => ϑ (N *ᵥ z) := by
  refine ⟨isHermitian_conjTranspose_mul_mul N t.aux_sym_8293,
    t.diff.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)).differentiable, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.aux_sym_5201 _ (hN l hl)
  refine ⟨χ, h1, fun z => ?_⟩
  rw [aux_sym_10127, aux_sym_10127, mulVec_add]
  exact h2 _

theorem of_matrix_complex_lem_129 {Λ : AddSubgroup (Fin g → ℂ)} {H H' : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}
    {h_step_43419 : (Fin g → ℂ) → I' → ℂ} (t : aux_sym_3548 Λ H ϑ) (t' : aux_sym_3548 Λ H' h_step_43419) :
    aux_sym_3548 Λ (H + H') fun z (p : I × I') => ϑ z p.1 * h_step_43419 z p.2 := by
  refine ⟨t.aux_sym_8293.add t'.aux_sym_8293, complex_deriv_lem_26 (Equiv.refl _) t.diff t'.diff, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.aux_sym_5201 l hl
  obtain ⟨χ', h_step_48525, h2'⟩ := t'.aux_sym_5201 l hl
  refine ⟨χ * χ', by rw [norm_mul, h1, h_step_48525, one_mul], fun z => funext fun p => ?_⟩
  have e : (Real.pi : ℂ) * (aux_sym_106 (H + H') z l + aux_sym_106 (H + H') l l / 2) =
      Real.pi * (aux_sym_106 H z l + aux_sym_106 H l l / 2) + Real.pi * (aux_sym_106 H' z l + aux_sym_106 H' l l / 2) := by
    rw [eq_of_complex_lem_586, eq_of_complex_lem_586]
    ring
  rw [e, Complex.exp_add, h2, h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {e : Q →+* ℂ}

theorem of_matrix_complex_lem_45 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H H' : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} {y' : G → I' → Q} (s : aux_sym_10109 e Λ u H y) (s' : aux_sym_10109 e Λ u H' y') :
    aux_sym_10109 e Λ u (H + H') fun a => aux_sym_4751 (y a) (y' a) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  obtain ⟨h_step_43419, t', n', v'⟩ := s'.ex
  refine ⟨_, of_matrix_complex_lem_129 t t', fun z => aux_sym_9244 (Equiv.refl _) (n z) (n' z), fun z a h => ?_⟩
  obtain ⟨c, hc⟩ := v z a h
  obtain ⟨c', hc'⟩ := v' z a h
  refine ⟨c * c', funext fun p => ?_⟩
  rw [hc, hc']
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, aux_sym_4751, map_mul]
  ring

theorem of_matrix_complex_lem_126 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g') (Fin g') ℂ} {y : G' → I → Q} (s : aux_sym_10109 e Λ' u' H y)
    (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (f : G → G')
    (hf : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') : aux_sym_10109 e Λ u (Nᴴ * H * N) (y ∘ f) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  exact ⟨_, of_matrix_complex_lem_66 t N hN, fun z => n _, fun z a h => v _ _ (hf z a h)⟩

theorem of_complex_lem_555 (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) :
    aux_sym_10109 e Λ u 0 fun (_ : G) (_ : Unit) => (1 : Q) := by
  refine ⟨fun _ _ => 1, ⟨isHermitian_zero, differentiable_const _, fun l _ => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z h => one_ne_zero (congrFun h ()), fun z a _ => ⟨1, funext fun _ => by simp⟩⟩
  simp [aux_sym_106]

theorem ne_zero_of_matrix_complex_lem_11 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} (B : Base Λ u) (s : aux_sym_10109 e Λ u H y) (a : G) : y a ≠ 0 := by
  obtain ⟨ϑ, -, n, v⟩ := s.ex
  obtain ⟨z, hz⟩ := B.aux_sym_1139 a
  obtain ⟨c, hc⟩ := v z a hz
  intro h
  refine n z (funext fun i => ?_)
  rw [hc, h]
  simp

theorem hom {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') (N : Matrix (Fin g') (Fin g) ℂ)
    (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (h : ∀ z a, (z, a) ∈ u → ∃ a', (N *ᵥ z, a') ∈ u') :
    ∃ f : G →+ G', ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := by
  choose ζ hζ using B.aux_sym_1139
  choose f hf using fun a => h _ a (hζ a)
  have key : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := fun z a m => by
    have m1 := sub_mem m (hζ a)
    rw [Prod.mk_sub_mk, sub_self] at m1
    have aux_sym_1112 := add_mem ((B'.ker.1 _).2 (hN _ ((B.ker.1 _).1 m1))) (hf a)
    rwa [Prod.mk_add_mk, zero_add, mulVec_sub, sub_add_cancel] at aux_sym_1112
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, key⟩
  have m := sub_mem (key _ _ (add_mem (hζ a) (hζ b))) (add_mem (hf a) (hf b))
  have m' : (N *ᵥ (ζ a + ζ b) - (N *ᵥ ζ a + N *ᵥ ζ b), f (a + b) - (f a + f b)) ∈ u' := m
  rw [mulVec_add, sub_self] at m'
  exact sub_eq_zero.1 (B'.ker.2 _ m')

theorem aux_decl_112 (hk : aux_sym_7685) (aux_sym_6125 : auxDef_578) (aux_sym_6683 : auxDef_5761) {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) {H H' : Matrix (Fin g) (Fin g) ℂ} {y : G → I → Q} {y' : G → I' → Q} (s : aux_sym_10109 e Λ u H y)
    (s' : aux_sym_10109 e Λ u H' y') : (H = H' → aux_sym_7115 (ht ∘ y) = aux_sym_7115 (ht ∘ y')) ∧
      ∀ a, aux_sym_7115 (ht ∘ fun a => aux_sym_4751 (y a) (y' a)) a = aux_sym_7115 (ht ∘ y) a + aux_sym_7115 (ht ∘ y') a := by
  refine ⟨fun h => funext fun a => le_antisymm ?_ ?_, fun a => ?_⟩
  · simpa using aux_sym_6683 g G e Λ u B I Unit I' H 0 H' y _ y' 1 1 s (of_complex_lem_555 Λ u) s' (by rw [add_zero, h]) a
  · simpa using aux_sym_6683 g G e Λ u B I' Unit I H' 0 H y' _ y 1 1 s' (of_complex_lem_555 Λ u) s (by rw [add_zero, h]) a
  · have t := ((aux_sym_6125 g G e Λ u B I H y s).1.1 a).add ((aux_sym_6125 g G e Λ u B I' H' y' s').1.1 a)
    refine Filter.Tendsto.limUnder_eq (t.congr fun n => ?_)
    have k := (hk I I' (y (n • a)) (y' (n • a))).2.2.2.1 (ne_zero_of_matrix_complex_lem_11 B s _) (ne_zero_of_matrix_complex_lem_11 B s' _)
    simp only [Function.comp_apply]
    rw [k, add_div]

theorem aux_lem_20155 (L : (Fin g → ℂ) →L[ℂ] (Fin m → ℂ)) {S : Set (Fin g → ℂ)} {T : Set (Fin m → ℂ)}
    (hS : Submodule.span ℝ S = ⊤) (h : ∀ x ∈ S, L x ∈ T) (z : Fin g → ℂ) : L z ∈ Submodule.span ℝ T := by
  have k : Submodule.span ℝ S ≤ (Submodule.span ℝ T).comap (L.toLinearMap.restrictScalars ℝ) :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (h x hx)
  rw [hS] at k
  exact k Submodule.mem_top

theorem split (g g' : ℕ) : ∃ Φ : (Fin (g + g') → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ),
    ∀ z z', Φ (Fin.append z z') = (z, z') := by
  let L : (Fin (g + g') → ℂ) →ₗ[ℂ] (Fin g → ℂ) × (Fin g' → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Fin.castAdd g')).prod (LinearMap.funLeft ℂ ℂ (Fin.natAdd g))
  have e : ∀ z z', L (Fin.append z z') = (z, z') := fun z z' =>
    Prod.ext (funext fun i => Fin.append_left z z' i) (funext fun i => Fin.append_right z z' i)
  refine ⟨(LinearEquiv.ofBijective L ⟨fun w w' h => funext fun i => ?_, fun p => ⟨_, e p.1 p.2⟩⟩).toContinuousLinearEquiv, e⟩
  exact Fin.addCases (fun i => congrFun (congrArg Prod.fst h) i) (fun i => congrFun (congrArg Prod.snd h) i) i

variable (Φ : (Fin m → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ))

def aux_sym_297 (Λ : AddSubgroup (Fin g → ℂ)) (Λ' : AddSubgroup (Fin g' → ℂ)) : AddSubgroup (Fin m → ℂ) :=
  (Λ.prod Λ').comap (Φ : (Fin m → ℂ) →+ (Fin g → ℂ) × (Fin g' → ℂ))

theorem aux_iff_lem_351 {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {w : Fin m → ℂ} :
    w ∈ aux_sym_297 Φ Λ Λ' ↔ (Φ w).1 ∈ Λ ∧ (Φ w).2 ∈ Λ' := Iff.rfl

theorem of_complex_lem_961 {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} (h : AuxNs420 Λ) (h' : AuxNs420 Λ') :
    AuxNs420 (aux_sym_297 Φ Λ Λ') := by
  haveI := h.1
  haveI := h'.1
  refine ⟨DiscreteTopology.of_continuous_injective (β := Λ × Λ')
    (f := fun w : aux_sym_297 Φ Λ Λ' => (⟨(Φ w).1, w.2.1⟩, ⟨(Φ w).2, w.2.2⟩)) ?_ fun w w' e => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · have c : Continuous fun w : aux_sym_297 Φ Λ Λ' => Φ w := Φ.continuous.comp continuous_subtype_val
    exact (c.fst.subtype_mk _).prodMk (c.snd.subtype_mk _)
  · exact Subtype.ext (Φ.injective (Prod.ext (congrArg (fun p : Λ × Λ' => p.1.1) e) (congrArg (fun p : Λ × Λ' => p.2.1) e)))
  · have e : w = Φ.symm ((Φ w).1, 0) + Φ.symm (0, (Φ w).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, Φ.symm_apply_apply]
    rw [e]
    refine add_mem (aux_lem_20155 (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ _ _)) h.2 (fun x hx => ?_) (Φ w).1)
      (aux_lem_20155 (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ _ _)) h'.2 (fun x hx => ?_) (Φ w).2)
    · refine (aux_iff_lem_351 Φ (w := Φ.symm (x, 0))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨hx, zero_mem _⟩
    · refine (aux_iff_lem_351 Φ (w := Φ.symm (0, x))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨zero_mem _, hx⟩

theorem ring_hom_complex_lem {μ : Type} [Fintype μ] (σ : μ ≃ I × I') {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {X : (Fin g → ℂ) → I → ℂ} {Y : (Fin g' → ℂ) → I' → ℂ} (h : aux_sym_5356 (RingHom.id ℂ) Λ X) (h' : aux_sym_5356 (RingHom.id ℂ) Λ' Y) :
    aux_sym_5356 (RingHom.id ℂ) (aux_sym_297 Φ Λ Λ') fun w k => X (Φ w).1 (σ k).1 * Y (Φ w).2 (σ k).2 := by
  let p1 : (Fin m → ℂ) →L[ℂ] (Fin g → ℂ) := (ContinuousLinearMap.fst ℂ _ _).comp Φ.toContinuousLinearMap
  let p2 : (Fin m → ℂ) →L[ℂ] (Fin g' → ℂ) := (ContinuousLinearMap.snd ℂ _ _).comp Φ.toContinuousLinearMap
  have d1 : ∀ z, HasFDerivAt (fun w => X (Φ w).1) ((fderiv ℂ X (Φ z).1).comp p1) z := fun z =>
    HasFDerivAt.comp (f := p1) z (h.diff (p1 z)).hasFDerivAt p1.hasFDerivAt
  have d2 : ∀ z, HasFDerivAt (fun w => Y (Φ w).2) ((fderiv ℂ Y (Φ z).2).comp p2) z := fun z =>
    HasFDerivAt.comp (f := p2) z (h'.diff (p2 z)).hasFDerivAt p2.hasFDerivAt
  have D1 : Differentiable ℂ fun w => X (Φ w).1 := fun z => (d1 z).differentiableAt
  have D2 : Differentiable ℂ fun w => Y (Φ w).2 := fun z => (d2 z).differentiableAt
  refine ⟨complex_deriv_lem_26 σ D1 D2, fun z => aux_sym_9244 σ (h.ne _) (h'.ne _), fun z w => ?_, fun z t c k => ?_, ?_,
    fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [aux_iff_lem_351, map_sub, Prod.fst_sub, Prod.snd_sub, ← h.inj, ← h'.inj]
    constructor
    · rintro ⟨c, hc⟩
      refine aux_lem_27292 (c := c) (h.ne _) (h'.ne _) fun i j => ?_
      have := congrFun hc (σ.symm (i, j))
      simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using this
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      refine ⟨a * b, funext fun k => ?_⟩
      rw [ha, hb]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := complex_deriv_eq_lem_51 σ D1 D2 (h.ne _) (h'.ne _) k
    rw [(d1 z).fderiv] at ha
    rw [(d2 z).fderiv] at hb
    refine Φ.injective ?_
    rw [map_zero]
    exact Prod.ext (h.aux_sym_8220 _ (Φ t).1 a ha) (h'.aux_sym_8220 _ (Φ t).2 b hb)
  · obtain ⟨C, hC, hc⟩ := h.aux_sym_1588
    obtain ⟨C', hC', hc'⟩ := h'.aux_sym_1588
    refine ⟨Φ.symm '' (C ×ˢ C'), (hC.prod hC').image Φ.symm.continuous, fun z => ?_⟩
    obtain ⟨w, m1, l1⟩ := hc (Φ z).1
    obtain ⟨w', aux_sym_1112, aux_sym_1247⟩ := hc' (Φ z).2
    refine ⟨_, ⟨(w, w'), ⟨m1, aux_sym_1112⟩, rfl⟩, ?_⟩
    rw [aux_iff_lem_351, map_sub, Φ.apply_symm_apply]
    exact ⟨l1, aux_sym_1247⟩

def aux_decl_220 (u : AddSubgroup ((Fin g → ℂ) × G)) (u' : AddSubgroup ((Fin g' → ℂ) × G')) : AddSubgroup ((Fin m → ℂ) × (G × G')) where
  carrier := {p | ((Φ p.1).1, p.2.1) ∈ u ∧ ((Φ p.1).2, p.2.2) ∈ u'}
  add_mem' := fun {p q} hp hq => by
    have e : Φ (p + q).1 = Φ p.1 + Φ q.1 := map_add Φ p.1 q.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  zero_mem' := by
    have e : Φ (0 : (Fin m → ℂ) × (G × G')).1 = 0 := map_zero Φ
    rw [Set.mem_setOf_eq, e]
    exact ⟨zero_mem u, zero_mem u'⟩
  neg_mem' := fun {p} hp => by
    have e : Φ (-p).1 = -Φ p.1 := map_neg Φ p.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨neg_mem hp.1, neg_mem hp.2⟩

theorem iff_of_complex_lem_124 {u : AddSubgroup ((Fin g → ℂ) × G)} {u' : AddSubgroup ((Fin g' → ℂ) × G')} {w : Fin m → ℂ} {a : G × G'} :
    (w, a) ∈ aux_decl_220 Φ u u' ↔ ((Φ w).1, a.1) ∈ u ∧ ((Φ w).2, a.2) ∈ u' := Iff.rfl

theorem of_complex_lem_367 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') : Base (aux_sym_297 Φ Λ Λ') (aux_decl_220 Φ u u') := by
  refine ⟨of_complex_lem_961 Φ B.aux_sym_5846 B'.aux_sym_5846, ?_, fun a => ?_, ⟨fun z => and_congr (B.ker.1 _) (B'.ker.1 _), fun a h => ?_⟩,
    fun z n hn h => ?_⟩
  · obtain ⟨n, Λ₁, f, le, T⟩ := B.aux_sym_3763
    obtain ⟨n', h_step_51344, f', le', T'⟩ := B'.aux_sym_3763
    exact ⟨n * n', aux_sym_297 Φ Λ₁ h_step_51344, _, fun w hw => (aux_iff_lem_351 Φ).2 ⟨le hw.1, le' hw.2⟩, ring_hom_complex_lem Φ finProdFinEquiv.symm T T'⟩
  · obtain ⟨z, hz⟩ := B.aux_sym_1139 a.1
    obtain ⟨z', hz'⟩ := B'.aux_sym_1139 a.2
    refine ⟨Φ.symm (z, z'), ?_⟩
    rw [iff_of_complex_lem_124, Φ.apply_symm_apply]
    exact ⟨hz, hz'⟩
  · rw [iff_of_complex_lem_124, map_zero] at h
    exact Prod.ext (B.ker.2 _ h.1) (B'.ker.2 _ h.2)
  · rw [aux_iff_lem_351, map_nsmul] at h
    obtain ⟨a, ha⟩ := B.tor (Φ z).1 n hn h.1
    obtain ⟨a', ha'⟩ := B'.tor (Φ z).2 n hn h.2
    exact ⟨(a, a'), ha, ha'⟩

theorem exists_of_matrix_complex_lem_13 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g) (Fin g) ℂ} {H' : Matrix (Fin g') (Fin g') ℂ}
    {y : G → I → Q} {y' : G' → I' → Q} (s : aux_sym_10109 e Λ u H y) (s' : aux_sym_10109 e Λ' u' H' y') :
    ∃ H₂, aux_sym_10109 e (aux_sym_297 Φ Λ Λ') (aux_decl_220 Φ u u') H₂ fun p => aux_sym_4751 (y p.1) (y' p.2) := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin g) (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).1 :=
    ⟨LinearMap.toMatrix' ((LinearMap.fst ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N : Matrix (Fin g') (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).2 :=
    ⟨LinearMap.toMatrix' ((LinearMap.snd ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  exact ⟨_, of_matrix_complex_lem_45 (of_matrix_complex_lem_126 (Λ := aux_sym_297 Φ Λ Λ') (u := aux_decl_220 Φ u u') s N (fun l hl => by rw [hN]; exact hl.1) Prod.fst
      fun z a h => by rw [hN]; exact h.1)
    (of_matrix_complex_lem_126 (Λ := aux_sym_297 Φ Λ Λ') (u := aux_decl_220 Φ u u') s' N' (fun l hl => by rw [hN']; exact hl.2) Prod.snd
      fun z a h => by rw [hN']; exact h.2)⟩

end aux_sym_3085.P.MatrixSubmoduleNs10
