import Proofs.Measure.MeasurableMeasureIntegral20
set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_753
section
variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {y : B}
theorem deriv_lem_30 {φ : B → B} (h : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := h.fderiv_right (le_of_eq rfl)
theorem aux_sym_8712 {Γ : (B →L[ℝ] B) → V →L[ℂ] V} (hΓ : ContDiff ℝ ∞ Γ) {φ ψ : B → B} {R : B → V →L[ℂ] V} (h1 : ContDiffAt ℝ ∞ φ y) (h2 : ContDiffAt ℝ ∞ ψ (φ y))
    (h3 : ContDiffAt ℝ ∞ R (φ y)) : ContDiffAt ℝ ∞ (fun y => Γ (fderiv ℝ φ y) * R (φ y) * Γ (fderiv ℝ ψ (φ y))) y :=
  ((hΓ.contDiffAt.comp y (deriv_lem_30 h1)).mul (h3.comp y h1)).mul (hΓ.contDiffAt.comp y ((deriv_lem_30 h2).comp y h1))
variable {g : B → Matrix (Fin n) (Fin n) ℂ}
theorem aux_lem_871 {A : B → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hA : ContDiffAt ℝ ∞ A y) (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => ((Matrix.of fun i j => A z (Pi.single j 1) i)ᵀ * g z * (Matrix.of fun i j => A z (Pi.single j 1) i).map (starRingEnd ℂ)) j k) y := by
  have e : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z (Pi.single j 1) i) y := fun i j => contDiffAt_pi.1 (hA.clm_apply contDiffAt_const) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun i _ => (e i j).mul (hg i l)).mul (conjCLE.contDiff.contDiffAt.comp y (e l k))
theorem det_lem_33 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) : ContDiffAt ℝ ∞ (fun z => (g z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg _ _)
theorem aux_lem_21897 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) (j k : Fin n) : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ j k) y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((det_lem_33 hg).inv p.det_pos.ne').mul (det_lem_33 fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hg a b
theorem of_complex_lem_962 (c : ℂ) {X : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ X y) : ContDiffAt ℝ ∞ (fun z => c • X z) y := h.const_smul c
theorem sum_of_complex_lem_13 {f : B → Fin n → Fin n → ℂ} (hf : ∀ j k, ContDiffAt ℝ ∞ (fun z => f z j k) y) (c : ℂ) (X : Fin n → Fin n → V →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun z => c • ∑ j, ∑ k, f z j k • X j k) y :=
  of_complex_lem_962 c (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hf j k).smul contDiffAt_const)
theorem poly_aeval_mem_of_complex_lem {T : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ T y) (s : Finset ℕ) (c : ℕ → ℂ) (p : ℕ → Polynomial ℂ) :
    ContDiffAt ℝ ∞ (fun z => ∑ k ∈ s, c k • Polynomial.aeval (T z) (p k)) y := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact ContDiffAt.sum fun k _ => of_complex_lem_962 _ (ContDiffAt.sum fun i _ => of_complex_lem_962 _ (h.pow i))
theorem aux_sym_4293 {σ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V} (h : ∀ y : Fin n → Fin n → ℂ, (∀ j k, ContDiffAt ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of z j k) y) →
    (Matrix.of y).PosDef → ContDiffAt ℝ ∞ (fun z => σ (Matrix.of z)) y) : ContinuousOn σ {g | g.PosDef} := fun g p =>
  (h g (fun j k => contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id j) k) p).continuousAt.continuousWithinAt
theorem aux_lem_24211 {M : Type} [TopologicalSpace M] (c c' : OpenPartialHomeomorph M B) {x : M} (h : x ∈ c.source) (h' : x ∈ c'.source) {P : B → Prop}
    (p : ∀ x ∈ c.source ∩ c'.source, P (c x)) : ∀ᶠ y in 𝓝 (c x), P y := by
  filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source h, by simpa [c.left_inv h] using h'⟩] with y m
  exact c.right_inv m.1 ▸ p _ ⟨c.map_target m.1, m.2⟩
theorem aux_sym_4255 {R : Type} [Monoid R] {a b X Y : R} (i : a * b = 1) (h : a * X = Y * a) : a * X * b = Y := by rw [h, mul_assoc, i, mul_one]
end

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (G : AuxNs3443 n V) {g : B → aux_sym_5046 n} {y : B}
theorem aux_lem_9832 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) :
    ContDiffAt ℝ ∞ (fun z => G.L (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.σ (g z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => G.L (g z)) y := sum_of_complex_lem_13 (f := fun z j k => g z j k) hg I fun j k => G.a j * G.b k
  have h2 : ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y := sum_of_complex_lem_13 (f := fun z j k => (g z)⁻¹ k j) (fun j k => aux_lem_21897 hg p k j) (-I) fun j k => G.b' k * G.a' j
  have h3 : ContDiffAt ℝ ∞ (fun z => G.T (g z)) y := contDiffAt_const.add (of_complex_lem_962 I (h1.sub h2))
  exact ⟨h1, h2, poly_aeval_mem_of_complex_lem h3 (Finset.range (n + 1)) (fun k => (-1) ^ k) fun k => Lagrange.basis (Finset.range (n + 1)) (aux_sym_118 n) k⟩
end aux_sym_753
open aux_sym_753

theorem aux_lem_10744 : AuxStruct51 → auxDef_5440 → auxDef_10626 → complexContinuousDef_5 := by
  intro l d1 d3 n V _ _ _ G Z
  obtain ⟨c1, -, aux_sym_10146, aux_sym_10046, -⟩ := d1 n Z
  obtain ⟨g1, g2, aux_sym_8244, -, -, aux_sym_4651⟩ := l.G2 n V G
  obtain ⟨-, -, -, aux_sym_9236, h_step_42282, aux_sym_2565, -⟩ := l.aux_sym_8878 n V G
  have aux_sym_7635 : ∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ y ∈ c.target, G.Γ (toP c y) * G.Γ (auxDef_3953 c y) = 1 := fun c s y m => by rw [← g2, (aux_sym_10146 c s y m).2.1, g1]
  have aux_sym_4725 : ∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ y ∈ c.target, G.Γ (auxDef_3953 c y) * G.Γ (toP c y) = 1 := fun c s y m => by rw [← g2, (aux_sym_10146 c s y m).1, g1]
  have aux_sym_7737 : ∀ (a : Z.M → V →L[ℂ] V) (c : AuxStruct121 n Z.M), detDef_3 c → ∀ y ∈ c.target, (∃ c', detDef_3 c' ∧ c.symm y ∈ c'.source ∧ ContDiffAt ℝ ∞ (G.complexDef_488 a c') (c' (c.symm y))) →
      ContDiffAt ℝ ∞ (G.complexDef_488 a c) y := by
    rintro a c s y m ⟨c', s', m', h⟩
    have h1 := (aux_sym_10046 c c' s s' _ ⟨c.map_target m, m'⟩).1
    have e := aux_lem_24211 c c' (c.map_target m) m' (P := fun y => G.complexDef_488 a c y =
        G.Γ (fderiv ℝ (c' ∘ c.symm) y) * G.complexDef_488 a c' ((c' ∘ c.symm) y) * G.Γ (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) y))) fun x k => by
      simp only [Function.comp_apply, AuxNs3443.complexDef_488, c.left_inv k.1, c'.left_inv k.2, (aux_sym_10046 c c' s s' x k).2.2.1, (aux_sym_10046 c' c s' s x k.symm).2.2.2.1, g2, mul_assoc, aux_sym_79]
    rw [c.right_inv m] at h1 e
    exact (aux_sym_8712 aux_sym_8244 h1 (aux_sym_10046 c' c s' s _ ⟨m', c.map_target m⟩).1 h).congr_of_eventuallyEq e
  have loc : ∀ a : Z.M → V →L[ℂ] V, (∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.complexDef_488 a c) y) → eventuallyNhdsNormDef (G.complexDef_488 a) := fun a h x =>
    ⟨_, Z.aux_sym_5811 x, mem_chart_source _ x, eventually_of_mem (chart_target_mem_nhds _ x) (h _ (Z.aux_sym_5811 x))⟩
  have aux_sym_9211 : ∀ (a : Z.M → V →L[ℂ] V) (F : AuxStruct121 n Z.M → E n → V →L[ℂ] V), (∀ c, complexDerivDef_28 c → ∀ y ∈ c.target, G.complexDef_488 a c y = F c y ∧ ContDiffAt ℝ ∞ (F c) y) →
      eventuallyNhdsNormDef (G.complexDef_488 a) := fun a F h => loc a fun c s y m => (h c s y m).2.congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds m) fun z k => (h c s z k).1)
  have aux_sym_2058 : ∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ y ∈ c.target, G.complexDef_488 (fun _ => G.h) c y = G.h := fun c s y m => aux_sym_4255 (aux_sym_7635 c s y m) (by
    rw [aux_sym_2565, mul_sub, sub_mul, (aux_sym_9236 (toP c y) (.id ℝ _) (.id ℝ _) rfl).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  have aux_sym_9056 : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, G.complexDef_488 (fun _ => G.N) c y = G.N := fun c s y m => aux_sym_4255 (aux_sym_7635 c (c1 c s).1 y m) (by
    rw [h_step_42282, mul_smul_comm, smul_mul_assoc, (aux_sym_9236 (toP c y) (aux_sym_5531 n) (aux_sym_5531 n) (ContinuousLinearMap.ext fun w => (((c1 c s).2 y m).1 w).symm)).1])
  have aux_sym_983 := fun (c : AuxStruct121 n Z.M) (s : complexDerivDef_28 c) y (m : y ∈ c.target) =>
    (l.aux_sym_2249 n V G _ (Z.pos (c.symm y))).2.2.2.2.2.2.2 (toP c y) ((c1 c s).2 y m).1 (aux_sym_10146 c (c1 c s).1 y m).2.2.ne'
  have aux_sym_6872 : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, ∀ j k, ContDiffAt ℝ ∞ (fun z => auxDef_9352 Z.g c z j k) y := fun c s y m j k => by
    obtain ⟨c', θ, s', m', p⟩ := Z.aux_sym_3103 (c.symm y)
    have h1 := (aux_sym_10046 c c' (c1 c s).1 (c1 c' s').1 _ ⟨c.map_target m, m'⟩).1
    have e := aux_lem_24211 c c' (c.map_target m) m' (P := fun y => auxDef_9352 Z.g c y j k = pull (fderiv ℝ (c' ∘ c.symm) y) (auxDef_9352 Z.g c' ((c' ∘ c.symm) y)) j k) fun x q => by
      rw [Function.comp_apply, c.left_inv q.1, (d3 n Z c c' x s s' q.1 q.2).2.2.2]
      rfl
    rw [c.right_inv m] at h1 e
    have h2 := ((l.E8 n V G).1 _ θ _ p).self_of_nhds.1
    exact (aux_lem_871 (g := fun z => auxDef_9352 Z.g c' ((c' ∘ c.symm) z)) (deriv_lem_30 h1) (fun a b => ContDiffAt.comp (g := fun z => auxDef_9352 Z.g c' z a b) y (h2 a b) h1) j k).congr_of_eventuallyEq e
  have aux_sym_3178 : ∀ c : AuxStruct121 n Z.M, complexDerivDef_28 c → ∀ y ∈ c.target, G.complexDef_488 (fun x => G.L (Z.g x)) c y = G.L (auxDef_9352 Z.g c y) ∧ G.complexDef_488 (fun x => G.Λ (Z.g x)) c y = G.Λ (auxDef_9352 Z.g c y) ∧
      G.complexDef_488 (fun x => G.σ (Z.g x)) c y = G.σ (auxDef_9352 Z.g c y) := fun c s y m =>
    ⟨aux_sym_4255 (aux_sym_7635 c (c1 c s).1 y m) (aux_sym_983 c s y m).2.2.1, aux_sym_4255 (aux_sym_7635 c (c1 c s).1 y m) (aux_sym_983 c s y m).2.2.2.1, aux_sym_4255 (aux_sym_7635 c (c1 c s).1 y m) (aux_sym_983 c s y m).2.2.2.2⟩
  have h_step_34083 := fun (c : AuxStruct121 n Z.M) (s : complexDerivDef_28 c) y (m : y ∈ c.target) => aux_lem_9832 G (g := auxDef_9352 Z.g c) (aux_sym_6872 c s y m) (aux_sym_983 c s y m).1
  refine ⟨fun a h => loc a fun c s y m => aux_sym_7737 a c (c1 c s).1 y m (h _), fun c s y m => ⟨fun a => ⟨fun h => aux_sym_7737 a c s y m ?_, fun u => ?_, fun a' => ?_⟩,
    aux_sym_4255 (aux_sym_7635 c s y m) ((mul_one _).trans (one_mul _).symm), aux_sym_2058 c s y m, fun η => aux_sym_4255 (aux_sym_7635 c s y m) (G.fld_249 _ _)⟩, fun c s y m => ?_, ?_, aux_sym_4293 fun y h p => (aux_lem_9832 G h p).2.2⟩
  · obtain ⟨c', s', m', h'⟩ := h (c.symm y)
    exact ⟨c', (c1 c' s').1, m', h'.self_of_nhds⟩
  · have e : G.Γ (auxDef_3953 c y) (G.Γ (toP c y) (u (c.symm y))) = u (c.symm y) := DFunLike.congr_fun (aux_sym_4725 c s y m) _
    change G.Γ (toP c y) (a (c.symm y) (u (c.symm y))) = G.Γ (toP c y) (a (c.symm y) (G.Γ (auxDef_3953 c y) (G.Γ (toP c y) (u (c.symm y)))))
    rw [e]
  · simp only [AuxNs3443.complexDef_488, Pi.mul_apply, mul_assoc]
    rw [← mul_assoc (G.Γ (auxDef_3953 c y)), aux_sym_4725 c s y m, one_mul]
  · have i := aux_sym_7635 c (c1 c s).1 y m
    have lin := ((c1 c s).2 y m).1
    have t := (aux_sym_10146 c (c1 c s).1 y m).1
    refine ⟨(aux_sym_983 c s y m).1, aux_sym_6872 c s y m, aux_sym_9056 c s y m, (aux_sym_3178 c s y m).1, (aux_sym_3178 c s y m).2.1, (aux_sym_3178 c s y m).2.2, fun μ => ?_, fun w => aux_sym_4255 i ?_, fun Ω => ?_⟩
    · have := (aux_sym_9236 (toP c y) (μ (c.symm y)) (auxDef_3530 μ c y) (by rw [auxDef_3530, ← ContinuousLinearMap.comp_assoc, t, ContinuousLinearMap.id_comp])).2 lin
      exact ⟨aux_sym_4255 i this.1, aux_sym_4255 i this.2⟩
    · have e : toP c y (auxDef_14233 w c y) = w (c.symm y) := DFunLike.congr_fun t _
      have := (aux_sym_4651 _ lin).2.2.1 (auxDef_14233 w c y)
      rwa [e] at this
    · change G.Γ (toP c y) (Ω (c.symm y) • G.top) = _
      rw [map_smul, (aux_sym_4651 _ lin).1, smul_smul, mul_comm]
      rfl
  · simp only [List.forall_mem_cons]
    exact ⟨aux_sym_9211 _ (fun _ _ => G.N) fun c s y m => ⟨aux_sym_9056 c s y m, contDiffAt_const⟩, aux_sym_9211 _ (fun _ _ => G.h) fun c s y m => ⟨aux_sym_2058 c (c1 c s).1 y m, contDiffAt_const⟩,
      aux_sym_9211 _ (fun c y => G.L (auxDef_9352 Z.g c y)) fun c s y m => ⟨(aux_sym_3178 c s y m).1, (h_step_34083 c s y m).1⟩, aux_sym_9211 _ (fun c y => G.Λ (auxDef_9352 Z.g c y)) fun c s y m => ⟨(aux_sym_3178 c s y m).2.1, (h_step_34083 c s y m).2.1⟩,
      aux_sym_9211 _ (fun c y => G.σ (auxDef_9352 Z.g c y)) fun c s y m => ⟨(aux_sym_3178 c s y m).2.2, (h_step_34083 c s y m).2.2⟩, fun _ h => absurd h List.not_mem_nil⟩
end aux_sym_7646.aux_sym_8701
