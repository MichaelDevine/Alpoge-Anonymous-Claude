import Proofs.Matrix.MatrixTraceSubmodule23
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs3862
open Matrix Complex Filter Topology aux_sym_6671.L AuxNs1657 MatrixTraceNs8 Polynomial
variable {D : AuxStruct54} {e : aux_sym_5046 D.n ℝ} {π g : aux_sym_5046 D.n ℚ}

theorem aux_sym_27 {R : Type} [CommRing R] {p c : aux_sym_5046 D.n R} (h : aux_sym_9224 p) (hc : c ∈ AuxNs31 D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.aux_sym_294 ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, aux_sym_8753⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← aux_sym_8753, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : aux_sym_5046 D.n R} (h : aux_sym_9224 p) : pᵀ * aux_sym_9261 D.L R = aux_sym_9261 D.L R * p := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, ← h.r, ← h.l, mul_assoc]
theorem eq_of_linear_map_lem_54 (l : ℝ →ₗ[ℚ] ℚ) (a : aux_sym_5046 D.n ℚ) : (e * aux_sym_4062 a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, aux_sym_4062, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem eq_of_linear_map_lem_81 (l : ℝ →ₗ[ℚ] ℚ) (a : aux_sym_5046 D.n ℚ) : (aux_sym_4062 a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, aux_sym_4062, ← Rat.smul_def]
theorem trace_eq_of_linear_map_lem (l : ℝ →ₗ[ℚ] ℚ) (a : aux_sym_5046 D.n ℚ) : (e.map l * a).trace = l (e * aux_sym_4062 a).trace := by
  rw [← eq_of_linear_map_lem_54]; exact (AddMonoidHom.map_trace l _).symm
structure aux_sym_1158 (e : aux_sym_5046 D.n ℝ) (π : aux_sym_5046 D.n ℚ) : Prop where
  aux_sym_1889 : submoduleDef_111 D e
  ce : aux_sym_9224 π
  aux_sym_2 : e * aux_sym_4062 π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * aux_sym_3042 ℂ B = e.map (algebraMap ℝ ℂ) * aux_sym_3042 ℂ B' → π * B = π * B'
theorem aux_decl_188 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (h : submoduleDef_111 D e) {U : aux_sym_5898 D.n} (t : D.AuxNs458 U D.y₀) (s : D.aux_sym_179 U D.y₀ = D.X) :
    ∃ π, aux_sym_1158 e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := MatrixSubmoduleNs20.aux_sym_3763 aux_sym_10256 aux_sym_2 aux_sym_8116 h t s
  exact ⟨π, ⟨h, ⟨(aux_sym_2364 π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (aux_sym_7726 v).2.symm, fun v => ((aux_sym_7726 v).2.trans (aux_sym_7726 v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← MatrixSubmoduleNs20.aux_eq_lem_13948] at p2)),
    fun v k => aux_sym_838 v (MatrixSubmoduleNs20.aux_sym_3256 aux_sym_8116 h k), aux_sym_2364⟩, p1⟩
theorem aux_sym_1158.aux_sym_35 (h : aux_sym_1158 e π) (a : aux_sym_9710 D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.aux_sym_1889.2 (aux_sym_8218 ((1 - π) *ᵥ v))).2 y hy
  rwa [← eq_of_matrix_lem_481, mulVec_mulVec _ e, show aux_sym_4062 (1 - π) = aux_sym_4062 1 - aux_sym_4062 π from map_sub (aux_sym_3042 ℝ) _ _, aux_eq_lem_4667, mul_sub, mul_one, h.aux_sym_2, sub_self,
    zero_mulVec, sub_zero, ← aux_eq_lem_4667, ← show aux_sym_4062 (1 - π) = aux_sym_4062 1 - aux_sym_4062 π from map_sub (aux_sym_3042 ℝ) _ _, eq_of_matrix_lem_481] at this)
theorem aux_sym_1158.aux_sym_1126 (el : nhdsNormExpDef) (h : aux_sym_1158 e π) (a : aux_sym_9710 D g) : g * π = π * g := by
  have b := aux_lem_7079 el a
  have k : (1 - π)ᵀ * aux_sym_9261 D.L ℚ = aux_sym_9261 D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.aux_sym_35 a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, aux_sym_10576.aux_sym_9261 b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.aux_sym_35 a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem aux_sym_1158.alg_hom_complex_eq_lem_15 (h : aux_sym_1158 e π) : e.map (algebraMap ℝ ℂ) * aux_sym_3042 ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.aux_sym_2
  rwa [map_mul, show aux_sym_4062 π = aux_sym_3042 ℝ π from rfl, alg_hom_eq_lem_121] at this

theorem aux_sym_1158.aux_sym_115 (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (aux_sym_5655 : F.AuxNs5713) (h : aux_sym_1158 e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := aux_decl_443 aux_sym_5655 D
  obtain ⟨e', i, -, -, n⟩ := aux_sym_2 D
  rw [← MatrixSubmoduleNs20.aux_eq_lem_15695 aux_sym_8116 h.aux_sym_1889 i, ← aux_decl_76 h.aux_sym_1889] at n
  have aux_sym_2847 := MatrixTraceNs8.aux_sym_119 aux_sym_8116 h.aux_sym_1889
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), aux_sym_4062 b ∈ AuxNs31 D ℝ := fun b hb =>
    mem_of_subalgebra_lem_32 (AuxNs31 D ℝ) (by rintro _ ⟨x, rfl⟩; rw [aux_sym_4224]; exact aux_sym_7747 _) hb
  obtain ⟨a, a1, a2⟩ := aux_sym_27 aux_sym_2847 (m b hb)
  let W := Submodule.span ℝ ((fun b => e * aux_sym_4062 b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (aux_sym_5046 D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [aux_eq_lem_15563]; exact aux_sym_2847.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ AuxNs31 D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← aux_sym_2847.aux_sym_1126 hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (aux_sym_4062 b))) |>.2 ?_
      (aux_sym_2847.aux_sym_294 W (Submodule.subset_span ⟨1, one_mem _, by simp only [aux_eq_lem_4667, mul_one]⟩)
        (AuxNs1657.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ aux_sym_5248 D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * aux_sym_4062 (ad D.L ℚ _) = e * ad D.L ℝ (aux_sym_8218 x)
            rw [← h.ce.l, aux_eq_lem_15563, ← mul_assoc, h.aux_sym_2, aux_eq_lem_11692]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * aux_sym_4062 u * aux_sym_4062 b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), trace_eq_of_linear_map_lem, aux_eq_lem_15563, ← mul_assoc, h.aux_sym_2, aux_eq_lem_15563, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show aux_sym_4062 b = aux_sym_3042 ℝ b from rfl, alg_hom_eq_lem_121, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (aux_sym_3042 ℂ)] at this

theorem aux_sym_1158.aux_decl_224 (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (h : aux_sym_1158 e π) {δ δ' : aux_sym_5046 D.n ℚ} {y x} {η : aux_sym_5046 D.n ℂ} (a : aux_sym_10005 D δ y x) (a' : aux_sym_9710 D δ')
    (b : N.AuxNs120 D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * aux_sym_4062 δ').map ofReal * η = η * (e * aux_sym_4062 δ).map ofReal) :
    ∃ x', aux_sym_995 π δ x (π * δ') x' := by
  have aux_sym_6769 : aux_sym_9224 (e.map (algebraMap ℝ ℂ)) := (MatrixTraceNs8.aux_sym_119 aux_sym_8116 h.aux_sym_1889).map (algebraMap ℝ ℂ)
  have g1 := aux_decl_187 aux_sym_2 aux_sym_8116 el h.aux_sym_1889 ℂ a.1
  have g2 := aux_decl_187 aux_sym_2 aux_sym_8116 el h.aux_sym_1889 ℂ a'
  have f : ∀ g, (e * aux_sym_4062 g).map ofReal = e.map (algebraMap ℝ ℂ) * aux_sym_3042 ℂ g := fun g => by
    rw [← alg_hom_eq_lem_121 (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := aux_sym_995.conj (x := x) aux_sym_6769 b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (aux_sym_995.self aux_sym_6769 g1.symm)
  have e1 := h.alg_hom_complex_eq_lem_15
  have e2 : aux_sym_3042 ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := aux_sym_3042 ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym aux_sym_6769, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * aux_sym_3042 ℂ δ') P = p * aux_sym_3042 ℂ (aeval (π * δ') P) := fun P => by
    have := aeval_eq_of_poly_lem_39 (η := 1) (r := p * aux_sym_3042 ℂ δ') (r' := aux_sym_3042 ℂ (π * δ')) (by simp) aux_sym_6769.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, aux_sym_6769.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := aux_eq_lem_12262 a
  obtain ⟨m, m1, aux_sym_1112⟩ : ∃ m, π * m = m ∧ p * aux_sym_3042 ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := eq_of_matrix_lem_467 D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, aux_sym_4224, aux_sym_4224, ← aux_eq_lem_2050, aux_sym_6769.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        aux_sym_6769.aux_sym_1126 (aux_sym_7747 _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = aux_sym_3042 ℂ m from rfl, aux_sym_1112, aux_sym_6769.l, aux_eq_lem_5927])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.aux_sym_1126 (aux_sym_7747 _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [aux_sym_1112, (k P).2 u, q])⟩⟩
  have := aeval_eq_of_poly_lem_39 (η := 1) (r := ad D.L ℂ z) (r' := aux_sym_3042 ℂ (ad D.L ℚ x')) (by simp) aux_sym_6769.id (aux_sym_6769.aux_sym_1126 (aux_sym_7747 _)) (by
    rw [aux_sym_4224]; exact aux_sym_6769.aux_sym_1126 (aux_sym_7747 _)) (by rw [one_mul, mul_one, aux_sym_1112]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem alg_hom_lem_20 (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : aux_sym_995 π α x r x') :
    aux_sym_995 (aux_sym_3042 K π) α x (aux_sym_3042 K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← aux_sym_4224, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← aux_sym_4224, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end aux_sym_6671.aux_sym_2962.AuxNs3862
