import Proofs.Galois.GaloisIntermediateFieldNumberField18
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.C aux_sym_7646.K.AuxStruct27

namespace aux_sym_7646.L

theorem aux_lem_8681 : AuxStruct259 → auxDef_12709 → auxDef_5359 → numberFieldFinrankLogDef_19 → numberFieldFinrankRingHomDef_29 → numberFieldRingHomDef_8 → AuxNs3287 aux_sym_207 → numberFieldFinrankLogDef_3 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, aux_sym_4184, hh⟩ ⟨aux_sym_3044, pb, hb⟩ ⟨r1, ce, aux_sym_9551, r2⟩ aux_sym_6762
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.fld_1204 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := aux_sym_6762 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, aux_sym_9551.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => aux_sym_3044 (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (aux_sym_4184.comp p2), ?_⟩
  intro σ N n d s M K _ _ G hσ M0 aux_sym_1403 gt go
  have nN := ((o.aux_sym_8186 N n K _).2 ((o.aux_sym_8186 N n K _).1 d 0 0 aux_sym_1403).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, aux_sym_10865⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have aux_sym_8938 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [aux_sym_6188, Set.image_insert_eq, map_zero, ← Set.range_comp] at aux_sym_8938
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have aux_sym_6072 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 aux_sym_1403
  rw [AuxNs138.eq_of_ring_hom_lem_332 o] at aux_sym_6072
  have pr : (aux_decl_279 (gen (aux_sym_10091 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := aux_sym_1403.integral ℂ φ
    rwa [← AuxNs138.eq_of_ring_hom_lem_332 o, ← show P = aux_decl_279 _ from Ideal.ext b]
  have ga : mvpolyEvalSumDef n d (cm σ) e (aux_sym_10091 φ G) := by
    obtain ⟨aux_sym_1305, R, _, _, x, g1, g2, aux_sym_8244, aux_sym_10718⟩ := gt
    obtain ⟨⟨R', _, _, j, aux_sym_6083⟩, up⟩ := (o.fld_2073 N d K R _ G x aux_sym_1305.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j aux_sym_8244 aux_sym_6083
    obtain ⟨z, hz⟩ := AuxNs138.aux_decl_19 (aux_sym_6083.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.aux_sym_7306 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.fld_2073 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) aux_sym_6072 (b.2 aux_sym_10718) e fun l => ?_
    obtain ⟨q, -, u⟩ := aux_sym_8938.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, aux_sym_3262, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), aux_sym_10091 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.aux_sym_710 N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga aux_sym_8938
  obtain ⟨τ, rfl, aux_sym_10146⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact AuxNs138.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 aux_sym_10146 aux_sym_10865))

end aux_sym_7646.L
