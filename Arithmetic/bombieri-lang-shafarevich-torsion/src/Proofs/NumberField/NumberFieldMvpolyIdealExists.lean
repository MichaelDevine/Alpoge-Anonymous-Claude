import Proofs.MvPolynomial.MvpolyComplex2
set_option autoImplicit false

namespace aux_sym_7646.C
open MvPolynomial NumberField aux_sym_4033 aux_sym_7646.E aux_sym_7646.B

theorem AuxNs138.aux_decl_19 {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ y : Fin n → R, IsTranscendenceBasis k y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans h)
  exact ⟨_, hs.comp_equiv e.symm⟩

theorem AuxNs138.up {N n c c' : ℕ} {B B' : ℝ} {K : Type} [Field K] [NumberField K] {I : Ideal (aux_sym_123 N K)} (l : c ≤ c') (l' : B ≤ B') :
    numberFieldMvpolyFinrankDef_72 n c B I → numberFieldMvpolyFinrankDef_72 n c' B' I := fun ⟨L, R, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => (h α).trans l'⟩

theorem AuxNs138.eq_of_ring_hom_lem_332 (o : AuxStruct259) {N : ℕ} {K L J : Type} [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → aux_sym_123 N K) :
    aux_decl_279 ((aux_decl_279 (gen G)).map (map φ)) = aux_decl_279 (gen (aux_sym_10091 φ G)) := by
  let _ := φ.toAlgebra
  rw [((o.gen N K J G).2.2.2 L φ).1]
  exact (congrArg aux_decl_279 (o.field N K L (gen G)).2.1.symm).trans (o.sat N L _).2.1

theorem aux_lem_1080 : AuxStruct259 → auxDef_12709 → auxDef_5359 → ringHomDef_42 → numberFieldFinrankLogDef_62 → numberFieldFinrankRingHomDef_11 → numberFieldRingHomDef_8 → AuxNs3287 complexDef_628 → numberFieldFinrankLogDef_25 := by
  rintro o ⟨cm, pm, hm⟩ ir aux_sym_1771 ⟨E, pE, ch, aux_sym_4184, hh⟩ ⟨aux_sym_3044, pb, hb⟩ ⟨r1, ce, aux_sym_9551, r2⟩ aux_sym_6762
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.fld_1204 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := aux_sym_6762 (fun σ k => E (σ + k + k))
    (pE.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) Primrec.snd).to_comp)
  obtain ⟨g, aux_sym_6909, aux_sym_9945, aux_sym_6360⟩ := o.fld_1437 ch aux_sym_4184
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, aux_sym_9551.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => aux_sym_3044 (s₂ σ) * (g (s₂ σ) + 1), ((o.fld_1204 _ _).2 (pb.comp p2) (ad (aux_sym_6909.comp p2) (.const 1))).2.1, ?_⟩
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
  obtain ⟨τ, rfl, aux_sym_10146⟩ := (aux_sym_1771 _ K ℂ φ _ k p y τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := hh (s₁ σ + k + k) k _ p M K y τ (by omega) M0 aux_sym_10146 aux_sym_10865
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine AuxNs138.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((aux_sym_6360 (s₁ σ + k + k)).trans (aux_sym_9945 (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))

end aux_sym_7646.C
