import Proofs.IntermediateField.IntermediateFieldMatrixDet19
import Proofs.Derivation.DerivationKaehlerMvpolyEqZero2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq7
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}

theorem aux_sym_326 (h : AuxNs34 m A) : m.AuxNs34 A := ⟨h.1, h.2.1, h.2.2⟩
theorem aux_sym_2124 (h : m.AuxNs34 A) : AuxNs34 m A := ⟨h.op, h.le, h.aux_sym_2804⟩
theorem aux_mem_lem_466 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.aux_sym_35 B) : f ∈ T.aux_sym_35 A := fun g k => a g (h k)
theorem aux_lem_2089 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.aux_sym_7997.2 ((m.aux_sym_7997.1 a).imp_left (aux_mem_lem_466 h))
theorem eq_of_ring_hom_subgroup_lem (l : m.AuxNs34 A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.aux_sym_35 B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.aux_sym_472 V (le a) b.2⟩ := by
  letI := l.aux_sym_175; letI := l.aux_sym_47 V; haveI := m.aux_lem_28116 l.op; haveI := l.aux_sym_2804
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := AuxNs462.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem aux_sym_10676 : auxDef_3783 := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.aux_sym_5843 o
  obtain ⟨g, r, e⟩ := eq_of_ring_hom_subgroup_lem (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, aux_sym_5613 (aux_mem_lem_466 i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.aux_sym_9066 (aux_sym_4831 (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.aux_sym_961 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.aux_lem_6059 a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, aux_mem_lem_466 inf_le_left r⟩⟩⟩
theorem aux_ne_zero_lem_220 (h : auxDef_1495 m V x I τ) : ∃ c ∈ m.χ, T.ev x (aux_sym_260 m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem eq_of_alg_hom_complex_lem_2 (G : AuxStruct77 m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (aux_sym_260 m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.aux_sym_35 A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.aux_sym_35 A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (aux_mem_lem_466 le (m.aux_mem_lem_2490 f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | aux_sym_3731 := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (aux_decl_227 T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have aux_sym_8407 := aux_sym_828 ⊥ (τ f) (τ g - τ' g) aux_sym_3731 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have aux_sym_6691 := aux_sym_828 ⊥ (τ' g) (τ f - τ' f) aux_sym_3731 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at aux_sym_8407 aux_sym_6691
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← aux_sym_8407, ← aux_sym_6691, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, aux_mem_lem_1971 G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (aux_sym_10676 T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.aux_mem_lem_1810 V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.aux_sym_10556 (x := x) o le (inv_mem r) fun f s => by
    rw [← aux_eq_lem_303, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem aux_lem_16755 : auxDef_2013 := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := aux_ne_zero_lem_220 h; eq_of_alg_hom_complex_lem_2 G k n o le τ τ' h.2.2.1 a e
theorem alg_hom_eq_of_ring_hom_complex_lem_4 {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : aux_sym_4014) x, T.ev x (Ψ (algebraMap aux_sym_4014 _ a)) = σ a) (a : aux_sym_4014) :
    ∃ b : aux_sym_4014, b.1 = σ a ∧ Ψ (algebraMap aux_sym_4014 _ a) = algebraMap aux_sym_4014 _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    aux_eq_lem_11073 fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem aux_lem_8131 {σ : Type} (a : aux_sym_4014) : algebraMap aux_sym_4014 (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem aux_sym_8248 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : aux_sym_4014) x, T.ev x (Ψ (algebraMap aux_sym_4014 _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.aux_sym_8306 σ Ψ A x x) :
    ∀ f ∈ T.aux_sym_35 A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := aux_lem_16755 T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := alg_hom_eq_of_ring_hom_complex_lem_4 h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap aux_sym_4014 _ a))) = _
      rw [e', AlgHom.commutes, aux_lem_8131, aux_lem_8131, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (aux_mem_lem_466 le (m.aux_sym_961 (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem coeff_mem_lem_16 (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) (f : T.R) (a) : coeff a (τ f) ∈ aux_sym_4014 := by
  obtain ⟨A, l, h⟩ := m.aux_lem_22754 fun _ : Unit => f
  refine aux_sym_9078.aux_sym_10572.aux_decl_66 (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728) (K := aux_sym_4014.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (aux_sym_8248 G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (aux_lem_29301 r f))).symm) f (h ()))).symm
theorem aux_sym_9438 : ringHomComplexCoeffDef_4 := fun _ _ _ _ G _ _ _ c => ⟨coeff_mem_lem_16 G c, fun _ _ _ o le s => aux_sym_8248 G c o le s.1⟩
theorem aux_sym_4924 (f : T.R) : f = ∑ j ∈ Finset.range ((T.aux_sym_9676 f).natDegree + 1), (T.aux_sym_9676 f).coeff j :=
  (eval_eq_lem_118 f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem aux_sym_7048 : finsetSumDef_22 := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.aux_decl_130 (m.aux_sym_7997.1 a).1 (m.aux_sym_7997.1 a).2) (m.aux_le_lem_1756 le_rfl),
  fun _ f => ⟨m.aux_sym_7997, fun a => ⟨_, _, fun j => ⟨coeff_lem_24 f j, coeff_mem_lem_5 a j⟩, aux_sym_4924 f⟩⟩⟩
theorem aux_lem_14916 : auxDef_8059 := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.aux_lem_22754 fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom aux_injective_lem_259
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ aux_sym_10258 T ⊤ (.range m.z ∪ E) := m.aux_sym_4136 (S := (aux_sym_10258 T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ aux_sym_10258 T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize aux_sym_10258 T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((aux_sym_9078.aux_sym_3096.aux_sym_10118 (algebraMap L T.Ω)).2 fun O c =>
    m.aux_mem_lem_276 T.ι O (fun y r => c ⟨_, a y r⟩) (m.aux_lem_5776 f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (aux_sym_10676 T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.aux_lem_30255 r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => aux_injective_lem_259 (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end aux_sym_6671.aux_sym_3000.P
