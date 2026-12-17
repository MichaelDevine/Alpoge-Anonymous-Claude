import Proofs.IntermediateField.IntermediateFieldMatrixDet19
import Proofs.MvPolynomial.MvpolyPolyMatrix209
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_9214
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64

theorem aux_sym_939 (h : aux_sym_6671.aux_sym_7922.auxDef_3080) : aux_sym_3000.aux_sym_7922.auxDef_3080 := fun T m V p g A l => h T m V p g A ⟨l.1, l.2.1, l.2.2⟩
theorem aux_sym_969 (h : aux_sym_6671.aux_sym_7922.auxDef_11297) : aux_sym_3000.aux_sym_7922.auxDef_11297 := h
theorem aux_sym_1704 (h : aux_sym_6671.aux_sym_7922.auxDef_11956) : aux_sym_3000.aux_sym_7922.auxDef_11956 := h
theorem aux_lem_8540 (h : aux_sym_6671.aux_sym_7922.auxDef_5076) : aux_sym_3000.aux_sym_7922.auxDef_5076 := h
theorem aux_sym_3437 (h : auxDef_7853) : aux_sym_6671.aux_sym_7922.auxDef_5076 := fun T m c => by
  obtain ⟨K, π, s, d, H⟩ : ∃ K₀ π s, m.AuxNs111 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
    m.AuxNs111 K ∧ aux_sym_3372 fun p V => m.aux_sym_8606 V K π s p := by first | exact h T m c | exact h T m
  obtain ⟨-, N, aux_sym_3759, a⟩ := H K le_rfl d.1
  exact ⟨N, aux_sym_3759, fun p hp nd V lt => ⟨hp, K, π, s, d, a p hp nd V lt⟩⟩
theorem aux_lem_9959 (c : F.aux_sym_2246) : aux_sym_6671.aux_sym_7922.auxDef_13982 := fun _ _ h _ hy e => aux_sym_6671.aux_sym_2962.AuxNs5054.aux_decl_202 c h hy e
variable {T T' : aux_sym_6157} {m : T.aux_sym_6412} {m' : T'.aux_sym_6412} {V : ValuationSubring ℂ}
theorem aux_lem_72 {n : ℕ} (h : n = T.n) (I : Fin (n + 1) → m.κ) (τ : T.R →ₐ[aux_sym_4014] MvPowerSeries (Fin (n + 1)) ℂ) {x : T.X} (pt : m.aux_sym_3628 V x)
    (c : ∃ c ∈ m.χ, V.valuation (T.ev x (m.aux_sym_176 c * (m.z (I 0) * m.J fun b => I (b.cast (congrArg (· + 1) h.symm))))) = 1)
    (t : ∀ f, constantCoeff (τ f) = T.ev x f) (t' : ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b) {f : T.R}
    (H : ∀ y I τ, auxDef_1495 m V y I τ → aux_sym_4592 V (τ f)) : aux_sym_4592 V (τ f) := by
  subst h; exact H x I τ ⟨pt, c, t, t'⟩
variable (e : Ext m m')
theorem aux_sym_176 (c : m'.κ →₀ ℕ) : m'.aux_sym_176 c = e.r (m.aux_sym_176 (c.mapDomain e.κ)) := by
  rw [aux_sym_6412.aux_sym_176, aux_sym_6412.aux_sym_176, Finsupp.prod_mapDomain_index_inj e.κ.injective, map_finsuppProd]
  simp only [map_pow, e.aux_sym_5355.1]
theorem aux_decl_16 (c : m.κ →₀ ℕ) : (c.mapDomain e.κ.symm).mapDomain e.κ = c := by
  rw [← Finsupp.mapDomain_comp, e.κ.self_comp_symm, Finsupp.mapDomain_id]
theorem aux_sym_283 (y : T'.X) : m'.aux_sym_3628 V y ↔ m.aux_sym_3628 V (e.x y) := by
  simp only [aux_sym_6412.aux_sym_3628, aux_sym_176 e, e.aux_sym_5355.1, (e.act y).2.2, e.aux_sym_5355.2.2.1]
  exact and_congr (e.κ.forall_congr_right (q := fun i => T.ev (e.x y) (m.z i) ∈ V))
    ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨c.mapDomain e.κ.symm, by rwa [aux_decl_16]⟩⟩
theorem up {f : T.R} (h : f ∈ m.A V ⊤) : e.r f ∈ m'.A V ⊤ :=
  m.aux_sym_4136 (S := (m'.A V ⊤).comap e.r.toRingHom) (fun c h => by
    show e.r _ ∈ m'.A V ⊤; rw [AlgHom.commutes]; exact m'.aux_sym_3826 h) (fun i => by
    show e.r _ ∈ m'.A V ⊤; rw [← e.κ.apply_symm_apply i, ← e.aux_sym_5355.1]; exact m'.aux_mem_lem_1810 V _) h
theorem aux_decl_44 {f : T'.R} (h : f ∈ m'.A V ⊤) : ∃ a ∈ m.A V ⊤, e.r a = f :=
  m'.aux_sym_4136 (S := (m.A V ⊤).map e.r.toRingHom) (fun c h => ⟨_, m.aux_sym_3826 h, e.r.commutes c⟩)
    (fun i => ⟨_, m.aux_mem_lem_1810 V _, (e.aux_sym_5355.1 i).symm⟩) h
def aux_sym_4330 (V : ValuationSubring ℂ) : m.A V ⊤ →+* m'.A V ⊤ := (e.r.toRingHom.comp (Subring.subtype _)).codRestrict _ fun a => up e a.2
theorem aux_sym_7793 (η : T'.G) (f : T.R) : T'.ρ η (e.r f) = e.r (T.ρ (e.g η) f) := aux_eq_lem_11073 fun y => by
  rw [aux_eq_lem_303, (e.act _).2.2, (e.act _).2.2, aux_eq_lem_303, (e.act y).2.1, map_inv]
theorem aux_decl_417 {T : aux_sym_6157} (f : T.R) : f ∈ T.aux_sym_35 ⊥ := fun g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
theorem aux_decl_445 {η : T'.G} (h : m.AuxNs199 V m (e.g η)) {f : T'.R} (i : f ∈ m'.B V ⊥) : T'.ρ η f ∈ m'.B V ⊥ :=
  m'.aux_sym_7997.2 ⟨aux_decl_417 _, m'.of_ring_hom_lem_82 (T'.ρ η : T'.R →+* T'.R) (fun a ha => by
    obtain ⟨a, b, rfl⟩ := aux_decl_44 e ha
    show IsIntegral _ (T'.ρ η _)
    rw [aux_sym_7793]
    exact (m.aux_sym_7997.1 ((h.1 a).2 (m.aux_le_lem_1756 bot_le b))).2.map_of_comp_eq (aux_sym_4330 e V) e.r.toRingHom rfl) (m'.aux_sym_7997.1 i).2⟩
theorem aux_sym_10823 : comapDef_17 := fun T T' m m' e V _ _ _ => by
  refine ⟨aux_sym_283 e, fun h i => ?_, fun Δ => ⟨fun k η hη => ⟨⟨fun f => ⟨fun i => ?_, aux_decl_445 e (k _ hη).1⟩, fun y => ?_⟩,
    fun y I τ c i => ?_⟩, fun y d a v => ?_⟩⟩
  · obtain ⟨N, a, s⟩ := h (e.κ i)
    refine ⟨N, fun c => aux_sym_4330 e V (a (c.mapDomain e.κ)), ?_⟩
    rw [e.aux_sym_5355.1, ← map_pow, s, map_sum]
    refine (Finset.sum_nbij' (·.mapDomain e.κ) (·.mapDomain e.κ.symm) (fun c h => (e.aux_sym_5355.2.2.1 c).1 h)
      (fun c h => (e.aux_sym_5355.2.2.1 _).2 (by rwa [aux_decl_16])) (fun c _ => ?_) (fun c _ => aux_decl_16 e c) fun c _ => ?_).symm
    · rw [← Finsupp.mapDomain_comp, e.κ.symm_comp_self, Finsupp.mapDomain_id]
    · rw [map_mul, ← aux_sym_176]; rfl
  · have := aux_decl_445 e (k _ ((Δ.comap e.g.toMonoidHom).inv_mem hη)).1 i
    rwa [← aux_eq_lem_12397, inv_mul_cancel, map_one] at this
  · rw [aux_sym_283 e, aux_sym_283 e, (e.act y).2.1]; exact (k _ hη).1.2 _
  · rw [e.aux_sym_5355.1, aux_sym_7793]
    obtain ⟨p, ⟨b, hb, v⟩, t, t'⟩ := c
    refine aux_lem_72 e.n (fun b => e.κ (I b)) (τ.comp e.r) ((aux_sym_283 e y).1 p) ⟨_, (e.aux_sym_5355.2.2.1 b).1 hb, ?_⟩
      (fun f => (t _).trans ((e.act y).2.2 f)) (fun b => ?_) fun y I τ c => (k _ hη).2 y I τ c _
    · rwa [aux_sym_260, aux_sym_176 e, e.aux_sym_5355.1, e.aux_sym_5355.2.2.2, ← map_mul, ← map_mul, (e.act y).2.2] at v
    · rw [← (e.act y).2.2, AlgHom.comp_apply, ← e.aux_sym_5355.1, t']
  · obtain ⟨_, ha⟩ := a
    obtain ⟨a, b, rfl⟩ := aux_decl_44 e ha
    have le : m.aux_sym_251 V ⊤ ≤ (m'.aux_sym_251 V ⊤).comap (aux_sym_4330 e V) := Ideal.span_le.2 (by
      rintro c ⟨q, h, h'⟩; exact Ideal.subset_span ⟨q, h, (congrArg e.r h').trans (e.r.commutes q)⟩)
    refine le (d ⟨a, b⟩ fun η hη t ht => ?_)
    have := v (e.g.symm η) (show e.g _ ∈ Δ by rwa [MulEquiv.apply_symm_apply]) t ht
    rwa [(e.act _).2.2, (e.act _).1, (e.act _).2.1, MulEquiv.apply_symm_apply] at this

end aux_sym_6671.aux_sym_3000.aux_sym_9214
