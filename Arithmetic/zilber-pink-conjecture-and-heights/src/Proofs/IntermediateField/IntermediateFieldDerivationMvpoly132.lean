import Proofs.Derivation.DerivationMvpolyIdeal6
import Proofs.Valuation.ValuationDerivationPoly15

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 IsLocalRing Matrix
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem aux_lem_31732 (h : AuxNs6552 K L N) (l : N ≤ N') : AuxNs6552 K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem aux_lem_17285 (h : AuxNs6552 K L N) : AuxNs6552 (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem comap_lem_25 (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem of_comap_lem_3 {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : aux_sym_644 K L (w.comap e.toRingHom) p π t) :
    aux_sym_644 (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (comap_lem_25 e _ _).1 (a y k ((AuxNs462.T.comap_iff_of_ring_hom_lem_10 w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (AuxNs462.T.comap_iff_of_ring_hom_lem_10 w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((AuxNs462.T.comap_iff_of_ring_hom_lem_10 w _ _).2 (by simpa using l))
theorem of_comap_lem_9 {π : Ω} (h : AuxNs2621 K (w.comap e.toRingHom) π) : AuxNs2621 (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (AuxNs462.T.comap_iff_of_ring_hom_lem_10 w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (comap_lem_25 e _ _).1 (h.2.2.2.1 y k ((AuxNs462.T.comap_iff_of_ring_hom_lem_10 w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem aux_lem_3202 {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (aux_sym_9905 x n) y).ne h, by_contra fun n => (small (aux_sym_9905 y n) x).ne (mul_comm a b ▸ h)⟩
theorem aux_lem_43 {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (aux_iff_lem_1376.1 x).1 b ▸ mul_mem (aux_iff_lem_1376.1 x).2.2 h
def derivationMvpolyRingHomDef {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem coeff_eq_of_ring_hom_lem_3 {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : derivationMvpolyRingHomDef Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[aux_sym_4014] T.R} {P Q : IntermediateField ℚ ℂ → aux_sym_4014 → Prop} {f : T.R}
theorem aux_lem_12488 (h : aux_sym_5128 V P) (k : ∀ K π, P K π → Q K π) : aux_sym_5128 V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem aux_lem_5499 (h : aux_sym_5128 V P) (k : aux_sym_5128 V Q) : aux_sym_5128 V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem aux_sym_10943 (G : AuxStruct77 m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.aux_sym_4978.1
abbrev ex (Φ : T.R ≃ₐ[aux_sym_4014] T.R) := T.ext Φ.toRingEquiv
theorem aux_eq_lem_15429 (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := aux_eq_lem_9955 _ f
theorem aux_eq_lem_12437 (a : aux_sym_4014) : ex Φ (aux_decl_458 T a) = aux_decl_458 T a := (aux_eq_lem_15429 _).trans (congrArg _ (Φ.commutes a))
theorem aux_iff_lem_1353 : T.ι f ∈ aux_sym_6869 Φ w ↔ T.ι (Φ f) ∈ w := aux_eq_lem_15429 (Φ := Φ) f ▸ Iff.rfl
theorem aux_iff_lem_1143 : (aux_sym_6869 Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := aux_eq_lem_15429 (Φ := Φ) f ▸ AuxNs462.T.comap_iff_of_ring_hom_lem_10 w _ _
theorem aux_eq_lem_6524 : aux_sym_6869 Φ.symm (aux_sym_6869 Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (aux_eq_lem_15429 f)).trans ((aux_eq_lem_15429 _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem aux_lem_29527 (K) (u : Set T.R) : (aux_sym_10258 T K u).map (ex Φ).toRingHom = aux_sym_10258 T K (Φ '' u) := by
  rw [aux_sym_10258, aux_sym_10258, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => aux_eq_lem_15429 f))
  rintro _ ⟨a, -, rfl⟩
  exact aux_eq_lem_12437 a
theorem aux_mem_lem_1122 {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ aux_sym_10258 T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem aux_sym_9142 (h : aux_sym_5800 s g Φ) : aux_sym_5800 s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.aux_sym_1126, smul_inv_smul, smul_inv_smul]
theorem aux_lem_21190 : aux_sym_5800 1 (1 : T.G) .refl := fun x f => by simp
theorem aux_sym_10978 (h : aux_sym_5800 s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.aux_sym_35 m'.Γ) : T.ρ γ (Φ f) = Φ f := aux_eq_lem_11073 fun x => by
  rw [aux_eq_lem_303, h, h, ← T.aux_sym_2867 (g * γ * g⁻¹), a _ k, T.aux_sym_1126, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem comap_mem_lem_3 (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem aux_lt_lem_957 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.aux_sym_251 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := AuxNs462.T.aux_decl_415 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.aux_mem_lem_930 h a a.2
  have : m.aux_sym_251 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem aux_sym_2165 (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.aux_sym_7014 i s x).trans (by rw [pow_one])
theorem aux_eq_lem_11235 {x : T.X} (h : m.aux_sym_3628 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.aux_sym_9719.1.ne ((map_zero _).symm.trans (m.aux_sym_9719.2 _ hc)))
  rw [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (aux_lem_3202 (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem aux_eq_lem_3607 (G : AuxStruct77 m V p) (u : m.AuxNs417 V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (aux_sym_260 m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.aux_sym_4076
  exact ⟨c, hc, (aux_sym_7565 G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.aux_sym_303 (a := ⟨_, m.aux_mem_lem_1651 V c⟩) fun n => (aux_lt_lem_957 h n).ne k)⟩
theorem aux_sym_2606 (u : m.AuxNs417 V w) {a : aux_sym_4014} (h : V.valuation a.1 = 1) : w.valuation (aux_decl_458 T a) = 1 :=
  (aux_sym_4613 ((u.aux_sym_2745 a).2 (aux_iff_lem_1376.1 h).2.1)).eq_of_not_lt (mt (u.alg_hom_complex_iff_lem_2 a).1 h.not_lt)

theorem aux_sym_6931 : aux_decl_458 T 0 = 0 := by simp only [aux_decl_458, map_zero]
theorem aux_lem_10049 : aux_decl_458 T 1 = 1 := by simp only [aux_decl_458, map_one]
theorem aux_decl_339 (G : AuxStruct77 m V p) (u : m.AuxNs417 V w) : w.valuation p < 1 := by simpa using (u.alg_hom_complex_iff_lem_2 p).2 (by simpa using aux_sym_10943 G)
theorem aux_lem_29101 (ge : aux_sym_8992) (G : AuxStruct77 m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : aux_sym_6119 m)
    (c : ∀ a (b : aux_sym_4014), V.valuation b.1 < 1 → a.1 = algebraMap aux_sym_4014 T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (aux_sym_5491 m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.aux_sym_251 V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => aux_iff_lem_1633 _
  have sp : m.aux_sym_251 V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (aux_sym_5491 m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (aux_sym_5491 m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem aux_sym_216 (ge : aux_sym_8992) (ja : auxDef_6107) (le : AuxNs4880) (can : T.complexDef_576) (G : AuxStruct77 m V p) (G' : AuxStruct77 m' V p) (cp : m.auxDef_5809 V) (l : aux_sym_9982 m' m g ≤ p + 1)
    (b : aux_sym_5800 s g Φ) {a : aux_sym_4014} (ha : a.1 = s.1) (u : m'.AuxNs417 V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (aux_decl_458 T a * d ^ T.k) = 1 ∧ aux_sym_5128 V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.AuxNs417 V (aux_sym_6869 Φ w) ∧ aux_sym_644 (aux_sym_10258 T K (.range m'.z))
        (aux_sym_10258 T K (.range m'.z ∪ aux_sym_5578 m Φ)) w p (aux_decl_458 T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := aux_eq_lem_3607 G' u
  obtain ⟨Θ, θ⟩ := aux_sym_5344 T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.aux_sym_4136 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.aux_sym_2745 c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (aux_sym_7565 G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (aux_sym_7565 G ψ hψ).1 c hc k
  have j : ∀ {m : T.aux_sym_6412} (G : AuxStruct77 m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, aux_mem_lem_1971 G c I⟩) = 1 →
      w.valuation (ψ ⟨_, aux_mem_lem_31 G I⟩) = 1 := fun {m} G ψ c I h e => (aux_lem_3202 (h (⟨_, m.aux_mem_lem_1651 V c⟩ * aux_sym_5491 m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can aux_lem_21190 b rfl ha I' I (derivationMvpolyRingHomDef Θ θ.c0) (Matrix.ext fun i j => by
    simp [coeff_eq_of_ring_hom_lem_3, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [aux_lem_10049, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[aux_sym_4014] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have aux_sym_572 : ∀ i (a : m'.A V ⊤), derivationMvpolyRingHomDef Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact aux_lem_43 (a := T.ι (aux_sym_260 m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [coeff_eq_of_ring_hom_lem_3, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, aux_lem_12488 (le.2 T m' V p G' _ (comap_mem_lem_3 (m' := m) g) (aux_sym_5578 m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact aux_sym_10978 b q (m.aux_sym_961 i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := aux_sym_3635 T.Ω _ _ w _ p G.1 (aux_lem_31732 d l) (q w u).1 (aux_decl_339 G' u) _ (derivationMvpolyRingHomDef Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [coeff_eq_of_ring_hom_lem_3, θ.cs, coeff_C], aux_mem_lem_1122 (.inr ⟨I i, rfl⟩), h1 _, fun y aux_sym_2778 y2 => by
      obtain ⟨a, b, aux_sym_8407, aux_sym_6691⟩ := (q w u).2 y aux_sym_2778 y2
      have := aux_sym_572 i a
      rw [← aux_sym_6691, Derivation.leibniz] at this
      exact aux_lem_43 (u.aux_sym_303 aux_sym_8407) (by simpa using sub_mem this (mul_mem y2 (aux_sym_572 i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, aux_sym_1252⟩, aux_sym_8663⟩ := H' e
  exact ⟨fun a => ⟨aux_iff_lem_1353.2 (hψ a), aux_iff_lem_1143.trans (aux_lem_29101 ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.alg_hom_complex_iff_lem_2 c).2 l) aux_sym_8663 a)⟩, r1, r2, I b, aux_sym_1252⟩

theorem aux_sym_374 (aux_sym_8744 : auxDef_9884) (aux_sym_8261 : aux_sym_2654) (ge : aux_sym_8992) (ja : auxDef_6107) (le : AuxNs4880) : auxDef_8308 := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := aux_sym_9142 b
  have aux_sym_8114 : ∀ {P}, aux_sym_5128 V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (aux_sym_10943 G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have aux_sym_8367 : ∀ {w}, m'.AuxNs417 V w → ∀ (c : aux_sym_4014) d, w.valuation (aux_decl_458 T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (aux_decl_458 T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := aux_sym_2606 u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [aux_decl_458, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((aux_sym_8261 T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (aux_sym_8261 T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [aux_sym_6931]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (aux_sym_8744 T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : aux_decl_458 T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap aux_sym_4014 T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / aux_decl_458 T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (aux_eq_lem_11073 fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, aux_sym_2165, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := aux_sym_216 ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ aux_sym_3308 ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := aux_sym_8114 d2
    exact (aux_sym_8367 u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := aux_sym_216 ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (aux_sym_4613 (u.int (int i))).eq_of_not_lt (by rw [aux_iff_lem_1143, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((aux_sym_8367 u 1 d d1).symm.trans (by rw [aux_lem_10049, map_one]))
    refine ⟨(aux_sym_8114 d2).elim fun _ ⟨_, a⟩ => aux_eq_lem_6524 (Φ := Φ) (w := w) ▸ (a.2 d3).1, aux_lem_12488 d2 fun K π a => ?_⟩
    have := of_comap_lem_3 (ex Φ) (a.2 d3).2
    simp only [aux_lem_29527, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, aux_eq_lem_15429, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := aux_eq_lem_11235 h.1
  obtain ⟨N, hN⟩ := ((aux_sym_8261 T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.aux_mem_lem_276 (T.ev (s • g • x) : T.R →+* ℂ) V (m'.aux_mem_lem_930 h.2.1) (((aux_sym_8261 T m' V p G').2.1
    (algebraMap aux_sym_4014 T.R (p : aux_sym_4014)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine aux_sym_3308 ((map_pow _ _ N).trans_le (hN w u (aux_sym_9905 (u.int (int i)) fun e => H ⟨aux_sym_6869 Φ.symm w, ?_, i, ?_⟩)))
      · exact (aux_eq_lem_6524 (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (aux_sym_4613 (aux_iff_lem_1353.2 (u.int (int i)))).eq_of_not_lt (mt aux_iff_lem_1143.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (aux_sym_10943 G)

end aux_sym_6671.AuxNs64.P
