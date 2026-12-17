import Proofs.IntermediateField.IntermediateFieldMatrixIdealMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.AuxNs462.T Matrix
variable {T : aux_sym_6157} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def AuxNs4607 (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.aux_sym_235 j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem aux_decl_401 (aux_sym_7014 : T.aux_sym_235 1 z) (z0 : z ≠ 0) : ∃ ε, AuxNs4607 z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.aux_sym_9676 : T.R →+* _)
  have k : ∀ j f, T.aux_sym_235 j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, aux_eq_lem_15515 h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
    rw [map_sum]
    exact sum_mem fun j _ => (T.aux_sym_1453 _).2 ⟨j, g j, z ^ j, a j, by have := aux_lem_17953 aux_sym_7014 j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem AuxNs4607.mul (e : AuxNs4607 z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.aux_sym_1453 _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [aux_injective_lem_259 (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have aux_sym_6713 := (map_ne_zero_iff _ aux_injective_lem_259).2 c
  have z0 := (map_ne_zero_iff _ aux_injective_lem_259).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (aux_injective_lem_259 (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero aux_sym_6713 (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem aux_sym_177 {a b : T.R} {j : ℕ} (u : T.aux_sym_235 j a) (v : T.aux_sym_235 j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.aux_sym_1453 _).2 ⟨j, a, b, u, v, rfl⟩
theorem eq_zero_of_derivation_ring_hom_lem_3 {F : Type} [Field F] (c : aux_sym_4014 →+* F) (d : Derivation ℤ F F) (a : aux_sym_4014) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem mem_of_derivation_localization_lem {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (aux_sym_4369 : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := mem_of_derivation_ring_hom_lem_2 aux_sym_4369 _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace aux_sym_6412
theorem iff_of_ring_hom_lem_8 {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.aux_sym_176 c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [aux_sym_176, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem aux_iff_lem_218 : m.aux_sym_3628 V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => iff_of_ring_hom_lem_8 (T.ev x : T.R →+* ℂ) V h c
theorem aux_decl_429 {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.aux_sym_9719.1.ne' (by rw [← m.aux_sym_9719.2 c k, z, map_zero])
theorem aux_sym_4673 (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.aux_sym_7014 i t x).trans (by rw [pow_one])
theorem aux_sym_1398 (m : T.aux_sym_6412) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1; (aux_decl_429 a).imp b
theorem complex_iff_lem_33 : (∃ t : ℂˣ, m.aux_sym_3628 V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [aux_iff_lem_218, aux_sym_4673, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := aux_decl_429 k
  obtain ⟨j, n⟩ := m.aux_sym_1398 x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem aux_sym_3628.aux_sym_303 (a : m.aux_sym_3628 V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.aux_sym_3628 V (t • x) := by
  simpa only [aux_iff_lem_218, aux_sym_4673, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem of_complex_lem_314 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.aux_sym_3628 V x)
    {t : ℂˣ} (d : m'.aux_sym_3628 V (t • g • x)) : m'.aux_sym_3628 V (g • x) := by
  obtain ⟨_, k, u⟩ := (aux_iff_lem_218.1 c).2
  obtain ⟨i, r⟩ := aux_decl_429 k
  obtain ⟨_, k', u'⟩ := (aux_iff_lem_218.1 d).2
  obtain ⟨j, r'⟩ := aux_decl_429 k'
  have e := (V.valuation_le_one_iff _).2 (m'.aux_mem_lem_276 (T.ev (t • g • x) : T.R →+* ℂ) V (m'.aux_mem_lem_930 d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.aux_sym_1126, T.aux_sym_2867, aux_sym_4673, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, aux_eq_lem_303, inv_inv] at e'
  rw [aux_sym_4673] at v
  simpa using d.aux_sym_303 (t := t⁻¹) (by simp [(aux_sym_9078.aux_sym_6397.aux_sym_6978 _ e e' v).1])
theorem aux_lem_32542 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.aux_sym_3628 V x → m'.aux_sym_3628 V (g • x)) (d : ∀ x, m'.aux_sym_3628 V x → m.aux_sym_3628 V (g⁻¹ • x)) : m.AuxNs199 V m' g := by
  have k : ∀ (m m' : T.aux_sym_6412) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.aux_sym_7997.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.of_ring_hom_lem_82 (T.ρ g : T.R →+* T.R) (m.aux_sym_4136
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.aux_sym_3826 v⟩ : m'.A V ⊤))) b) (m.aux_sym_7997.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem mem_of_alg_hom_complex_lem {i : m.κ} (e : AuxNs4607 (m.z i) ε) (hc : ∀ c : aux_sym_4014, (c : ℂ) ∈ V → T.ι (algebraMap aux_sym_4014 T.R c) ∈ w)
    (aux_sym_4537 : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.aux_sym_4136 (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (alg_hom_lem_50 c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.aux_sym_7014 j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (aux_sym_4537 j) zero_le
theorem aux_eq_lem_7556 (e : AuxNs4607 z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => aux_sym_177 (m.aux_sym_7014 (I b.succ)) (m.aux_sym_7014 (I 0))
  have q := (m.jac I t ht).trans (by rw [aux_sym_10069, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := aux_lem_10103 (aux_lem_17953 (m.aux_sym_7014 (I 0)) (T.k * (T.n + 1))) T.aux_sym_5277.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace aux_sym_8606
variable (h : m.aux_sym_8606 V K π s p)
include h
theorem aux_eq_lem_5128 (u : m.AuxNs417 V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.aux_sym_176 c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.aux_sym_4076; ⟨c, k, u.aux_sym_303 (a := ⟨_, m.aux_mem_lem_1651 V c⟩) fun z => (aux_lem_33271 a z).ne b⟩
theorem aux_sym_7565 (hc : ∀ c : aux_sym_4014, (c : ℂ) ∈ V → T.ι (algebraMap aux_sym_4014 T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (aux_sym_4537 : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.aux_sym_10069 t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := aux_decl_429 k
  obtain ⟨j, n⟩ := m.aux_sym_1398 h.aux_sym_4076.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using aux_sym_4537 i r j, map_zero])
  obtain ⟨ε, e⟩ := aux_decl_401 (m.aux_sym_7014 i) fun z => v0 (by simp [z])
  have a := mem_of_alg_hom_complex_lem (K := K) e hc (aux_sym_4537 i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have aux_sym_3994 : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.aux_sym_7014 j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, aux_sym_8738⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) aux_sym_8738
    simp only [map_pow, (iff_of_ring_hom_lem_8 (T.φ.comp ε) w (fun j => a _ (m.aux_mem_lem_1810 V j)) c).2 fun j t => (aux_sym_3994 j).2 (le_antisymm (aux_sym_4537 i r j) (aux_sym_4537 j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.aux_mem_lem_1810 V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_9078.aux_sym_6397.aux_sym_6978 _ (le _ (m.aux_mem_lem_1810 V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => aux_sym_177 (m.aux_sym_7014 (I b.succ)) (m.aux_sym_7014 (I 0))
  rw [aux_sym_3994] at u1
  rw [aux_eq_lem_7556 e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at aux_sym_8753
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ aux_sym_4537 i r j, aux_sym_8753.trans u1.symm⟩
theorem aux_sym_1508 (le : A ≤ m.Γ) (aux_sym_4369 : m.aux_sym_9612 V A) (u : m.AuxNs417 V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (aux_sym_7014 : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.aux_sym_10069 t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.aux_sym_35 A) (hb : b ∈ T.aux_sym_35 A) (aux_sym_3389 : b ≠ 0) {j : ℕ} (a1 : T.aux_sym_235 j a) (aux_sym_8407 : T.aux_sym_235 j b) (e : T.φ y = T.ι a / T.ι b)
    (aux_sym_9856 : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.aux_eq_lem_5128 u
  obtain ⟨l, aux_sym_4369⟩ := aux_sym_4369
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at aux_sym_7014
  obtain ⟨ε, aux_sym_2⟩ := aux_decl_401 (m.aux_sym_7014 (I 0)) fun z => z0 (by simp [z])
  have eA := mem_of_alg_hom_complex_lem (K := ⊤) aux_sym_2 (fun c => (u.aux_sym_2745 c).2) fun j => aux_sym_7014 ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.aux_mem_lem_1810 V j⟩).1
  have ev : ∀ j f, T.aux_sym_235 j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [aux_sym_2.2 j f q, map_div₀, map_pow, aux_sym_7014, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => mem_of_derivation_localization_lem T.φ w d f (ε.comp j)
  have aux_sym_5822 := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.aux_sym_4369 ⊤ le_top c k I ⟨_, mul_mem (m.aux_mem_lem_1651 V c) (mul_mem (m.aux_mem_lem_1810 V _)
    (m.aux_le_lem_2611 (h.gen.1 I)))⟩ (m.aux_sym_1813 V) (fun b => ⟨_, m.aux_mem_lem_1810 V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.aux_lem_1806 c), ev _ _ (m.aux_sym_7014 _), aux_eq_lem_7556 aux_sym_2, m.jac I t ht, map_div₀, map_pow, c1, aux_sym_7014, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (eq_zero_of_derivation_ring_hom_lem_3 (ε.comp (algebraMap aux_sym_4014 T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.aux_mem_lem_1810 V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((aux_sym_2.2 1 _ (m.aux_sym_7014 _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((aux_sym_2.2 1 _ (m.aux_sym_7014 _)).trans (by rw [pow_one, ht]))]; exact dt b
  have aux_sym_878 := key _ (m.B V A).subtype _ (fun b => m.aux_mem_lem_276 (T.φ.comp ε) w eA (m.aux_sym_7997.1 b.2).2)
    (localization_alg_hom_of_ring_hom_lem (aux_sym_4369 c k ⟨_, m.aux_mem_lem_1651 V c⟩ rfl).1) ((ev _ _ (m.aux_lem_1806 c)).trans c1) fun a => by
      rw [aux_eq_lem_4490]; exact (show T.φ (d (ε a.1)) ∈ w from aux_sym_5822 a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.aux_decl_367 le u ha hb aux_sym_3389 (e ▸ aux_sym_9856)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.aux_sym_9676 s).coeff i)) = 1 := by
    by_contra! n
    rw [← eval_eq_lem_118 s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.aux_sym_7997.1 (coeff_mem_lem_5 s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.aux_sym_9676 y).coeff (i + j))) q
  simp only [map_mul, aux_eq_lem_15515 a1, aux_eq_lem_15515 aux_sym_8407, Polynomial.coeff_mul_monomial] at q'
  have aux_sym_5555 : T.φ (d (ε ((T.aux_sym_9676 s).coeff i))) ∈ w := aux_sym_878 ⟨_, coeff_mem_lem_5 s1 i⟩
  have aux_sym_5336 := aux_sym_878 ⟨_, coeff_mem_lem_5 r1 i⟩
  rw [Subring.subtype_apply, aux_sym_2.mul (t := y) (b := (T.aux_sym_9676 s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_3389), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem aux_sym_9856 aux_sym_5555), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (coeff_lem_24 s i), hi, one_mul] at aux_sym_5336
  exact (w.valuation_le_one_iff _).1 aux_sym_5336
theorem aux_sym_6640 (can : T.complexDef_576) (h' : m'.aux_sym_8606 V K' π' s' p) (le : A ≤ m.Γ) (aux_sym_4369 : m.aux_sym_9612 V A) (aux_sym_4629 : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.AuxNs417 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.aux_sym_8261 fun w u => by
  classical
  have aux_sym_2275 := fun i => (u ⟨_, m.aux_mem_lem_1810 V i⟩).1
  obtain ⟨c, k, c1⟩ := h.aux_eq_lem_5128 u
  rw [iff_of_ring_hom_lem_8 T.ι w aux_sym_2275] at c1
  obtain ⟨I, t, ht, -, aux_sym_4537, v⟩ := h.aux_sym_7565 (fun c => (u.aux_sym_2745 c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (aux_sym_2275 j)
  have aux_sym_7014 := le_antisymm ((w.valuation_le_one_iff _).2 (aux_sym_2275 (I 0))) (let ⟨i, r⟩ := aux_decl_429 k; c1 i r ▸ aux_sym_4537 i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have aux_sym_801 : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := aux_eq_lem_9955 _
  obtain ⟨c', k', h_step_22784⟩ := ce w u
  obtain ⟨I', t', ht', n', h_step_22784, v'⟩ := h'.aux_sym_7565 (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [aux_sym_801, AlgEquiv.commutes]; exact (u.aux_sym_2745 c).2 r) k' fun i r j => by rw [aux_sym_9078.aux_sym_6397.comap_lem_5, aux_sym_801, aux_sym_801]; exact h_step_22784 i r j
  simp only [aux_sym_9078.aux_sym_6397.comap_lem_5, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, aux_sym_801] at h_step_22784 v'
  choose y hy using fun b : Fin T.n => aux_sym_177 (aux_lem_8148 (g := g⁻¹) (m'.aux_sym_7014 (I' b.succ))) (aux_lem_8148 (g := g⁻¹) (m'.aux_sym_7014 (I' 0)))
  have e1 : T.aux_sym_10069 y = E (T.aux_sym_10069 t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← aux_sym_801, ← aux_sym_801, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.aux_sym_35 A := fun i a r => by
    rw [← aux_eq_lem_12397, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, aux_eq_lem_12397, m'.aux_sym_961 i _ (aux_sym_4629 a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [aux_sym_10069, z, T.kpos.ne', aux_sym_7014] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have aux_sym_1254 : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.aux_sym_1508 le aux_sym_4369 u ht aux_sym_7014 (v.trans aux_sym_7014) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (aux_lem_8148 (m'.aux_sym_7014 _)) (aux_lem_8148 (m'.aux_sym_7014 _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (h_step_22784 _) zero_le
  refine (w.valuation_le_one_iff _).1 ((h_step_22784 j).trans ?_)
  rw [← v', ← e1, aux_sym_10069, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← aux_sym_10069, map_mul, v, aux_sym_7014, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem aux_sym_1254 _
theorem aux_sym_5619 (hp : p.Prime) (k : ∀ x, m.AuxNs243 aux_sym_4014 x → m.aux_sym_3628 V x → ∃ t : ℂˣ, m'.aux_sym_3628 V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : aux_sym_4014, ψ (algebraMap aux_sym_4014 T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.aux_sym_176 c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap aux_sym_4014 T.R)).toAlgebra
  replace hc : ∀ c : aux_sym_4014, algebraMap aux_sym_4014 L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : aux_sym_4014, W.valuation (algebraMap aux_sym_4014 L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [aux_sym_236, aux_sym_236, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [aux_sym_6589]
  obtain ⟨i₀, -, aux_sym_4537⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.aux_sym_1398 h.aux_sym_4076.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have aux_sym_9856 : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (aux_sym_4537 j (Finset.mem_univ j)) zero_le
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_lem_23152 (K := aux_sym_4014) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.aux_sym_4978.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.aux_mem_lem_276 ψ W (m.aux_sym_4136 (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, aux_sym_9856⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, aux_sym_5653, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (aux_iff_lem_1376 V (y2 _).1).2 (mt (y2 _).2.1 ((iff_of_ring_hom_lem_8 ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.aux_lem_22754 r
  obtain ⟨x, e⟩ := m.aux_sym_9066 (MvPolynomial.aeval r) ((Algebra.ofId aux_sym_4014 ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := aux_sym_4831 A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[aux_sym_4014] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, aux_sym_2778 _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, aux_sym_5653, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have aux_sym_3994 : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := complex_iff_lem_33.1 (k x (fun i => aux_sym_3994 i ▸ Subtype.property _) (aux_iff_lem_218.2 ⟨fun i => aux_sym_3994 i ▸ (y2 _).1, c, aux_sym_5653, fun i q => aux_sym_3994 i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (aux_sym_4537 j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (aux_sym_2778 (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have aux_sym_7245 : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← aux_sym_6589, aux_eq_lem_303, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.aux_sym_1398 (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [aux_sym_7245, z] using b i q j₀)
  have := b i q i₀
  rw [aux_sym_7245, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end aux_sym_8606

end aux_sym_6412
end aux_sym_6671.aux_sym_4702.aux_sym_6157
